-- Simple GS & iLvl
--
-- Adds two lines to a player's tooltip: their GearScore and their average
-- item level. Nothing else. Each line can be turned off in the options
-- (Options > AddOns, or /sgi).
--
-- Other players' gear is only known after inspecting them. When you hover a
-- player we ask the server for their gear (out of combat, one request at a
-- time) and keep the result for this session. The lines appear as soon as
-- the answer is in; later hovers show the kept values right away, in combat
-- too. Older than a minute, they get refreshed in the background.
--
-- In combat Forever can hide who a tooltip belongs to (secret values). Then
-- we can't tell whose numbers to show, so we show none.

local ADDON_NAME = ...

local issecretvalue = issecretvalue or function() return false end
local floor = math.floor

local REFRESH_AFTER = 60  -- seconds before a kept result gets refreshed
local ANSWER_TIMEOUT = 2  -- give up waiting for an inspect answer after this
local REQUEST_GAP = 0.5   -- at least this long between two inspect requests
local TICK = 0.1          -- how often a waiting request checks if it may go

local db
local playerGUID, playerClass

local function IsSecret(value)
    return value ~= nil and issecretvalue(value)
end

---------------------------------------------------------------------------
-- GearScore
--
-- Based on the original GearScoreLite by Mirrikat45, with a separate curve
-- for epics below item level 100, so the numbers line up with what players
-- know from other GearScore addons today.
---------------------------------------------------------------------------

-- How much each kind of item counts.
local SLOT_WEIGHT = {
    INVTYPE_HEAD = 1,
    INVTYPE_NECK = 0.5625,
    INVTYPE_SHOULDER = 0.75,
    INVTYPE_CLOAK = 0.5625,
    INVTYPE_CHEST = 1,
    INVTYPE_ROBE = 1,
    INVTYPE_WRIST = 0.5625,
    INVTYPE_HAND = 0.75,
    INVTYPE_WAIST = 0.75,
    INVTYPE_LEGS = 1,
    INVTYPE_FEET = 0.75,
    INVTYPE_FINGER = 0.5625,
    INVTYPE_TRINKET = 0.5625,
    INVTYPE_WEAPON = 1,
    INVTYPE_WEAPONMAINHAND = 1,
    INVTYPE_WEAPONOFFHAND = 1,
    INVTYPE_SHIELD = 1,
    INVTYPE_HOLDABLE = 1,
    INVTYPE_2HWEAPON = 2,
    INVTYPE_RANGED = 0.3164,
    INVTYPE_RANGEDRIGHT = 0.3164,
    INVTYPE_THROWN = 0.3164,
    INVTYPE_RELIC = 0.3164,
}

-- An item scores (itemLevel - offset) / divisor, per quality
-- (2 = uncommon, 3 = rare, 4 = epic), times its slot weight and SCALE.
local SCALE = 1.8618
local LOW_CURVE = {
    [2] = { offset = 8, divisor = 2 },
    [3] = { offset = 0.75, divisor = 1.8 },
    [4] = { offset = 26, divisor = 1.2 },
}
local HIGH_CURVE = {
    [2] = { offset = 73, divisor = 1 },
    [3] = { offset = 81.375, divisor = 0.8125 },
    [4] = { offset = 91.45, divisor = 0.65 },
}
local VANILLA_EPIC_CURVE = { offset = 0.25, divisor = 1.6275 }

-- Below these item levels an item uses the low curve.
local LOW_CURVE_UNTIL = { [2] = 138, [3] = 148, [4] = 168 }

local function PickCurve(quality, level)
    if quality == 4 and level < 100 then
        return VANILLA_EPIC_CURVE
    end
    if level < LOW_CURVE_UNTIL[quality] or level <= 120 then
        return LOW_CURVE[quality]
    end
    return HIGH_CURVE[quality]
end

local function ItemScore(quality, level, equipLoc)
    local weight = SLOT_WEIGHT[equipLoc]
    if not weight then return 0 end

    local factor = 1
    if quality == 5 then        -- legendary: an epic worth 30% more
        quality, factor = 4, 1.3
    elseif quality <= 1 then    -- poor and common items barely count
        quality, factor = 2, 0.005
    elseif quality == 7 then    -- heirloom: counts like a rare
        quality = 3
    end
    if quality < 2 or quality > 4 then return 0 end

    local curve = PickCurve(quality, level)
    local score = floor((level - curve.offset) / curve.divisor * weight * SCALE * factor)
    return score > 0 and score or 0
end

-- Every equipped slot except shirt (4) and tabard (19).
local GEAR_SLOTS = { 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18 }
local MAIN_HAND, OFF_HAND, RANGED = 16, 17, 18

-- Quality, item level and equip location of an item, or nil while the game
-- hasn't loaded the item yet (asking for it starts the loading).
local function ItemFacts(link)
    if not link or IsSecret(link) then return nil end
    local _, _, quality, baseLevel, _, _, _, _, equipLoc = C_Item.GetItemInfo(link)
    if not quality or IsSecret(quality) then return nil end
    local level = C_Item.GetDetailedItemLevelInfo(link)
    if not level or IsSecret(level) then level = baseLevel end
    return { quality = quality, level = level or 0, equipLoc = equipLoc }
end

-- The numbers are colored like items: gray, blue or purple.
-- Blue starts where a full set of item level 55 dungeon blues ends up.
-- Purple starts about halfway between the best gear from before the raids and
-- a full set from the first raids. Low-level epics never score that high, so
-- wearing enough epics gives purple too.
local BLUE_FROM = 680
local PURPLE_FROM = 850
local PURPLE_EPICS = 8

local GRAY, BLUE, PURPLE = "|cff9d9d9d", "|cff0070dd", "|cffa335ee"

local function ScoreColor(gs, epics)
    if gs >= PURPLE_FROM or epics >= PURPLE_EPICS then return PURPLE end
    if gs >= BLUE_FROM then return BLUE end
    return GRAY
end

-- links: slot -> item link. Returns GearScore, average item level and the
-- color for both, or nil if an item isn't loaded yet (unless partial is set:
-- then it's skipped).
local function ScoreGear(links, class, partial)
    local items = {}
    for _, slot in ipairs(GEAR_SLOTS) do
        if links[slot] then
            local facts = ItemFacts(links[slot])
            if facts then
                items[slot] = facts
            elseif not partial then
                return nil
            end
        end
    end

    local dualWielding = items[MAIN_HAND] and items[OFF_HAND]
    local hunterWithRanged = class == "HUNTER" and items[RANGED]

    local total, levelSum, count, epics = 0, 0, 0, 0
    for slot, item in pairs(items) do
        local score = ItemScore(item.quality, item.level, item.equipLoc)
        if slot == MAIN_HAND or slot == OFF_HAND then
            -- a two-hander next to an off-hand (Titan's Grip) counts half
            if dualWielding and item.equipLoc == "INVTYPE_2HWEAPON" then
                score = score * 0.5
            end
            -- for hunters the ranged weapon is the real weapon
            if hunterWithRanged then
                score = score * 0.3164
            end
        elseif slot == RANGED and class == "HUNTER" then
            score = score * 5.3224
        end
        total = total + score
        levelSum = levelSum + item.level
        count = count + 1
        if item.quality == 4 or item.quality == 5 then -- epic or legendary
            epics = epics + 1
        end
    end

    local averageLevel = count > 0 and floor(levelSum / count) or 0
    total = floor(total)
    return total, averageLevel, ScoreColor(total, epics)
end

local function ScoreSelf()
    local links = {}
    for _, slot in ipairs(GEAR_SLOTS) do
        links[slot] = GetInventoryItemLink("player", slot)
    end
    return ScoreGear(links, playerClass, true)
end

---------------------------------------------------------------------------
-- Tooltip
---------------------------------------------------------------------------

-- guid -> { gs = number, ilvl = number, color = "|cff...", time = GetTime() }
local results = {}

-- The player the GameTooltip shows right now, and whether our lines are in.
local shownGUID, shownUnit, linesAdded

local function AddLines(tooltip, gs, ilvl, color)
    if db.showGS then
        tooltip:AddLine("GearScore: " .. color .. gs .. "|r", NORMAL_FONT_COLOR:GetRGB())
    end
    if db.showILvl then
        tooltip:AddLine("iLvl: " .. color .. ilvl .. "|r", NORMAL_FONT_COLOR:GetRGB())
    end
    linesAdded = true
end

-- A result came in after the tooltip was already up: add the lines now.
local function ShowLate(guid)
    if guid ~= shownGUID or linesAdded or not GameTooltip:IsShown() then return end
    local result = results[guid]
    AddLines(GameTooltip, result.gs, result.ilvl, result.color)
    GameTooltip:Show() -- resize to fit the new lines
end

local function IsFresh(guid)
    local result = results[guid]
    return result and GetTime() - result.time < REFRESH_AFTER
end

---------------------------------------------------------------------------
-- Inspecting
---------------------------------------------------------------------------

-- A unit token that points at this player right now, or nil.
local function UnitFor(guid, hint)
    if hint and not IsSecret(hint) then
        local hintGUID = UnitGUID(hint)
        if hintGUID and not IsSecret(hintGUID) and hintGUID == guid then
            return hint
        end
    end
    local unit = UnitTokenFromGUID(guid)
    if unit and not IsSecret(unit) then
        return unit
    end
end

local pendingGUID, pendingUnit, pendingSince
local nextRequest = 0
-- While we read someone's gear, a new request would swap out the inspect
-- data we are reading, so none goes out until this is done.
local readingGUID

local function DoneReading(guid)
    if readingGUID == guid then readingGUID = nil end
end

local function ReadGear(guid, unit, attempt)
    readingGUID = guid
    local links, incomplete, any = {}, false, false
    for _, slot in ipairs(GEAR_SLOTS) do
        local link = GetInventoryItemLink(unit, slot)
        if link and not IsSecret(link) then
            links[slot] = link
            any = true
        elseif GetInventoryItemID(unit, slot) then
            incomplete = true -- the slot has an item, its link isn't here yet
        end
    end
    -- Forever sometimes answers before any item is filled in.
    if (incomplete or not any) and attempt < 10 then
        C_Timer.After(0.2, function()
            local stillThere = UnitFor(guid, unit)
            if stillThere then
                ReadGear(guid, stillThere, attempt + 1)
            else
                DoneReading(guid)
            end
        end)
        return
    end

    local _, class = UnitClass(unit)
    local function Score(try)
        local gs, ilvl, color = ScoreGear(links, class, try >= 15)
        if not gs then -- items still loading
            C_Timer.After(0.2, function() Score(try + 1) end)
            return
        end
        results[guid] = { gs = gs, ilvl = ilvl, color = color, time = GetTime() }
        DoneReading(guid)
        ShowLate(guid)
    end
    Score(1)
end

local function InspectBlocked()
    if InCombatLockdown() then return true end
    -- Blizzard's inspect window waits for or shows its own player.
    if InspectFrame and InspectFrame.unit then return true end
    if PlayerSpellsFrame and PlayerSpellsFrame.IsInspecting and PlayerSpellsFrame:IsInspecting() then
        return true
    end
    return false
end

-- While the tooltip shows a player we have no fresh result for, this frame
-- runs and sends the inspect request as soon as it is allowed to.
local requester = CreateFrame("Frame")
requester:Hide()
local sinceTick = 0

requester:SetScript("OnUpdate", function(self, elapsed)
    sinceTick = sinceTick + elapsed
    if sinceTick < TICK then return end
    sinceTick = 0

    local guid = shownGUID
    if not guid or not GameTooltip:IsShown() or IsFresh(guid) then
        self:Hide()
        return
    end
    local now = GetTime()
    if pendingGUID and now - pendingSince < ANSWER_TIMEOUT then return end
    pendingGUID = nil
    if readingGUID or now < nextRequest or InspectBlocked() then return end

    local unit = UnitFor(guid, shownUnit)
    if not unit then
        self:Hide()
        return
    end
    if not (CanInspect(unit) or CheckInteractDistance(unit, 1)) then return end

    pendingGUID, pendingUnit, pendingSince = guid, unit, now
    nextRequest = now + REQUEST_GAP
    self:Hide()
    NotifyInspect(unit)
end)

local function OnUnitTooltip(tooltip, data)
    if tooltip ~= GameTooltip or not db then return end
    if not db.showGS and not db.showILvl then return end

    local guid = data and data.guid
    if not guid or IsSecret(guid) or not guid:find("^Player%-") then return end
    local _, unit = tooltip:GetUnit()
    shownGUID, shownUnit = guid, unit

    if guid == playerGUID then
        AddLines(tooltip, ScoreSelf())
        return
    end
    local result = results[guid]
    if result then
        AddLines(tooltip, result.gs, result.ilvl, result.color)
    end
    if not IsFresh(guid) then
        requester:Show()
    end
end

local function OnTooltipCleared()
    shownGUID, shownUnit, linesAdded = nil, nil, false
end

---------------------------------------------------------------------------
-- Options
---------------------------------------------------------------------------

local category

local function SetupOptions()
    category = Settings.RegisterVerticalLayoutCategory("Simple GS & iLvl")
    local boolean = Settings.VarType.Boolean

    local showGS = Settings.RegisterAddOnSetting(category, "SimpleGSiLvl_ShowGS", "showGS", db,
        boolean, "Show GearScore", true)
    Settings.CreateCheckbox(category, showGS, "Shows the player's GearScore in their tooltip.")

    local showILvl = Settings.RegisterAddOnSetting(category, "SimpleGSiLvl_ShowILvl", "showILvl", db,
        boolean, "Show item level", true)
    Settings.CreateCheckbox(category, showILvl, "Shows the player's average item level in their tooltip.")

    Settings.RegisterAddOnCategory(category)
end

SLASH_SIMPLEGSILVL1 = "/sgi"
SLASH_SIMPLEGSILVL2 = "/simplegs"
SlashCmdList.SIMPLEGSILVL = function()
    Settings.OpenToCategory(category:GetID())
end

---------------------------------------------------------------------------
-- Events
---------------------------------------------------------------------------

local events = CreateFrame("Frame")
events:RegisterEvent("ADDON_LOADED")
events:RegisterEvent("PLAYER_LOGIN")
events:RegisterEvent("INSPECT_READY")

events:SetScript("OnEvent", function(_, event, arg)
    if event == "ADDON_LOADED" and arg == ADDON_NAME then
        SimpleGSiLvlDB = SimpleGSiLvlDB or {}
        db = SimpleGSiLvlDB
        if db.showGS == nil then db.showGS = true end
        if db.showILvl == nil then db.showILvl = true end
        SetupOptions()
        TooltipDataProcessor.AddTooltipPostCall(Enum.TooltipDataType.Unit, OnUnitTooltip)
        GameTooltip:HookScript("OnTooltipCleared", OnTooltipCleared)
    elseif event == "PLAYER_LOGIN" then
        playerGUID = UnitGUID("player")
        playerClass = select(2, UnitClass("player"))
    elseif event == "INSPECT_READY" then
        local guid = arg
        if not guid or IsSecret(guid) or not guid:find("^Player%-") then return end
        local hint
        if guid == pendingGUID then
            hint, pendingGUID = pendingUnit, nil
        end
        -- Also take answers to inspects that others asked for (the inspect
        -- window, other addons): reading them costs nothing.
        local unit = UnitFor(guid, hint)
        if unit then
            ReadGear(guid, unit, 1)
        end
    end
end)
