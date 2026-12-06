/* global THREE */

let scene = null;
let camera = null;
let renderer = null;
let clock = null;
let loader = null;
let controls = null;

let zombies = [];
let emergingZombies = [];
let dirtPatches = [];
let bullets = [];
let beamEffects = [];
let trees = [];
let bushes = [];
let grassBlades = [];
let bloodParticles = [];
let stars = [];
let clouds = [];
let fallingLeaves = [];

let cachedZombieGltf = null;
let zombieGltfLoading = false;
let zombieGltfFailed = false;
const pendingZombieCallbacks = [];

let cachedTreeGltf = null;
let treeGltfLoading = false;
const pendingTreeCallbacks = [];
const TREE_MODEL_URLS = [
    'realistic-tree.glb',
    'https://raw.githubusercontent.com/KhronosGroup/glTF-Sample-Models/master/2.0/CesiumMilkTruck/glTF-Binary/CesiumMilkTruck.glb'
];

let sharedWoodTex = null;
let sharedCabinWoodTex = null;
let sharedStoneTex = null;

let ambientLightRef = null;
let moonLightRef = null;
let flashlightBeamMesh = null;
let flashlightSpotSpotLight = null;

let wallColliders = [];
let cabinDoorColliders = [];
const CABIN_POS = { x: 16, z: -14 };
const CABIN_SIZE = { halfW: 4.5, halfD: 4.5 };

const SHED_POS = { x: -14, z: -12 };
const SHED_SIZE = { halfW: 3.1, halfD: 2.7 };
const shedDoorPos = { x: SHED_POS.x, z: SHED_POS.z + SHED_SIZE.halfD };
let shedHealAccumulator = 0;
let wasPlayerInShed = false;

let cabinDoorGroup = null;
const cabinDoorClosedAngle = 0;
const cabinDoorOpenAngle = -Math.PI * 0.52;
let cabinDoorTargetAngle = 0;
let cabinDoorIsOpen = false;
let cabinDoorBroken = false;
let cabinDoorBreachTimer = 0;
const CABIN_DOOR_BREAK_TIME = 6.0;
const cabinDoorPos = { x: CABIN_POS.x, z: CABIN_POS.z + CABIN_SIZE.halfD };

const MAP_LIMIT = 90;

const BOSS_SPAWN_TIME = 90;
const BOSS_MAX_HP = 50;
const BOSS_RAGE_HITS = 35;
const BOSS_SCALE = 2.45;

let bossSpawned = false;
let bossDefeated = false;
let bossMesh = null;
let bossState = {
    hp: BOSS_MAX_HP,
    hitsTaken: 0,
    enraged: false,
    attackTimer: 4.0,
    nextAttackIndex: 0,
    summonTimer: 7.0,
    dying: false,
    deathTimer: 0,
    jumping: false,
    jumpTimer: 0,
    crouching: false,
    crouchTimer: 0,
    jumpStart: null,
    jumpTarget: null,
    jumpHeight: 6.5,
    lastTouchTime: 0,
    mixer: null,
    walkAction: null,
    attackAction: null,
    limbGroup: null,
    hitFlash: 0
};

let thrownRocks = [];
let warningZones = [];
let shardParticles = [];

let keyPickupMesh = null;
let hasExitKey = false;
let exitDoorGroup = null;
let exitDoorLeaf = null;
const exitDoorPos = { x: 0, z: -MAP_LIMIT + 1.4 };
let doorOpeningStarted = false;
let doorOpenTimer = 0;
let doorOpened = false;
let victoryTriggered = false;
let winRedirectInterval = null;

let grenadeCount = 0;
let grenadePickup = null;
let grenadeRespawnTimer = 0;
let thrownGrenades = [];
let explosionParticles = [];

let bandageCount = 1;
let bandageHandModel = null;
let bandagePickups = [];
let bandageSpawnTimer = 0;

let flashlight = null;
let flashlightTarget = null;
let isFlashlightOn = false;

let mouseSensitivity = 1.0;
let gameBrightness = 100;

let introFinished = false;
let bloodSplatterTriggered = false;
let isInMenu = true;
let introTimers = [];
let topAlertTimeout = null;

let playerHealth = 5;
let kills = 0;
let gameTime = 0;
let lastShootTime = 0;
const BLASTER_COOLDOWN = 220;
const FIST_COOLDOWN = 300;
const BANDAGE_COOLDOWN = 650;

const MAX_CHARGE_TIME = 4.0;
const MIN_BEAM_DAMAGE = 1;
const MAX_BEAM_DAMAGE = 5;
let isChargingShot = false;
let shotChargeTime = 0;
let shotRaycaster = null;

const PHASE_DURATION = 15;
const MAX_PHASES = 5;
let currentPhase = 0;
let spawnTimer = 0;

const PHASE_CONFIG = {
    1: { interval: 5.5, count: 1, title: 'PHASE 1 / 5', subtitle: 'Something stirs in pitch darkness...' },
    2: { interval: 4.4, count: 1, title: 'PHASE 2 / 5', subtitle: 'Bones rattle beyond your flashlight...' },
    3: { interval: 3.4, count: 1, title: 'PHASE 3 / 5', subtitle: 'The woods grow closer in the dark...' },
    4: { interval: 2.5, count: 2, title: 'PHASE 4 / 5', subtitle: 'A skeleton pack surrounds you!' },
    5: { interval: 10.0, count: 1, title: 'PHASE 5 / 5', subtitle: 'Silence before the Giant rises...' }
};

let redirectInterval = null;
let isGameOver = false;

const MAX_ROOM_PLAYERS = 3;
const FRIENDLY_FIRE = false;
const ROOMS_STORAGE_KEY = 'forest_online_rooms_v2';
const RELAY_STORAGE_KEY = 'forest_online_relay_url';

const localPlayerId = 'player_' + Math.random().toString(36).slice(2, 8);
const remotePlayers = new Map();
let onlineState = {
    mode: 'solo',
    roomCode: '',
    roomPassword: '',
    isHost: false,
    matchStarted: true,
    players: []
};

let relaySocket = null;
let relayConnected = false;

const roomChannel =
    typeof BroadcastChannel !== 'undefined' ?
    new BroadcastChannel('forest_survival_rooms_v2') :
    null;

function getHpValue(val) {
    return typeof val === 'number' && !Number.isNaN(val) ? val : 5;
}

function getConfiguredRelayUrl() {
    const queryParam = new URLSearchParams(window.location.search).get('relay');
    if (queryParam && queryParam.trim()) return queryParam.trim();
    if (window.ONLINE_RELAY_URL && String(window.ONLINE_RELAY_URL).trim()) {
        return String(window.ONLINE_RELAY_URL).trim();
    }
    try {
        return localStorage.getItem(RELAY_STORAGE_KEY) || '';
    } catch (err) {
        return '';
    }
}

function loadRoomsRegistry() {
    try {
        const raw = localStorage.getItem(ROOMS_STORAGE_KEY) || sessionStorage.getItem('forest_online_rooms');
        return raw ? JSON.parse(raw) : [];
    } catch (err) {
        return [];
    }
}

function saveRoomsRegistry(rooms) {
    try {
        const serialized = JSON.stringify(rooms);
        localStorage.setItem(ROOMS_STORAGE_KEY, serialized);
        sessionStorage.setItem('forest_online_rooms', serialized);
    } catch (err) {
        // Ignore storage errors
    }
}

function upsertRemoteRoomInRegistry(roomObj) {
    if (!roomObj || !roomObj.code) return;
    const rooms = loadRoomsRegistry();
    const idx = rooms.findIndex(function(r) {
        return r.code === roomObj.code;
    });
    if (idx >= 0) {
        rooms[idx] = roomObj;
    } else {
        rooms.unshift(roomObj);
    }
    saveRoomsRegistry(rooms);
}

function removeRoomFromRegistry(code) {
    const rooms = loadRoomsRegistry().filter(function(r) {
        return r.code !== code;
    });
    saveRoomsRegistry(rooms);
}

function broadcastRoomEvent(payload, includeRoomSnapshot) {
    const enriched = Object.assign({}, payload);
    if (includeRoomSnapshot && onlineState.roomCode) {
        const rooms = loadRoomsRegistry();
        const found = rooms.find(function(r) {
            return r.code === onlineState.roomCode;
        });
        if (found) {
            enriched.roomSnapshot = found;
        }
    }

    if (roomChannel) {
        roomChannel.postMessage(enriched);
    }

    if (relaySocket && relaySocket.readyState === WebSocket.OPEN) {
        relaySocket.send(JSON.stringify(enriched));
    }
}

function connectRelayServer(url) {
    const targetUrl = String(url || '').trim();
    if (!targetUrl) return;
    try {
        localStorage.setItem(RELAY_STORAGE_KEY, targetUrl);
    } catch (err) {
        // Ignore storage errors
    }

    if (relaySocket) {
        try {
            relaySocket.close();
        } catch (err) {
            // Ignore close error
        }
        relaySocket = null;
    }

    try {
        const ws = new WebSocket(targetUrl);
        relaySocket = ws;

        ws.addEventListener('open', function() {
            relayConnected = true;
            updateRelayBadge();
            if (onlineState.roomCode) {
                broadcastRoomEvent({ type: 'rooms_updated', roomCode: onlineState.roomCode }, true);
            }
        });

        ws.addEventListener('close', function() {
            relayConnected = false;
            updateRelayBadge();
        });

        ws.addEventListener('error', function() {
            relayConnected = false;
            updateRelayBadge();
        });

        ws.addEventListener('message', function(event) {
            try {
                const msg = JSON.parse(event.data);
                handleIncomingNetworkMessage(msg);
            } catch (err) {
                // Ignore non-JSON relay frames
            }
        });
    } catch (err) {
        relayConnected = false;
        updateRelayBadge();
    }
}

function updateRelayBadge() {
    if (!relayStatusBadgeEl) return;
    if (relayConnected) {
        relayStatusBadgeEl.textContent = 'CROSS-DEVICE RELAY: ONLINE';
        relayStatusBadgeEl.classList.add('connected');
    } else {
        relayStatusBadgeEl.textContent = 'LOCAL / LAN SYNC';
        relayStatusBadgeEl.classList.remove('connected');
    }
}

function handleIncomingNetworkMessage(msg) {
    if (!msg || !msg.type) return;

    if (msg.roomSnapshot && msg.roomSnapshot.code) {
        upsertRemoteRoomInRegistry(msg.roomSnapshot);
    }

    if (msg.type === 'room_closed' && msg.roomCode) {
        removeRoomFromRegistry(msg.roomCode);
        renderRoomsList();
        refreshActiveRoomFromRegistry();
        return;
    }

    if (msg.type === 'rooms_updated') {
        renderRoomsList();
        refreshActiveRoomFromRegistry();
    } else if (msg.type === 'room_start' && msg.roomCode === onlineState.roomCode) {
        onlineState.matchStarted = true;
        startOnlineMatchSession();
    } else if (
        msg.type === 'player_sync' &&
        msg.roomCode === onlineState.roomCode &&
        msg.playerId !== localPlayerId
    ) {
        syncRemotePlayerState(msg);
    } else if (
        msg.type === 'item_drop' &&
        msg.roomCode === onlineState.roomCode &&
        msg.senderId !== localPlayerId
    ) {
        spawnDroppedWorldItem(
            msg.itemType,
            new THREE.Vector3(msg.x, msg.y, msg.z),
            new THREE.Vector3(msg.vx, msg.vy, msg.vz),
            msg.itemId
        );
    } else if (msg.type === 'item_pickup' && msg.roomCode === onlineState.roomCode) {
        removeDroppedWorldItemById(msg.itemId);
    }
}

function refreshActiveRoomFromRegistry() {
    if (!onlineState.roomCode) return;
    const rooms = loadRoomsRegistry();
    const room = rooms.find(function(r) {
        return r.code === onlineState.roomCode;
    });
    if (!room) {
        onlineState.roomCode = '';
        onlineState.players = [];
        onlineState.isHost = false;
        updateOnlineRoomUI();
        return;
    }
    onlineState.players = room.players || [];
    onlineState.isHost = room.players.some(function(p) {
        return p.id === localPlayerId && p.isHost;
    });
    ensureRemotePlayerMeshes();
    updateOnlineRoomUI();
    if (room.started && !onlineState.matchStarted && isInMenu) {
        onlineState.matchStarted = true;
        startOnlineMatchSession();
    }
}

const bgMusic = new Audio('music.mp3');
bgMusic.loop = true;
bgMusic.volume = 0.4;
let isMusicEnabled = true;

let windGainNode = null;
let windFilterNode = null;
let grassRustleGainNode = null;
let grassRustleFilterNode = null;

let stamina = 100;
const maxStamina = 100;
let isRunning = false;
let staminaExhausted = false;

let verticalVelocity = 0;
let isGrounded = true;
const GRAVITY = 28.0;
const JUMP_FORCE = 9.2;
const JUMP_FORWARD_BOOST = 8.5;
const EYE_HEIGHT = 1.6;

let currentWeapon = 'blaster';
let weaponModel = null;
let fistModel = null;
let grenadeHandModel = null;
let isAnimating = false;

let audioCtx = null;

let moveForward = false;
let moveBackward = false;
let moveLeft = false;
let moveRight = false;
let shiftPressed = false;
let velocity = null;
let direction = null;

const introCutsceneEl = document.getElementById('intro-cutscene');
const introLine1El = document.getElementById('intro-line-1');
const introLine2El = document.getElementById('intro-line-2');
const introLine3El = document.getElementById('intro-line-3');
const skipIntroBtn = document.getElementById('skip-intro-btn');
const topSpawnAlertEl = document.getElementById('top-spawn-alert');
const sideToastStackEl = document.getElementById('side-toast-stack');
const uiEl = document.getElementById('ui');
const mainMenuEl = document.getElementById('main-menu');
const playGameBtn = document.getElementById('play-game-btn');
const backToMenuBtn = document.getElementById('back-to-menu-btn');

const crosshairEl = document.getElementById('crosshair');
const chargeHudEl = document.getElementById('charge-hud');
const chargeDmgValueEl = document.getElementById('charge-dmg-value');
const chargePercentEl = document.getElementById('charge-percent');
const chargeBarEl = document.getElementById('charge-bar');

const healthEl = document.getElementById('health');
const grenadeCountEl = document.getElementById('grenade-count');
const bandageCountEl = document.getElementById('bandage-count');
const keyStatusEl = document.getElementById('key-status');
const flashlightStatusEl = document.getElementById('flashlight-status');
const phaseIndicatorEl = document.getElementById('phase-indicator');
const staminaBarEl = document.getElementById('stamina-bar');
const weaponEl = document.getElementById('current-weapon');
const killsEl = document.getElementById('kills');
const timerEl = document.getElementById('timer');

const relayStatusBadgeEl = document.getElementById('relay-status-badge');
const relayUrlInputEl = document.getElementById('relay-url-input');
const connectRelayBtn = document.getElementById('connect-relay-btn');
const createRoomNameEl = document.getElementById('room-name-input');
const createRoomPassEl = document.getElementById('room-pass-input');
const createRoomBtn = document.getElementById('create-room-btn');
const joinRoomCodeEl = document.getElementById('join-room-code-input');
const joinByCodeBtn = document.getElementById('join-by-code-btn');
const refreshRoomsBtn = document.getElementById('refresh-rooms-btn');
const roomsListEl = document.getElementById('rooms-list');
const joinRoomPassEl = document.getElementById('join-room-pass-input');
const activeRoomPanelEl = document.getElementById('active-room-panel');
const activeRoomTitleEl = document.getElementById('active-room-title');
const copyRoomCodeBtn = document.getElementById('copy-room-code-btn');
const roomPlayersListEl = document.getElementById('room-players-list');
const startRoomMatchBtn = document.getElementById('start-room-match-btn');
const leaveRoomBtn = document.getElementById('leave-room-btn');
const onlineStatusBadgeEl = document.getElementById('online-status-badge');

const bossHudEl = document.getElementById('boss-hud');
const bossHpTextEl = document.getElementById('boss-hp-text');
const bossHpBarEl = document.getElementById('boss-hp-bar');
const escapePromptEl = document.getElementById('escape-prompt');

const victoryScreenEl = document.getElementById('victory-screen');
const winScoreEl = document.getElementById('win-score');
const winTimeEl = document.getElementById('win-time');
const winRedirectTimerEl = document.getElementById('win-redirect-timer');

const gameOverEl = document.getElementById('game-over');
const finalScoreEl = document.getElementById('final-score');
const finalTimeEl = document.getElementById('final-time');
const redirectTimerEl = document.getElementById('redirect-timer');
const restartBtn = document.getElementById('restart-btn');
const musicToggleBtn = document.getElementById('music-toggle-btn');
const highScoresList = document.getElementById('high-scores-list');
const gameOverScores = document.getElementById('game-over-scores');

const sensSliderEl = document.getElementById('sens-slider');
const sensValueEl = document.getElementById('sens-value');
const brightnessSliderEl = document.getElementById('brightness-slider');
const brightnessValueEl = document.getElementById('brightness-value');
const resetSettingsBtn = document.getElementById('reset-settings-btn');

// --- HORROR UI & BLOOD SPLATTER OVERLAY ---
function injectHorrorStylesAndBloodCanvas() {
    if (!document.getElementById('horror-theme-style')) {
        const styleEl = document.createElement('style');
        styleEl.id = 'horror-theme-style';
        styleEl.textContent = `
            #blood-splatter-overlay {
                position: fixed;
                inset: 0;
                width: 100vw;
                height: 100vh;
                pointer-events: none;
                z-index: 95;
                opacity: 0;
                transition: opacity 0.55s ease;
            }
            #blood-splatter-overlay.visible {
                opacity: 1;
            }
            #blood-splatter-overlay.fade-out {
                opacity: 0;
                transition: opacity 1.15s ease;
            }
            #main-menu, #ui, .menu-card, .hud-panel, .hud-box, .side-toast {
                background-color: rgba(6, 3, 4, 0.9) !important;
                border-color: rgba(145, 12, 24, 0.5) !important;
                color: #ddd0d0 !important;
                box-shadow: 0 0 32px rgba(0, 0, 0, 0.95), inset 0 0 22px rgba(85, 4, 10, 0.42);
            }
            .tab-btn.active, button:hover {
                border-color: #c21528 !important;
                box-shadow: 0 0 16px rgba(194, 21, 40, 0.52);
            }
            #vignette-darkness {
                position: fixed;
                inset: 0;
                pointer-events: none;
                z-index: 12;
                background: radial-gradient(circle at center, rgba(0,0,0,0.22) 18%, rgba(2,1,2,0.78) 64%, rgba(0,0,0,0.97) 100%);
            }
        `;
        document.head.appendChild(styleEl);
    }

    if (!document.getElementById('vignette-darkness')) {
        const vig = document.createElement('div');
        vig.id = 'vignette-darkness';
        document.body.appendChild(vig);
    }

    if (!document.getElementById('blood-splatter-overlay')) {
        const bloodCanvas = document.createElement('canvas');
        bloodCanvas.id = 'blood-splatter-overlay';
        bloodCanvas.width = window.innerWidth;
        bloodCanvas.height = window.innerHeight;
        document.body.appendChild(bloodCanvas);
    }
}

function playBloodSplatterIntroEffect(onDone) {
    if (bloodSplatterTriggered) {
        if (onDone) onDone();
        return;
    }
    bloodSplatterTriggered = true;

    const canvas = document.getElementById('blood-splatter-overlay');
    if (!canvas) {
        if (onDone) onDone();
        return;
    }

    canvas.width = window.innerWidth;
    canvas.height = window.innerHeight;
    const ctx = canvas.getContext('2d');
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    canvas.classList.remove('fade-out');
    canvas.classList.add('visible');

    playSound('explosion');

    const splashes = [];
    for (let i = 0; i < 48; i++) {
        splashes.push({
            x: Math.random() * canvas.width,
            y: Math.random() * canvas.height,
            r: 20 + Math.random() * 92,
            dripLen: 25 + Math.random() * 165,
            dripSpeed: 32 + Math.random() * 72,
            alpha: 0.6 + Math.random() * 0.38
        });
    }

    for (let j = 0; j < 20; j++) {
        const ang = (j / 20) * Math.PI * 2;
        const dist = 25 + Math.random() * 190;
        splashes.push({
            x: canvas.width * 0.5 + Math.cos(ang) * dist,
            y: canvas.height * 0.5 + Math.sin(ang) * dist,
            r: 28 + Math.random() * 78,
            dripLen: 30 + Math.random() * 145,
            dripSpeed: 38 + Math.random() * 68,
            alpha: 0.75 + Math.random() * 0.24
        });
    }

    let elapsed = 0;
    const totalAnimTime = 1.75;
    let lastT = performance.now();

    function drawBloodStep(nowT) {
        const dt = Math.min(0.05, (nowT - lastT) / 1000);
        lastT = nowT;
        elapsed += dt;

        ctx.clearRect(0, 0, canvas.width, canvas.height);

        const wash = ctx.createRadialGradient(
            canvas.width * 0.5,
            canvas.height * 0.5,
            canvas.width * 0.1,
            canvas.width * 0.5,
            canvas.height * 0.5,
            canvas.width * 0.78
        );
        wash.addColorStop(0, 'rgba(105, 0, 12, 0.32)');
        wash.addColorStop(1, 'rgba(42, 0, 4, 0.84)');
        ctx.fillStyle = wash;
        ctx.fillRect(0, 0, canvas.width, canvas.height);

        const spreadProgress = Math.min(1, elapsed / 0.55);

        for (let i = 0; i < splashes.length; i++) {
            const s = splashes[i];
            const currentR = s.r * (0.2 + 0.8 * spreadProgress);

            const grad = ctx.createRadialGradient(s.x, s.y, currentR * 0.1, s.x, s.y, currentR);
            grad.addColorStop(0, 'rgba(145, 4, 15, ' + s.alpha + ')');
            grad.addColorStop(0.65, 'rgba(98, 2, 10, ' + (s.alpha * 0.86) + ')');
            grad.addColorStop(1, 'rgba(50, 0, 5, 0)');

            ctx.fillStyle = grad;
            ctx.beginPath();
            ctx.arc(s.x, s.y, currentR, 0, Math.PI * 2);
            ctx.fill();

            const currentDrip = Math.min(s.dripLen, elapsed * s.dripSpeed);
            if (currentDrip > 4) {
                ctx.fillStyle = 'rgba(122, 3, 12, ' + (s.alpha * 0.94) + ')';
                ctx.beginPath();
                ctx.roundRect(s.x - currentR * 0.14, s.y + currentR * 0.25, Math.max(3, currentR * 0.28), currentDrip, 6);
                ctx.fill();
            }
        }

        if (elapsed < totalAnimTime) {
            requestAnimationFrame(drawBloodStep);
        } else {
            canvas.classList.add('fade-out');
            setTimeout(function() {
                canvas.classList.remove('visible', 'fade-out');
                ctx.clearRect(0, 0, canvas.width, canvas.height);
                if (onDone) onDone();
            }, 950);
        }
    }

    requestAnimationFrame(drawBloodStep);
}

function init() {
    if (typeof THREE === 'undefined') return;

    injectHorrorStylesAndBloodCanvas();

    velocity = new THREE.Vector3();
    direction = new THREE.Vector3();
    shotRaycaster = new THREE.Raycaster();
    bossState.jumpStart = new THREE.Vector3();
    bossState.jumpTarget = new THREE.Vector3();

    clock = new THREE.Clock();

    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x010302);
    scene.fog = new THREE.FogExp2(0x010302, 0.044);

    camera = new THREE.PerspectiveCamera(75, window.innerWidth / window.innerHeight, 0.1, 1000);

    renderer = new THREE.WebGLRenderer({ antialias: true });
    renderer.setSize(window.innerWidth, window.innerHeight);
    renderer.shadowMap.enabled = true;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 0.82;
    document.body.appendChild(renderer.domElement);

    createProceduralTextures();

    controls = new THREE.PointerLockControls(camera, document.body);
    scene.add(controls.getObject());
    controls.getObject().position.set(0, EYE_HEIGHT, 12);

    setupFlashlight();
    setupMenuAndSettingsUI();
    setupOnlineRoomsUI();
    setupIntroCutscene();

    controls.addEventListener('lock', function() {
        isInMenu = false;
        if (mainMenuEl) mainMenuEl.classList.add('hidden');
        if (uiEl) uiEl.classList.remove('hidden');
        if (currentPhase === 0 && !isGameOver && !victoryTriggered) {
            triggerPhase(1);
        }
    });

    controls.addEventListener('unlock', function() {
        cancelShotCharge();
        if (!isGameOver && !victoryTriggered && playerHealth > 0 && introFinished) {
            openMainMenu();
        }
    });

    document.addEventListener('keydown', onKeyDown);
    document.addEventListener('keyup', onKeyUp);

    if (musicToggleBtn) {
        musicToggleBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            toggleMusic();
        });
    }

    loader = new THREE.GLTFLoader();
    preloadZombieGltf();
    preloadTreeGltf();

    ambientLightRef = new THREE.AmbientLight(0x08100c, 0.24);
    scene.add(ambientLightRef);

    moonLightRef = new THREE.DirectionalLight(0x354d40, 0.32);
    moonLightRef.position.set(75, 65, -80);
    scene.add(moonLightRef);

    const eerieRedLight = new THREE.PointLight(0x990f24, 0.85, 45);
    eerieRedLight.position.set(-35, 6, -35);
    scene.add(eerieRedLight);

    createSkyAndStars();
    createCabin();
    createShedSafeZone();
    createExitFrameAndDoor();
    spawnGrenadePickup();
    spawnInitialBandages();
    createRealisticForestAndGrass();
    createDenseWindGrass();
    createFallingLeaves();
    loadWeapons();

    window.addEventListener('resize', onWindowResize);
    window.addEventListener('mousedown', onMouseDownAction);
    window.addEventListener('mouseup', onMouseUpAction);

    if (restartBtn) {
        restartBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            returnToMainMenu();
        });
    }

    updateLeaderboards();
    animate();
}

// --- SKELETON ZOMBIE GLTF LOADER (SHARED FOR ZOMBIES & GIANT BOSS) ---
function preloadZombieGltf() {
    if (!loader || typeof loader.load !== 'function' || cachedZombieGltf || zombieGltfLoading || zombieGltfFailed) {
        return;
    }
    zombieGltfLoading = true;
    loader.load(
        'skeleton-zombie.glb',
        function(gltf) {
            cachedZombieGltf = gltf;
            zombieGltfLoading = false;
            zombieGltfFailed = false;
            while (pendingZombieCallbacks.length > 0) {
                const cb = pendingZombieCallbacks.shift();
                cb(gltf);
            }
        },
        undefined,
        function() {
            zombieGltfLoading = false;
            zombieGltfFailed = true;
            while (pendingZombieCallbacks.length > 0) {
                const cb = pendingZombieCallbacks.shift();
                cb(null);
            }
        }
    );
}

function acquireZombieGltf(callback) {
    if (cachedZombieGltf) {
        callback(cachedZombieGltf);
        return;
    }
    if (zombieGltfFailed || !loader || typeof loader.load !== 'function') {
        callback(null);
        return;
    }
    pendingZombieCallbacks.push(callback);
    preloadZombieGltf();
    setTimeout(function() {
        const idx = pendingZombieCallbacks.indexOf(callback);
        if (idx !== -1) {
            pendingZombieCallbacks.splice(idx, 1);
            callback(null);
        }
    }, 1000);
}

// --- REALISTIC TREE GLTF DOWNLOADER WITH INSTANT FALLBACK ---
function preloadTreeGltf() {
    if (!loader || typeof loader.load !== 'function' || cachedTreeGltf || treeGltfLoading) {
        return;
    }
    treeGltfLoading = true;

    const tryUrlList = function(urls, idx) {
        if (idx >= urls.length) {
            treeGltfLoading = false;
            while (pendingTreeCallbacks.length > 0) {
                const cb = pendingTreeCallbacks.shift();
                cb(null);
            }
            return;
        }
        loader.load(
            urls[idx],
            function(gltf) {
                cachedTreeGltf = gltf;
                treeGltfLoading = false;
                while (pendingTreeCallbacks.length > 0) {
                    const cb = pendingTreeCallbacks.shift();
                    cb(gltf);
                }
            },
            undefined,
            function() {
                tryUrlList(urls, idx + 1);
            }
        );
    };

    tryUrlList(TREE_MODEL_URLS, 0);
}

function acquireTreeGltf(callback) {
    if (cachedTreeGltf) {
        callback(cachedTreeGltf);
        return;
    }
    if (!loader || typeof loader.load !== 'function') {
        callback(null);
        return;
    }
    pendingTreeCallbacks.push(callback);
    preloadTreeGltf();
    setTimeout(function() {
        const idx = pendingTreeCallbacks.indexOf(callback);
        if (idx !== -1) {
            pendingTreeCallbacks.splice(idx, 1);
            callback(null);
        }
    }, 1400);
}

function groundModelToFloor(modelObj, targetHeight) {
    if (!modelObj) return;
    modelObj.updateMatrixWorld(true);
    const box = new THREE.Box3().setFromObject(modelObj);
    if (!box.isEmpty()) {
        const sizeY = box.max.y - box.min.y;
        if (typeof targetHeight === 'number' && targetHeight > 0 && sizeY > 0.01) {
            const scaleFactor = targetHeight / sizeY;
            modelObj.scale.multiplyScalar(scaleFactor);
            modelObj.updateMatrixWorld(true);
            box.setFromObject(modelObj);
        }
        modelObj.position.y -= box.min.y;
        modelObj.updateMatrixWorld(true);
    }
}

function pickWalkClip(animations) {
    if (!Array.isArray(animations) || animations.length === 0) return null;
    const walkMatch = animations.find(function(clip) {
        const n = (clip.name || '').toLowerCase();
        return n.includes('walk') || n.includes('move') || n.includes('run');
    });
    if (walkMatch) return walkMatch;

    const nonAttack = animations.find(function(clip) {
        const n = (clip.name || '').toLowerCase();
        return !n.includes('attack') && !n.includes('punch') && !n.includes('hit') && !n.includes('swing');
    });
    return nonAttack || animations[0];
}

function bindZombieMovementAnimation(rootObj, gltfData, targetData) {
    if (!gltfData || !Array.isArray(gltfData.animations) || gltfData.animations.length === 0) return;
    const mixer = new THREE.AnimationMixer(rootObj);
    const clip = pickWalkClip(gltfData.animations);
    const action = clip ? mixer.clipAction(clip) : null;
    if (action) {
        action.loop = THREE.LoopRepeat;
        action.paused = false;
        action.play();
    }
    targetData.mixer = mixer;
    targetData.walkAction = action;
}

function setBossWalkAnimationPaused(paused) {
    if (bossState && bossState.walkAction) {
        bossState.walkAction.paused = Boolean(paused);
    }
}

function updateZombieMoveAnim(targetData, isMoving, delta) {
    if (!targetData) return;
    if (targetData.mixer) {
        if (targetData.walkAction) {
            targetData.walkAction.paused = !isMoving;
        }
        if (isMoving) {
            targetData.mixer.update(delta);
        }
    }
    if (targetData.limbGroup && targetData.limbGroup.userData) {
        const ud = targetData.limbGroup.userData;
        if (isMoving) {
            ud.walkPhase = (ud.walkPhase || 0) + delta * 9.0;
            const sw = Math.sin(ud.walkPhase) * 0.58;
            if (ud.legL) ud.legL.rotation.x = sw;
            if (ud.legR) ud.legR.rotation.x = -sw;
            if (ud.armL) ud.armL.rotation.x = Math.PI / 2.3 - sw * 0.42;
            if (ud.armR) ud.armR.rotation.x = Math.PI / 2.3 + sw * 0.42;
            if (ud.head) {
                ud.head.rotation.z = Math.sin(ud.walkPhase * 0.5) * 0.08;
                ud.head.position.y = (ud.baseHeadY || 1.5) + Math.abs(Math.cos(ud.walkPhase)) * 0.04;
            }
        } else {
            if (ud.legL) ud.legL.rotation.x = THREE.MathUtils.lerp(ud.legL.rotation.x, 0, delta * 12);
            if (ud.legR) ud.legR.rotation.x = THREE.MathUtils.lerp(ud.legR.rotation.x, 0, delta * 12);
            if (ud.head) {
                ud.head.rotation.z = THREE.MathUtils.lerp(ud.head.rotation.z, 0, delta * 10);
            }
        }
    }
}

// --- PLAYER CHARACTER MESH ---
function createPlayerCharacterMesh(accentHex) {
    const colorCode = typeof accentHex === 'number' ? accentHex : 0x2c6e91;
    const group = new THREE.Group();

    const suitMat = new THREE.MeshStandardMaterial({
        color: colorCode,
        roughness: 0.65,
        metalness: 0.2
    });
    const vestMat = new THREE.MeshStandardMaterial({
        color: 0x1c211e,
        roughness: 0.78,
        metalness: 0.35
    });
    const skinMat = new THREE.MeshStandardMaterial({
        color: 0xc99270,
        roughness: 0.72
    });
    const visorMat = new THREE.MeshStandardMaterial({
        color: 0x39e5ff,
        emissive: 0x0c4a5e,
        emissiveIntensity: 0.55,
        roughness: 0.2,
        metalness: 0.6
    });

    const torso = new THREE.Mesh(new THREE.BoxGeometry(0.52, 0.68, 0.28), suitMat);
    torso.position.y = 1.12;
    group.add(torso);

    const vest = new THREE.Mesh(new THREE.BoxGeometry(0.56, 0.52, 0.32), vestMat);
    vest.position.y = 1.16;
    group.add(vest);

    const headGroup = new THREE.Group();
    headGroup.position.set(0, 1.66, 0);

    const head = new THREE.Mesh(new THREE.BoxGeometry(0.32, 0.34, 0.32), skinMat);
    headGroup.add(head);

    const hair = new THREE.Mesh(
        new THREE.BoxGeometry(0.34, 0.14, 0.34),
        new THREE.MeshStandardMaterial({ color: 0x4b2e19, roughness: 0.85 })
    );
    hair.position.set(0, 0.14, -0.01);
    headGroup.add(hair);

    const visor = new THREE.Mesh(new THREE.BoxGeometry(0.3, 0.08, 0.06), visorMat);
    visor.position.set(0, 0.02, 0.16);
    headGroup.add(visor);

    group.add(headGroup);

    const leftArmPivot = new THREE.Group();
    leftArmPivot.position.set(-0.34, 1.38, 0);
    const leftArm = new THREE.Mesh(new THREE.BoxGeometry(0.14, 0.54, 0.14), suitMat);
    leftArm.position.y = -0.24;
    leftArmPivot.add(leftArm);
    group.add(leftArmPivot);

    const rightArmPivot = new THREE.Group();
    rightArmPivot.position.set(0.34, 1.38, 0);
    const rightArm = new THREE.Mesh(new THREE.BoxGeometry(0.14, 0.54, 0.14), suitMat);
    rightArm.position.y = -0.24;
    const rifle = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.1, 0.42), vestMat);
    rifle.position.set(0, -0.36, 0.16);
    rightArmPivot.add(rightArm, rifle);
    group.add(rightArmPivot);

    const leftLegPivot = new THREE.Group();
    leftLegPivot.position.set(-0.14, 0.78, 0);
    const leftLeg = new THREE.Mesh(new THREE.BoxGeometry(0.17, 0.76, 0.18), vestMat);
    leftLeg.position.y = -0.38;
    leftLegPivot.add(leftLeg);
    group.add(leftLegPivot);

    const rightLegPivot = new THREE.Group();
    rightLegPivot.position.set(0.14, 0.78, 0);
    const rightLeg = new THREE.Mesh(new THREE.BoxGeometry(0.17, 0.76, 0.18), vestMat);
    rightLeg.position.y = -0.38;
    rightLegPivot.add(rightLeg);
    group.add(rightLegPivot);

    group.userData = {
        headGroup: headGroup,
        leftArmPivot: leftArmPivot,
        rightArmPivot: rightArmPivot,
        leftLegPivot: leftLegPivot,
        rightLegPivot: rightLegPivot,
        walkPhase: 0
    };

    return group;
}

function animateCharacterLimbs(charMesh, speedFactor, delta) {
    if (!charMesh || !charMesh.userData) return;
    const ud = charMesh.userData;
    if (speedFactor > 0.05) {
        ud.walkPhase += delta * (7 + speedFactor * 6);
        const swing = Math.sin(ud.walkPhase) * Math.min(0.65, speedFactor * 0.45);
        ud.leftLegPivot.rotation.x = swing;
        ud.rightLegPivot.rotation.x = -swing;
        ud.leftArmPivot.rotation.x = -swing * 0.7;
        ud.rightArmPivot.rotation.x = -0.35 + swing * 0.4;
    } else {
        ud.leftLegPivot.rotation.x = THREE.MathUtils.lerp(ud.leftLegPivot.rotation.x, 0, delta * 10);
        ud.rightLegPivot.rotation.x = THREE.MathUtils.lerp(ud.rightLegPivot.rotation.x, 0, delta * 10);
        ud.leftArmPivot.rotation.x = THREE.MathUtils.lerp(ud.leftArmPivot.rotation.x, 0, delta * 10);
        ud.rightArmPivot.rotation.x = THREE.MathUtils.lerp(ud.rightArmPivot.rotation.x, -0.35, delta * 10);
    }
}

// --- ONLINE ROOMS & CROSS-DEVICE JOIN BY CODE ---
function setupOnlineRoomsUI() {
    if (roomChannel) {
        roomChannel.onmessage = function(event) {
            handleIncomingNetworkMessage(event && event.data ? event.data : null);
        };
    }

    window.addEventListener('storage', function(e) {
        if (e.key === ROOMS_STORAGE_KEY) {
            renderRoomsList();
            refreshActiveRoomFromRegistry();
        }
    });

    const initialRelay = getConfiguredRelayUrl();
    if (relayUrlInputEl && initialRelay) {
        relayUrlInputEl.value = initialRelay;
    }
    if (initialRelay) {
        connectRelayServer(initialRelay);
    }
    updateRelayBadge();

    if (connectRelayBtn) {
        connectRelayBtn.addEventListener('click', function() {
            const val = relayUrlInputEl ? relayUrlInputEl.value.trim() : '';
            if (!val) return;
            connectRelayServer(val);
        });
    }

    if (createRoomBtn) {
        createRoomBtn.addEventListener('click', function() {
            const rawTitle = createRoomNameEl ? createRoomNameEl.value.trim() : '';
            const title = rawTitle || 'Squad_' + localPlayerId.slice(-4);
            const password = createRoomPassEl ? createRoomPassEl.value.trim() : '';

            const rooms = loadRoomsRegistry();
            let roomCode = 'RM-' + Math.floor(1000 + Math.random() * 9000);
            while (rooms.some(function(r) { return r.code === roomCode; })) {
                roomCode = 'RM-' + Math.floor(1000 + Math.random() * 9000);
            }

            const newRoom = {
                code: roomCode,
                title: title,
                password: password,
                maxPlayers: MAX_ROOM_PLAYERS,
                started: false,
                players: [{
                    id: localPlayerId,
                    name: 'Host (' + localPlayerId.slice(-4) + ')',
                    isHost: true,
                    hp: 5,
                    inDoor: false
                }]
            };

            rooms.unshift(newRoom);
            saveRoomsRegistry(rooms);

            onlineState = {
                mode: 'host',
                roomCode: roomCode,
                roomPassword: password,
                isHost: true,
                matchStarted: false,
                players: newRoom.players
            };

            broadcastRoomEvent({ type: 'rooms_updated', roomCode: roomCode }, true);

            if (joinRoomCodeEl) joinRoomCodeEl.value = roomCode;
            updateOnlineRoomUI();
            renderRoomsList();
        });
    }

    if (joinByCodeBtn) {
        joinByCodeBtn.addEventListener('click', function() {
            const codeVal = joinRoomCodeEl ? joinRoomCodeEl.value.trim().toUpperCase() : '';
            if (!codeVal) {
                window.alert('Enter a room code (e.g., RM-1234).');
                return;
            }
            joinExistingRoom(codeVal);
        });
    }

    if (copyRoomCodeBtn) {
        copyRoomCodeBtn.addEventListener('click', function() {
            if (!onlineState.roomCode) return;
            if (navigator.clipboard && navigator.clipboard.writeText) {
                navigator.clipboard.writeText(onlineState.roomCode).catch(function() {});
            }
            const prevText = copyRoomCodeBtn.textContent;
            copyRoomCodeBtn.textContent = 'Copied!';
            setTimeout(function() {
                copyRoomCodeBtn.textContent = prevText;
            }, 1200);
        });
    }

    if (refreshRoomsBtn) {
        refreshRoomsBtn.addEventListener('click', function() {
            renderRoomsList();
            refreshActiveRoomFromRegistry();
        });
    }

    if (startRoomMatchBtn) {
        startRoomMatchBtn.addEventListener('click', function() {
            if (!onlineState.isHost || !onlineState.roomCode) return;

            const rooms = loadRoomsRegistry();
            const room = rooms.find(function(r) {
                return r.code === onlineState.roomCode;
            });
            if (room) {
                room.started = true;
                saveRoomsRegistry(rooms);
            }

            onlineState.matchStarted = true;
            broadcastRoomEvent({ type: 'room_start', roomCode: onlineState.roomCode }, true);
            startOnlineMatchSession();
        });
    }

    if (leaveRoomBtn) {
        leaveRoomBtn.addEventListener('click', function() {
            leaveCurrentOnlineRoom();
        });
    }

    renderRoomsList();
    updateOnlineRoomUI();
}

function renderRoomsList() {
    if (!roomsListEl) return;
    const rooms = loadRoomsRegistry();

    if (rooms.length === 0) {
        roomsListEl.innerHTML =
            '<div class="empty-rooms">No active rooms yet. Create one or join by code.</div>';
        return;
    }

    roomsListEl.innerHTML = '';
    rooms.forEach(function(room) {
        const count = room.players && room.players.length ? room.players.length : 1;
        const isFull = count >= MAX_ROOM_PLAYERS;
        const lockIcon = room.password ? 'Locked' : 'Open';

        const row = document.createElement('div');
        row.className = 'room-item';

        const info = document.createElement('div');
        info.innerHTML =
            '<strong>' +
            room.title +
            '</strong> [<b>' +
            room.code +
            '</b>] — ' +
            count +
            '/' +
            MAX_ROOM_PLAYERS +
            ' (' +
            lockIcon +
            ')';

        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = 'join-room-btn';
        btn.disabled = isFull || onlineState.roomCode === room.code;
        btn.textContent = onlineState.roomCode === room.code ? 'In Room' : (isFull ? 'Full (3/3)' : 'Join');
        btn.addEventListener('click', function() {
            joinExistingRoom(room.code);
        });

        row.appendChild(info);
        row.appendChild(btn);
        roomsListEl.appendChild(row);
    });
}

function joinExistingRoom(roomCode) {
    const normalizedCode = String(roomCode || '').trim().toUpperCase();
    const rooms = loadRoomsRegistry();
    const room = rooms.find(function(r) {
        return String(r.code || '').toUpperCase() === normalizedCode;
    });
    if (!room) {
        window.alert('Room with code "' + normalizedCode + '" was not found.');
        renderRoomsList();
        return;
    }

    const enteredPass = joinRoomPassEl ? joinRoomPassEl.value.trim() : '';
    if (room.password && room.password !== enteredPass) {
        window.alert('Incorrect room password.');
        return;
    }

    room.players = room.players || [];
    const existing = room.players.find(function(p) {
        return p.id === localPlayerId;
    });
    if (!existing) {
        if (room.players.length >= MAX_ROOM_PLAYERS) {
            window.alert('Room is full (max 3 players).');
            return;
        }
        room.players.push({
            id: localPlayerId,
            name: 'Player_' + localPlayerId.slice(-4),
            isHost: false,
            hp: 5,
            inDoor: false
        });
    }

    saveRoomsRegistry(rooms);

    onlineState = {
        mode: 'guest',
        roomCode: room.code,
        roomPassword: room.password,
        isHost: false,
        matchStarted: Boolean(room.started),
        players: room.players
    };

    broadcastRoomEvent({ type: 'rooms_updated', roomCode: room.code }, true);

    ensureRemotePlayerMeshes();
    updateOnlineRoomUI();
    renderRoomsList();

    if (room.started) {
        startOnlineMatchSession();
    }
}

function leaveCurrentOnlineRoom() {
    if (onlineState.roomCode) {
        const code = onlineState.roomCode;
        const rooms = loadRoomsRegistry();
        const room = rooms.find(function(r) {
            return r.code === code;
        });
        let closedRoom = false;
        if (room && Array.isArray(room.players)) {
            room.players = room.players.filter(function(p) {
                return p.id !== localPlayerId;
            });
            if (room.players.length === 0) {
                const idx = rooms.indexOf(room);
                if (idx >= 0) {
                    rooms.splice(idx, 1);
                }
                closedRoom = true;
            }
            saveRoomsRegistry(rooms);
            if (closedRoom) {
                broadcastRoomEvent({ type: 'room_closed', roomCode: code }, false);
            } else {
                broadcastRoomEvent({ type: 'rooms_updated', roomCode: code }, true);
            }
        }
    }

    remotePlayers.forEach(function(rp) {
        if (rp.mesh && scene) scene.remove(rp.mesh);
    });
    remotePlayers.clear();

    onlineState = {
        mode: 'solo',
        roomCode: '',
        roomPassword: '',
        isHost: false,
        matchStarted: true,
        players: []
    };

    updateOnlineRoomUI();
    renderRoomsList();
}

function updateOnlineRoomUI() {
    const inRoom = Boolean(onlineState.roomCode);
    if (activeRoomPanelEl) {
        activeRoomPanelEl.classList.toggle('hidden', !inRoom);
    }
    if (activeRoomTitleEl && inRoom) {
        activeRoomTitleEl.textContent =
            'CODE: ' + onlineState.roomCode + ' (' + onlineState.players.length + '/' + MAX_ROOM_PLAYERS + ')';
    }
    if (roomPlayersListEl && inRoom) {
        roomPlayersListEl.innerHTML = onlineState.players
            .map(function(p) {
                const hostTag = p.isHost ? '(Host)' : '';
                return '<li>' + p.name + ' ' + hostTag + ' — HP: ' + getHpValue(p.hp) + '/5</li>';
            })
            .join('');
    }
    if (startRoomMatchBtn) {
        startRoomMatchBtn.classList.toggle('hidden', !onlineState.isHost);
    }
    if (onlineStatusBadgeEl) {
        onlineStatusBadgeEl.textContent = inRoom ?
            onlineState.roomCode + ' (' + onlineState.players.length + '/3)' :
            'SOLO';
    }
}

function ensureRemotePlayerMeshes() {
    if (!scene) return;
    const colors = [0x2f80ed, 0x27ae60, 0x9b51e0];
    let colorIdx = 0;

    onlineState.players.forEach(function(p) {
        if (p.id === localPlayerId) return;
        if (!remotePlayers.has(p.id)) {
            const mesh = createPlayerCharacterMesh(colors[colorIdx % colors.length]);
            mesh.position.set(1.5 * (colorIdx + 1), 0, 12);
            scene.add(mesh);
            remotePlayers.set(p.id, {
                id: p.id,
                name: p.name,
                position: mesh.position.clone(),
                prevPosition: mesh.position.clone(),
                yaw: 0,
                hp: getHpValue(p.hp),
                inDoor: false,
                mesh: mesh,
                isBot: false
            });
            colorIdx++;
        }
    });
}

function startOnlineMatchSession() {
    initAudio();
    resetGameState();
    ensureRemotePlayerMeshes();
    isInMenu = false;
    if (mainMenuEl) mainMenuEl.classList.add('hidden');
    if (uiEl) uiEl.classList.remove('hidden');
    if (controls) controls.lock();
}

function syncRemotePlayerState(msg) {
    if (!scene) return;
    let rp = remotePlayers.get(msg.playerId);
    const safeY = typeof msg.y === 'number' ? msg.y : EYE_HEIGHT;
    if (!rp) {
        rp = {
            id: msg.playerId,
            name: msg.name || 'Teammate',
            position: new THREE.Vector3(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z),
            prevPosition: new THREE.Vector3(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z),
            yaw: msg.yaw || 0,
            hp: getHpValue(msg.hp),
            inDoor: Boolean(msg.inDoor),
            mesh: createPlayerCharacterMesh(0x27ae60),
            isBot: false
        };
        scene.add(rp.mesh);
        remotePlayers.set(msg.playerId, rp);
    }
    rp.prevPosition.copy(rp.position);
    rp.position.set(msg.x, Math.max(0, safeY - EYE_HEIGHT), msg.z);
    rp.yaw = msg.yaw || 0;
    rp.hp = getHpValue(msg.hp);
    rp.inDoor = Boolean(msg.inDoor);
}

function updateRemotePlayers(delta) {
    if (!controls) return;
    const playerPos = controls.getObject().position;
    const distDoorLocal = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);
    const localInDoor = doorOpened && distDoorLocal < 2.8;

    if (onlineState.roomCode && controls.isLocked && !isGameOver && !victoryTriggered) {
        broadcastRoomEvent({
            type: 'player_sync',
            roomCode: onlineState.roomCode,
            playerId: localPlayerId,
            name: 'Player_' + localPlayerId.slice(-4),
            x: playerPos.x,
            y: playerPos.y,
            z: playerPos.z,
            yaw: controls.getObject().rotation.y,
            hp: playerHealth,
            inDoor: localInDoor
        });
    }

    remotePlayers.forEach(function(rp) {
        if (!rp.mesh) return;
        const movedDist = rp.mesh.position.distanceTo(rp.position);
        rp.mesh.position.lerp(rp.position, Math.min(1, delta * 12));
        rp.mesh.rotation.y = rp.yaw;

        const speedFactor = movedDist / Math.max(delta, 0.016);
        animateCharacterLimbs(rp.mesh, speedFactor, delta);

        const distDoorRemote = Math.hypot(rp.mesh.position.x - exitDoorPos.x, rp.mesh.position.z - exitDoorPos.z);
        rp.inDoor = doorOpened && distDoorRemote < 2.8;
    });
}

function getAllAlivePlayerTargets() {
    const targets = [];
    if (!controls) return targets;
    const localPos = controls.getObject().position;
    if (playerHealth > 0 && !isGameOver) {
        targets.push({
            id: localPlayerId,
            pos: localPos,
            inShed: isPlayerInShedZone(),
            isLocal: true
        });
    }

    remotePlayers.forEach(function(rp) {
        if (getHpValue(rp.hp) > 0 && rp.mesh) {
            targets.push({
                id: rp.id,
                pos: rp.mesh.position,
                inShed: isInsideShedArea(rp.mesh.position.x, rp.mesh.position.z, -0.2),
                isLocal: false
            });
        }
    });

    return targets;
}

function findNearestTargetForPoint(fromX, fromZ, allowShedFallback) {
    const targets = getAllAlivePlayerTargets();
    const activeTargets = targets.filter(function(t) {
        return !t.inShed;
    });
    let pool = activeTargets;
    if (pool.length === 0 && allowShedFallback) {
        pool = targets;
    }

    if (pool.length === 0) return null;

    let best = pool[0];
    let bestDist = Math.hypot(best.pos.x - fromX, best.pos.z - fromZ);

    for (let i = 1; i < pool.length; i++) {
        const d = Math.hypot(pool[i].pos.x - fromX, pool[i].pos.z - fromZ);
        if (d < bestDist) {
            bestDist = d;
            best = pool[i];
        }
    }
    return { target: best, distance: bestDist };
}

// --- BANDAGE & TOSS ITEM ON G ---
function createBandageMesh() {
    const group = new THREE.Group();
    const gauzeMat = new THREE.MeshStandardMaterial({
        color: 0xf4f1ea,
        roughness: 0.75
    });
    const redCrossMat = new THREE.MeshStandardMaterial({
        color: 0xd92638,
        roughness: 0.4
    });

    const roll = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.11, 0.18, 14), gauzeMat);
    roll.rotation.z = Math.PI / 2;
    group.add(roll);

    const stripe = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.23, 0.23), redCrossMat);
    group.add(stripe);

    return group;
}

function spawnInitialBandages() {
    if (!scene) return;
    const spots = [
        { x: CABIN_POS.x + 1.5, z: CABIN_POS.z + 1.4 },
        { x: SHED_POS.x, z: SHED_POS.z - 0.8 }
    ];
    spots.forEach(function(s) {
        spawnDroppedWorldItem('bandage', new THREE.Vector3(s.x, 0.35, s.z), new THREE.Vector3(0, 0, 0));
    });
}

function spawnDroppedWorldItem(itemType, startPos, vel, customId) {
    if (!scene) return;
    const id = customId || 'item_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6);
    const mesh = itemType === 'grenade' ? createGrenadeMesh() : createBandageMesh();
    mesh.scale.setScalar(1.35);
    mesh.position.copy(startPos);
    scene.add(mesh);

    bandagePickups.push({
        id: id,
        type: itemType,
        mesh: mesh,
        velocity: vel.clone(),
        grounded: false,
        pickupCooldown: 0.35
    });
}

function removeDroppedWorldItemById(itemId) {
    if (!scene) return;
    for (let i = bandagePickups.length - 1; i >= 0; i--) {
        if (bandagePickups[i].id === itemId) {
            scene.remove(bandagePickups[i].mesh);
            bandagePickups.splice(i, 1);
        }
    }
}

function tossCurrentItemToPartner() {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered || !camera) return;

    let itemToThrow = null;
    if (currentWeapon === 'bandage' && bandageCount > 0) {
        bandageCount--;
        itemToThrow = 'bandage';
        if (bandageCountEl) bandageCountEl.textContent = bandageCount;
        if (bandageCount === 0) equipWeapon('blaster');
        else equipWeapon('bandage');
    } else if (currentWeapon === 'grenade' && grenadeCount > 0) {
        grenadeCount--;
        itemToThrow = 'grenade';
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
        if (grenadeCount === 0) equipWeapon('blaster');
        else equipWeapon('grenade');
    } else if (bandageCount > 0) {
        bandageCount--;
        itemToThrow = 'bandage';
        if (bandageCountEl) bandageCountEl.textContent = bandageCount;
    } else if (grenadeCount > 0) {
        grenadeCount--;
        itemToThrow = 'grenade';
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
    }

    if (!itemToThrow) return;

    const playerPos = controls.getObject().position;
    const forward = new THREE.Vector3();
    camera.getWorldDirection(forward);
    forward.y = 0;
    if (forward.lengthSq() < 0.0001) forward.set(0, 0, -1);
    forward.normalize();

    const spawnPos = new THREE.Vector3(
        playerPos.x + forward.x * 1.1,
        playerPos.y - 0.35,
        playerPos.z + forward.z * 1.1
    );
    const tossVel = new THREE.Vector3(forward.x * 6.5, 4.2, forward.z * 6.5);

    const id = 'item_' + Date.now() + '_' + Math.random().toString(36).slice(2, 6);
    spawnDroppedWorldItem(itemToThrow, spawnPos, tossVel, id);
    playSound('pickup');

    if (onlineState.roomCode) {
        broadcastRoomEvent({
            type: 'item_drop',
            roomCode: onlineState.roomCode,
            senderId: localPlayerId,
            itemId: id,
            itemType: itemToThrow,
            x: spawnPos.x,
            y: spawnPos.y,
            z: spawnPos.z,
            vx: tossVel.x,
            vy: tossVel.y,
            vz: tossVel.z
        });
    }
}

function useBandageHeal() {
    if (bandageCount <= 0) return;
    if (playerHealth >= 5) {
        showBannerAlert('FULL HEALTH', '5 / 5 HP', 'Bandage kept in pack');
        return;
    }

    bandageCount--;
    playerHealth = Math.min(5, playerHealth + 2);
    if (bandageCountEl) bandageCountEl.textContent = bandageCount;
    if (healthEl) healthEl.textContent = playerHealth + '/5';
    playSound('pickup');

    if (bandageCount === 0) {
        equipWeapon('blaster');
    } else {
        equipWeapon('bandage');
    }
}

function updateWorldPickups(delta) {
    if (!controls || !scene) return;
    bandageSpawnTimer += delta;
    if (bandageSpawnTimer >= 22 && bandagePickups.length < 4) {
        bandageSpawnTimer = 0;
        const angle = Math.random() * Math.PI * 2;
        const bx = Math.max(-MAP_LIMIT + 5, Math.min(MAP_LIMIT - 5, Math.cos(angle) * 24));
        const bz = Math.max(-MAP_LIMIT + 5, Math.min(MAP_LIMIT - 5, Math.sin(angle) * 24));
        if (!isInsideCabinArea(bx, bz, 2) && !isInsideShedArea(bx, bz, 2)) {
            spawnDroppedWorldItem('bandage', new THREE.Vector3(bx, 0.35, bz), new THREE.Vector3(0, 0, 0));
        }
    }

    const playerPos = controls.getObject().position;

    for (let i = bandagePickups.length - 1; i >= 0; i--) {
        const item = bandagePickups[i];
        if (item.pickupCooldown > 0) {
            item.pickupCooldown -= delta;
        }

        if (!item.grounded) {
            item.velocity.y -= 18.0 * delta;
            item.mesh.position.addScaledVector(item.velocity, delta);
            item.mesh.rotation.x += 5 * delta;
            item.mesh.rotation.z += 4 * delta;

            if (item.mesh.position.y <= 0.25) {
                item.mesh.position.y = 0.25;
                item.velocity.y = 0;
                item.velocity.x *= 0.2;
                item.velocity.z *= 0.2;
                item.grounded = true;
            }
        } else {
            item.mesh.rotation.y += delta * 1.8;
            item.mesh.position.y = 0.25 + Math.sin(gameTime * 3.5 + i) * 0.05;
        }

        const distPlayer = Math.hypot(playerPos.x - item.mesh.position.x, playerPos.z - item.mesh.position.z);
        if (item.pickupCooldown <= 0 && distPlayer < 1.65 && !isGameOver && playerHealth > 0) {
            if (item.type === 'bandage') {
                bandageCount++;
                if (bandageCountEl) bandageCountEl.textContent = bandageCount;
                equipWeapon('bandage');
            } else {
                grenadeCount++;
                if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
                equipWeapon('grenade');
            }
            playSound('pickup');

            if (onlineState.roomCode) {
                broadcastRoomEvent({
                    type: 'item_pickup',
                    roomCode: onlineState.roomCode,
                    itemId: item.id
                });
            }

            scene.remove(item.mesh);
            bandagePickups.splice(i, 1);
        }
    }
}

// --- SHED SAFE ZONE ---
function isInsideShedArea(x, z, padding) {
    const pad = typeof padding === 'number' ? padding : 1.6;
    return (
        Math.abs(x - SHED_POS.x) < SHED_SIZE.halfW + pad &&
        Math.abs(z - SHED_POS.z) < SHED_SIZE.halfD + pad
    );
}

function isPlayerInShedZone() {
    if (!controls) return false;
    const p = controls.getObject().position;
    return (
        Math.abs(p.x - SHED_POS.x) < SHED_SIZE.halfW - 0.35 &&
        Math.abs(p.z - SHED_POS.z) < SHED_SIZE.halfD - 0.35
    );
}

function createShedSafeZone() {
    if (!scene) return;
    const sx = SHED_POS.x;
    const sz = SHED_POS.z;
    const hw = SHED_SIZE.halfW;
    const hd = SHED_SIZE.halfD;
    const wallH = 3.1;
    const wallT = 0.38;
    const doorW = 1.9;

    const shedWallMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x8a6443,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.05,
        roughness: 0.85
    });
    const shedTrimMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x4b321e,
        roughness: 0.9
    });
    const shedRoofMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        color: 0x3b3532,
        roughness: 0.9
    });
    const warmGlassMat = new THREE.MeshStandardMaterial({
        color: 0xffcf7d,
        emissive: 0x995212,
        emissiveIntensity: 0.75,
        roughness: 0.2
    });

    const floor = new THREE.Mesh(new THREE.BoxGeometry(hw * 2, 0.14, hd * 2), shedTrimMat);
    floor.position.set(sx, 0.07, sz);
    scene.add(floor);

    addWallWithCollider(sx, wallH / 2 + 0.1, sz - hd, hw * 2 + wallT, wallH, wallT, shedWallMat);
    addWallWithCollider(sx - hw, wallH / 2 + 0.1, sz, wallT, wallH, hd * 2, shedWallMat);
    addWallWithCollider(sx + hw, wallH / 2 + 0.1, sz, wallT, wallH, hd * 2, shedWallMat);

    const sideW = (hw * 2 - doorW) / 2;
    addWallWithCollider(sx - hw + sideW / 2, wallH / 2 + 0.1, sz + hd, sideW, wallH, wallT, shedWallMat);
    addWallWithCollider(sx + hw - sideW / 2, wallH / 2 + 0.1, sz + hd, sideW, wallH, wallT, shedWallMat);

    const lintel = new THREE.Mesh(new THREE.BoxGeometry(doorW, 0.75, wallT), shedTrimMat);
    lintel.position.set(sx, wallH + 0.1 - 0.375, sz + hd);
    scene.add(lintel);

    const roof = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.1, 0.22, hd * 2 + 1.1), shedRoofMat);
    roof.position.set(sx, wallH + 0.55, sz);
    roof.rotation.x = -0.14;
    scene.add(roof);

    for (const side of[-1, 1]) {
        const win = new THREE.Mesh(new THREE.BoxGeometry(0.95, 0.75, 0.1), warmGlassMat);
        win.position.set(sx + side * (hw + 0.14), 1.75, sz);
        win.rotation.y = side * (Math.PI / 2);
        scene.add(win);
    }

    const lampPostMat = new THREE.MeshStandardMaterial({ color: 0x262b28, metalness: 0.7, roughness: 0.35 });
    const bulbMat = new THREE.MeshBasicMaterial({ color: 0xffc670 });

    const lampConfigs = [
        { x: sx - hw - 1.2, z: sz + hd + 1.1, lightY: 3.1, intensity: 1.55, dist: 15 },
        { x: sx + hw + 1.2, z: sz + hd + 1.1, lightY: 3.1, intensity: 1.55, dist: 15 }
    ];

    for (const cfg of lampConfigs) {
        const lampGroup = new THREE.Group();
        const pole = new THREE.Mesh(new THREE.CylinderGeometry(0.06, 0.09, 3.2, 8), lampPostMat);
        pole.position.y = 1.6;
        const lantern = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.15, 0.36, 6), bulbMat);
        lantern.position.y = 3.3;
        lampGroup.add(pole, lantern);
        lampGroup.position.set(cfg.x, 0, cfg.z);
        scene.add(lampGroup);

        const pLight = new THREE.PointLight(0xffad42, cfg.intensity, cfg.dist);
        pLight.position.set(cfg.x, cfg.lightY, cfg.z);
        scene.add(pLight);
    }

    const insideLight = new THREE.PointLight(0xffb85c, 1.35, 11);
    insideLight.position.set(sx, 2.45, sz);
    scene.add(insideLight);

    if (shedDoorPos) {
        // Shed entrance coordinate locked
    }
}

function updateShedSafeZone(delta) {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered) return;

    const inShed = isPlayerInShedZone();

    if (inShed && !wasPlayerInShed) {
        showBannerAlert(
            'SAFE ZONE',
            'SHED SANCTUARY',
            'HP regenerates slowly and zombies lose lock on you.',
            'safe'
        );
        playSound('pickup');
    } else if (!inShed && wasPlayerInShed) {
        showBannerAlert(
            'EXPOSED',
            'LEFT THE SHED',
            'Zombies can track you again!'
        );
    }
    wasPlayerInShed = inShed;

    if (inShed && playerHealth < 5) {
        shedHealAccumulator += delta;
        if (shedHealAccumulator >= 1.5) {
            shedHealAccumulator = 0;
            playerHealth = Math.min(5, playerHealth + 1);
            if (healthEl) healthEl.textContent = playerHealth + '/5';
            playSound('pickup');
        }
    } else {
        shedHealAccumulator = 0;
    }
}

// --- EXIT GATE AT NORTH BORDER ---
function createExitFrameAndDoor() {
    if (!scene) return;
    const dx = exitDoorPos.x;
    const dz = exitDoorPos.z;

    exitDoorGroup = new THREE.Group();
    exitDoorGroup.position.set(dx, 0, dz);

    const darkFrameMat = new THREE.MeshStandardMaterial({
        color: 0x09080a,
        roughness: 0.7,
        metalness: 0.4
    });

    const leftPillar = new THREE.Mesh(new THREE.BoxGeometry(0.55, 4.4, 0.65), darkFrameMat);
    leftPillar.position.set(-1.55, 2.2, 0);

    const rightPillar = new THREE.Mesh(new THREE.BoxGeometry(0.55, 4.4, 0.65), darkFrameMat);
    rightPillar.position.set(1.55, 2.2, 0);

    const topArch = new THREE.Mesh(new THREE.BoxGeometry(3.65, 0.6, 0.72), darkFrameMat);
    topArch.position.set(0, 4.2, 0);

    const lockGlow = new THREE.Mesh(
        new THREE.SphereGeometry(0.14, 10, 10),
        new THREE.MeshBasicMaterial({ color: 0xff1e42 })
    );
    lockGlow.position.set(1.05, 1.65, 0.36);

    const doorLeafMat = new THREE.MeshStandardMaterial({
        color: 0x161215,
        roughness: 0.65,
        metalness: 0.35
    });
    exitDoorLeaf = new THREE.Group();
    exitDoorLeaf.position.set(-1.25, 0, 0);

    const doorSlab = new THREE.Mesh(new THREE.BoxGeometry(2.5, 3.85, 0.22), doorLeafMat);
    doorSlab.position.set(1.25, 1.925, 0);
    exitDoorLeaf.add(doorSlab);

    exitDoorGroup.add(leftPillar, rightPillar, topArch, lockGlow, exitDoorLeaf);
    exitDoorGroup.userData = { lockGlow: lockGlow };
    scene.add(exitDoorGroup);
}

// --- COMPACT SIDE NOTIFICATION (NEVER BLOCKS CENTER SCREEN) ---
function showBannerAlert(warningText, titleText, subtitleText, variant) {
    if (!sideToastStackEl) return;

    const toast = document.createElement('div');
    toast.className = 'side-toast' + (variant === 'safe' ? ' safe' : '');

    const tagEl = document.createElement('div');
    tagEl.className = 'side-toast-tag';
    tagEl.textContent = warningText || 'ALERT';

    const titleEl = document.createElement('div');
    titleEl.className = 'side-toast-title';
    titleEl.textContent = titleText || '';

    const subEl = document.createElement('div');
    subEl.className = 'side-toast-sub';
    subEl.textContent = subtitleText || '';

    toast.appendChild(tagEl);
    toast.appendChild(titleEl);
    if (subtitleText) toast.appendChild(subEl);

    sideToastStackEl.appendChild(toast);

    while (sideToastStackEl.children.length > 3) {
        sideToastStackEl.removeChild(sideToastStackEl.firstChild);
    }

    setTimeout(function() {
        toast.classList.add('fade-out');
        setTimeout(function() {
            if (toast.parentNode) toast.parentNode.removeChild(toast);
        }, 360);
    }, 2600);
}

// --- SKELETON CHARACTER & GIANT BOSS BUILDERS ---
function buildZombieCharacterGroup(scaleFactor) {
    const sc = typeof scaleFactor === 'number' ? scaleFactor : 1.0;
    const group = new THREE.Group();

    const boneMat = new THREE.MeshStandardMaterial({ color: 0xd9d2c3, roughness: 0.78 });
    const darkRibMat = new THREE.MeshStandardMaterial({ color: 0x595246, roughness: 0.88 });
    const eyeMat = new THREE.MeshBasicMaterial({ color: 0xff1e42 });

    const spine = new THREE.Mesh(new THREE.CylinderGeometry(0.11 * sc, 0.13 * sc, 0.82 * sc, 8), boneMat);
    spine.position.y = 0.92 * sc;
    group.add(spine);

    for (let r = 0; r < 3; r++) {
        const rib = new THREE.Mesh(new THREE.TorusGeometry(0.18 * sc, 0.025 * sc, 6, 12), darkRibMat);
        rib.rotation.x = Math.PI / 2;
        rib.position.y = (1.16 - r * 0.11) * sc;
        group.add(rib);
    }

    const head = new THREE.Mesh(new THREE.SphereGeometry(0.19 * sc, 16, 16), boneMat);
    head.position.y = 1.5 * sc;
    group.add(head);

    const eyeL = new THREE.Mesh(new THREE.SphereGeometry(0.032 * sc, 6, 6), eyeMat);
    eyeL.position.set(-0.065 * sc, 1.52 * sc, 0.17 * sc);
    const eyeR = new THREE.Mesh(new THREE.SphereGeometry(0.032 * sc, 6, 6), eyeMat);
    eyeR.position.set(0.065 * sc, 1.52 * sc, 0.17 * sc);
    group.add(eyeL, eyeR);

    const armL = new THREE.Mesh(new THREE.CylinderGeometry(0.045 * sc, 0.038 * sc, 0.62 * sc, 8), boneMat);
    armL.rotation.x = Math.PI / 2.3;
    armL.position.set(-0.28 * sc, 1.15 * sc, 0.24 * sc);

    const armR = new THREE.Mesh(new THREE.CylinderGeometry(0.045 * sc, 0.038 * sc, 0.62 * sc, 8), boneMat);
    armR.rotation.x = Math.PI / 2.3;
    armR.position.set(0.28 * sc, 1.15 * sc, 0.24 * sc);

    const legL = new THREE.Mesh(new THREE.CylinderGeometry(0.055 * sc, 0.045 * sc, 0.54 * sc, 8), boneMat);
    legL.position.set(-0.11 * sc, 0.27 * sc, 0);

    const legR = new THREE.Mesh(new THREE.CylinderGeometry(0.055 * sc, 0.045 * sc, 0.54 * sc, 8), boneMat);
    legR.position.set(0.11 * sc, 0.27 * sc, 0);

    group.add(armL, armR, legL, legR);
    group.userData = {
        armL: armL,
        armR: armR,
        legL: legL,
        legR: legR,
        head: head,
        baseHeadY: 1.5 * sc,
        walkPhase: Math.random() * Math.PI * 2
    };

    return group;
}

function spawnGiantBoss() {
    if (bossSpawned || bossDefeated || isGameOver || !controls || !scene) return;
    bossSpawned = true;
    spawnTimer = 0;

    const nearest = findNearestTargetForPoint(0, 0, true);
    const refPos = nearest ? nearest.target.pos : controls.getObject().position;
    const angle = Math.random() * Math.PI * 2;
    let bx = refPos.x + Math.sin(angle) * 20;
    let bz = refPos.z + Math.cos(angle) * 20;
    bx = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, bx));
    bz = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, bz));
    if (!isSpawnSpotClear(bx, bz, 2.2)) {
        bx = 0;
        bz = 0;
    }

    const limbGroup = buildZombieCharacterGroup(BOSS_SCALE);

    bossState = {
        hp: BOSS_MAX_HP,
        hitsTaken: 0,
        enraged: false,
        attackTimer: 5.0,
        nextAttackIndex: 0,
        summonTimer: 7.0,
        dying: false,
        deathTimer: 0,
        jumping: false,
        jumpTimer: 0,
        crouching: false,
        crouchTimer: 0,
        jumpStart: new THREE.Vector3(),
        jumpTarget: new THREE.Vector3(),
        jumpHeight: 6.5,
        lastTouchTime: 0,
        mixer: null,
        walkAction: null,
        attackAction: null,
        limbGroup: limbGroup,
        hitFlash: 0
    };

    const container = new THREE.Group();
    container.position.set(bx, 0, bz);
    container.add(limbGroup);
    scene.add(container);
    bossMesh = container;

    acquireZombieGltf(function(gltf) {
        if (!bossMesh || bossDefeated || isGameOver) return;
        if (gltf && gltf.scene) {
            container.remove(limbGroup);
            bossState.limbGroup = null;
            const giantSkeleton = gltf.scene.clone(true);
            groundModelToFloor(giantSkeleton, 1.85 * BOSS_SCALE);
            container.add(giantSkeleton);
            bindZombieMovementAnimation(giantSkeleton, gltf, bossState);
        }
    });

    if (bossHudEl) {
        bossHudEl.classList.remove('hidden');
        updateBossHud();
    }

    showTopSpawnAlert(bx, bz);
    showBannerAlert(
        'BOSS INCOMING',
        'GIANT SKELETON APPEARED!',
        'Defeat the Giant (50 HP) to claim the Exit Key!'
    );
    playPhaseSound(5);
}

function updateBossHud() {
    if (bossHpTextEl) bossHpTextEl.textContent = Math.max(0, bossState.hp) + ' / ' + BOSS_MAX_HP;
    if (bossHpBarEl) {
        const pct = Math.max(0, (bossState.hp / BOSS_MAX_HP) * 100);
        bossHpBarEl.style.width = pct + '%';
    }
}

function createWarningZone(x, z, radius, duration) {
    if (!scene) return;
    const geo = new THREE.CircleGeometry(radius, 28);
    geo.rotateX(-Math.PI / 2);
    const mat = new THREE.MeshBasicMaterial({
        color: 0xff1436,
        transparent: true,
        opacity: 0.42,
        side: THREE.DoubleSide
    });
    const mesh = new THREE.Mesh(geo, mat);
    mesh.position.set(x, 0.04, z);
    scene.add(mesh);
    warningZones.push({ mesh: mesh, timer: duration, maxDuration: duration, radius: radius });
}

function launchBossBoulder(targetPos) {
    if (!bossMesh || !scene) return;
    const startPos = bossMesh.position.clone().add(new THREE.Vector3(0, 4.2, 0));
    const landingX = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, targetPos.x));
    const landingZ = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, targetPos.z));
    const landingPos = new THREE.Vector3(landingX, 0.55, landingZ);

    createWarningZone(landingX, landingZ, 3.2, 1.35);

    const rockGeo = new THREE.DodecahedronGeometry(0.95, 1);
    const rockMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        color: 0x574c45,
        roughness: 0.9
    });
    const rockMesh = new THREE.Mesh(rockGeo, rockMat);
    rockMesh.position.copy(startPos);
    scene.add(rockMesh);

    thrownRocks.push({
        mesh: rockMesh,
        start: startPos,
        target: landingPos,
        elapsed: 0,
        duration: 1.35
    });
}

function spawnShardBurst(pos) {
    if (!scene) return;
    playSound('explosion');
    const shardGeo = new THREE.TetrahedronGeometry(0.26, 0);
    const shardMat = new THREE.MeshStandardMaterial({
        color: 0x6b5b53,
        roughness: 0.7,
        metalness: 0.2
    });

    for (let i = 0; i < 24; i++) {
        const shard = new THREE.Mesh(shardGeo, shardMat);
        shard.position.set(pos.x, 0.35, pos.z);
        scene.add(shard);

        const ang = (i / 24) * Math.PI * 2 + Math.random() * 0.2;
        const speed = 0.16 + Math.random() * 0.26;
        const vel = new THREE.Vector3(
            Math.cos(ang) * speed,
            0.18 + Math.random() * 0.28,
            Math.sin(ang) * speed
        );
        shardParticles.push({ mesh: shard, velocity: vel, life: 36 });
    }
}

function summonMinionsAroundBoss() {
    if (!bossMesh || bossState.dying || !bossState.enraged || isGameOver || victoryTriggered) return;
    for (let i = 0; i < 3; i++) {
        const ang = (i / 3) * Math.PI * 2 + Math.random() * 0.5;
        const sx = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, bossMesh.position.x + Math.cos(ang) * 4.5));
        const sz = Math.max(-MAP_LIMIT + 2, Math.min(MAP_LIMIT - 2, bossMesh.position.z + Math.sin(ang) * 4.5));
        createDiggingEffect(sx, sz);

        const limbGroup = buildZombieCharacterGroup(1.0);
        const behaviorData = {
            hp: 3,
            lastAttackTime: 0,
            mixer: null,
            walkAction: null,
            limbGroup: limbGroup,
            zigzagPhase: Math.random() * Math.PI * 2,
            zigzagFreq: 2.6 + Math.random() * 2.0,
            zigzagAmp: 0.45,
            dodgeTimer: 1.0,
            dodgeDir: Math.random() > 0.5 ? 1 : -1,
            wanderAngle: Math.random() * Math.PI * 2,
            wanderTimer: 0.8
        };
        createFallbackZombie(sx, sz, behaviorData, limbGroup);
    }
}

function damageBoss(amount) {
    const dmg = typeof amount === 'number' ? amount : 1;
    if (!bossMesh || bossState.dying || bossDefeated) return;
    bossState.hp -= dmg;
    bossState.hitsTaken += dmg;
    bossState.hitFlash = 0.14;
    updateBossHud();
    createBloodSplatter(bossMesh.position.clone().add(new THREE.Vector3(0, 1.5, 0)));

    if (!bossState.enraged && bossState.hitsTaken >= BOSS_RAGE_HITS) {
        bossState.enraged = true;
        bossState.summonTimer = 2.0;
        showBannerAlert(
            'GIANT ENRAGED',
            'RAGE MODE ACTIVATED!',
            'Summons 3 skeleton zombies every 7 seconds!'
        );
        playPhaseSound(5);
    }

    if (bossState.hp <= 0) {
        bossState.hp = 0;
        bossState.dying = true;
        bossState.deathTimer = 1.6;
        setBossWalkAnimationPaused(false);
        if (bossHudEl) bossHudEl.classList.add('hidden');
        playSound('explosion');
    }
}

function spawnExitKeyAt(pos) {
    if (!scene) return;
    if (keyPickupMesh) scene.remove(keyPickupMesh);

    const keyGroup = new THREE.Group();
    const goldMat = new THREE.MeshStandardMaterial({
        color: 0xffd13b,
        emissive: 0x7a5200,
        emissiveIntensity: 0.6,
        metalness: 0.85,
        roughness: 0.2
    });

    const ring = new THREE.Mesh(new THREE.TorusGeometry(0.24, 0.06, 10, 20), goldMat);
    ring.position.set(0, 0.22, 0);

    const shaft = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.05, 0.55, 8), goldMat);
    shaft.position.set(0, -0.18, 0);

    const tooth1 = new THREE.Mesh(new THREE.BoxGeometry(0.16, 0.07, 0.06), goldMat);
    tooth1.position.set(0.08, -0.36, 0);

    const tooth2 = new THREE.Mesh(new THREE.BoxGeometry(0.12, 0.07, 0.06), goldMat);
    tooth2.position.set(0.06, -0.24, 0);

    keyGroup.add(ring, shaft, tooth1, tooth2);
    keyGroup.position.set(pos.x, 0.9, pos.z);
    scene.add(keyGroup);
    keyPickupMesh = keyGroup;
}

function areAllPlayersInExitDoor() {
    if (!controls) return false;
    const playerPos = controls.getObject().position;
    const distLocal = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);
    const localOk = playerHealth <= 0 || distLocal < 3.0;

    if (!localOk) return false;

    for (const rp of remotePlayers.values()) {
        if (getHpValue(rp.hp) > 0 && rp.mesh) {
            const distRemote = Math.hypot(rp.mesh.position.x - exitDoorPos.x, rp.mesh.position.z - exitDoorPos.z);
            if (distRemote >= 3.0) {
                return false;
            }
        }
    }
    return true;
}

function updateBossAndEscape(delta) {
    if (!controls || !scene) return;
    const playerPos = controls.getObject().position;
    const playerInShed = isPlayerInShedZone();

    for (let i = warningZones.length - 1; i >= 0; i--) {
        const wz = warningZones[i];
        wz.timer -= delta;
        const pulse = 0.35 + 0.25 * Math.sin(gameTime * 18);
        wz.mesh.material.opacity = Math.max(0.05, pulse);
        if (wz.timer <= 0) {
            scene.remove(wz.mesh);
            warningZones.splice(i, 1);
        }
    }

    for (let i = thrownRocks.length - 1; i >= 0; i--) {
        const r = thrownRocks[i];
        r.elapsed += delta;
        const t = Math.min(r.elapsed / r.duration, 1);

        r.mesh.position.lerpVectors(r.start, r.target, t);
        r.mesh.position.y += Math.sin(t * Math.PI) * 3.8;
        r.mesh.rotation.x += 6 * delta;
        r.mesh.rotation.z += 5 * delta;

        if (t >= 1) {
            spawnShardBurst(r.target);
            const distPlayer = Math.hypot(playerPos.x - r.target.x, playerPos.z - r.target.z);
            if (!playerInShed && distPlayer <= 3.3 && !isGameOver && playerHealth > 0) {
                playerHealth = Math.max(0, playerHealth - 2);
                if (healthEl) healthEl.textContent = playerHealth + '/5';
                document.body.style.backgroundColor = '#880000';
                setTimeout(function() {
                    document.body.style.backgroundColor = '#010302';
                }, 180);
                if (playerHealth <= 0) gameOver();
            }
            scene.remove(r.mesh);
            thrownRocks.splice(i, 1);
        }
    }

    for (let i = shardParticles.length - 1; i >= 0; i--) {
        const sp = shardParticles[i];
        sp.mesh.position.add(sp.velocity);
        sp.velocity.y -= 0.015;
        sp.life--;
        if (sp.life <= 0) {
            scene.remove(sp.mesh);
            shardParticles.splice(i, 1);
        }
    }

    if (bossMesh && !bossDefeated) {
        bossMesh.position.y = 0;

        if (bossState.hitFlash > 0) {
            bossState.hitFlash = Math.max(0, bossState.hitFlash - delta);
            const flashScale = 1 + Math.sin((bossState.hitFlash / 0.14) * Math.PI) * 0.06;
            bossMesh.scale.x = flashScale;
            bossMesh.scale.z = flashScale;
        } else if (!bossState.crouching && !bossState.dying) {
            bossMesh.scale.x = THREE.MathUtils.lerp(bossMesh.scale.x, 1.0, delta * 10);
            bossMesh.scale.z = THREE.MathUtils.lerp(bossMesh.scale.z, 1.0, delta * 10);
        }

        if (bossState.dying) {
            setBossWalkAnimationPaused(false);
            updateZombieMoveAnim(bossState, false, delta);
            bossState.deathTimer -= delta;
            const p = Math.max(0, bossState.deathTimer / 1.6);
            bossMesh.rotation.x = THREE.MathUtils.lerp(Math.PI / 2.2, 0, p);
            bossMesh.position.y = THREE.MathUtils.lerp(-1.4, 0, p);
            bossMesh.scale.setScalar(0.5 + 0.5 * p);

            if (bossState.deathTimer <= 0) {
                const dropPos = bossMesh.position.clone();
                dropPos.y = 0;
                scene.remove(bossMesh);
                bossMesh = null;
                bossDefeated = true;
                spawnExitKeyAt(dropPos);
                showBannerAlert(
                    'KEY DROPPED',
                    'GIANT DEFEATED!',
                    'Grab the key and reach the North Exit Gate!'
                );
            }
            return;
        }

        if (bossState.enraged) {
            bossState.summonTimer -= delta;
            if (bossState.summonTimer <= 0) {
                bossState.summonTimer = 7.0;
                summonMinionsAroundBoss();
            }
        }

        const bossTargetInfo = findNearestTargetForPoint(bossMesh.position.x, bossMesh.position.z, true);
        const bossTargetPos = bossTargetInfo ? bossTargetInfo.target.pos : playerPos;

        if (bossState.crouching) {
            setBossWalkAnimationPaused(true);
            bossState.crouchTimer -= delta;
            bossMesh.scale.y = THREE.MathUtils.lerp(bossMesh.scale.y, 0.58, delta * 12);
            if (bossState.crouchTimer <= 0) {
                bossState.crouching = false;
                bossState.jumping = true;
                bossState.jumpTimer = 0;
                bossMesh.scale.y = 1.0;
                setBossWalkAnimationPaused(true);
                bossState.jumpStart.copy(bossMesh.position);
                const dirToTarget = new THREE.Vector3(
                    bossTargetPos.x - bossMesh.position.x,
                    0,
                    bossTargetPos.z - bossMesh.position.z
                );
                if (dirToTarget.length() < 0.01) dirToTarget.set(0, 0, 1);
                dirToTarget.normalize();
                const jumpDist = Math.min(
                    18,
                    Math.max(9, Math.hypot(bossTargetPos.x - bossMesh.position.x, bossTargetPos.z - bossMesh.position.z))
                );
                bossState.jumpTarget.set(
                    Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, bossMesh.position.x + dirToTarget.x * jumpDist)),
                    0,
                    Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, bossMesh.position.z + dirToTarget.z * jumpDist))
                );
            }
        } else if (bossState.jumping) {
            setBossWalkAnimationPaused(true);
            bossState.jumpTimer += delta;
            const jumpDuration = 1.05;
            const jt = Math.min(bossState.jumpTimer / jumpDuration, 1);
            bossMesh.position.lerpVectors(bossState.jumpStart, bossState.jumpTarget, jt);
            bossMesh.position.y = Math.sin(jt * Math.PI) * bossState.jumpHeight;
            bossMesh.rotation.x = Math.sin(jt * Math.PI * 2) * 0.14;

            if (jt >= 1) {
                bossState.jumping = false;
                bossMesh.position.y = 0;
                bossMesh.rotation.x = 0;
                setBossWalkAnimationPaused(false);
                if (bossState.walkAction) {
                    bossState.walkAction.play();
                }
                spawnShardBurst(bossMesh.position);
                const distPlayer = Math.hypot(playerPos.x - bossMesh.position.x, playerPos.z - bossMesh.position.z);
                if (!playerInShed && distPlayer <= 4.2 && !isGameOver && playerHealth > 0) {
                    playerHealth = Math.max(0, playerHealth - 2);
                    if (healthEl) healthEl.textContent = playerHealth + '/5';
                    document.body.style.backgroundColor = '#880000';
                    setTimeout(function() {
                        document.body.style.backgroundColor = '#010302';
                    }, 180);
                    if (playerHealth <= 0) gameOver();
                }
            }
        } else {
            setBossWalkAnimationPaused(false);
            bossMesh.scale.y = THREE.MathUtils.lerp(bossMesh.scale.y, 1.0, delta * 10);
            bossMesh.rotation.x = THREE.MathUtils.lerp(bossMesh.rotation.x, 0, delta * 10);

            const dx = bossTargetPos.x - bossMesh.position.x;
            const dz = bossTargetPos.z - bossMesh.position.z;
            const dist = Math.hypot(dx, dz);
            const isWalking = dist > 2.3;
            updateZombieMoveAnim(bossState, isWalking, delta);

            if (dist > 0.1) {
                const dir = new THREE.Vector3(dx, 0, dz).normalize();
                const walkSpeed = bossState.enraged ? 2.45 : 1.85;
                bossMesh.position.addScaledVector(dir, walkSpeed * delta);
                resolveWallCollisions(bossMesh.position, 1.1);
                bossMesh.lookAt(bossTargetPos.x, 0, bossTargetPos.z);
            }

            bossState.attackTimer -= delta;
            if (bossState.attackTimer <= 0) {
                bossState.attackTimer = 8.0;
                const attackMode = bossState.nextAttackIndex % 2;
                bossState.nextAttackIndex++;

                if (attackMode === 0) {
                    launchBossBoulder(bossTargetPos);
                } else {
                    bossState.crouching = true;
                    bossState.crouchTimer = 0.65;
                    setBossWalkAnimationPaused(true);
                }
            }

            const distLocal = Math.hypot(playerPos.x - bossMesh.position.x, playerPos.z - bossMesh.position.z);
            if (!playerInShed && distLocal < 2.5 && !isGameOver && playerHealth > 0) {
                if (nowOrElapsed(bossState.lastTouchTime) > 1200) {
                    bossState.lastTouchTime = Date.now();
                    playerHealth = Math.max(0, playerHealth - 1);
                    if (healthEl) healthEl.textContent = playerHealth + '/5';
                    document.body.style.backgroundColor = '#550000';
                    setTimeout(function() {
                        document.body.style.backgroundColor = '#010302';
                    }, 100);
                    if (playerHealth <= 0) gameOver();
                }
            }
        }
    }

    if (keyPickupMesh && !hasExitKey) {
        keyPickupMesh.rotation.y += delta * 2.5;
        keyPickupMesh.position.y = 0.9 + Math.sin(gameTime * 4) * 0.12;

        const dKey = Math.hypot(playerPos.x - keyPickupMesh.position.x, playerPos.z - keyPickupMesh.position.z);
        if (dKey < 2.2) {
            scene.remove(keyPickupMesh);
            keyPickupMesh = null;
            hasExitKey = true;
            if (keyStatusEl) keyStatusEl.textContent = 'YES (EXIT NORTH)';
            playSound('pickup');
        }
    }

    if (exitDoorGroup && !victoryTriggered) {
        const distDoor = Math.hypot(playerPos.x - exitDoorPos.x, playerPos.z - exitDoorPos.z);

        if (escapePromptEl) {
            if (!bossDefeated) {
                escapePromptEl.classList.add('hidden');
            } else if (!hasExitKey) {
                escapePromptEl.textContent = 'FIND THE KEY FROM THE GIANT TO UNLOCK THE GATE!';
                escapePromptEl.classList.remove('hidden');
            } else if (!doorOpened && !doorOpeningStarted) {
                escapePromptEl.textContent =
                    distDoor < 6.0 ?
                    'INSERTING KEY — GATE OPENING IN 2s...' :
                    'RUN TO THE NORTH EXIT GATE WITH THE KEY!';
                escapePromptEl.classList.remove('hidden');
            } else if (doorOpeningStarted && !doorOpened) {
                escapePromptEl.textContent = 'OPENING EXIT GATE...';
                escapePromptEl.classList.remove('hidden');
            } else {
                escapePromptEl.textContent =
                    remotePlayers.size > 0 ?
                    'ALL PLAYERS MUST ENTER THE EXIT GATE!' :
                    'ENTER THE EXIT GATE TO ESCAPE!';
                escapePromptEl.classList.remove('hidden');
            }
        }

        if (hasExitKey && distDoor < 4.5 && !doorOpeningStarted && !doorOpened) {
            doorOpeningStarted = true;
            doorOpenTimer = 2.0;
            playSound('pickup');
            if (exitDoorGroup.userData.lockGlow) {
                exitDoorGroup.userData.lockGlow.material.color.setHex(0x22ff88);
            }
        }

        if (doorOpeningStarted && !doorOpened) {
            doorOpenTimer -= delta;
            const openProgress = 1 - Math.max(0, doorOpenTimer / 2.0);
            if (exitDoorLeaf) {
                exitDoorLeaf.rotation.y = -openProgress * (Math.PI * 0.52);
            }
            if (doorOpenTimer <= 0) {
                doorOpened = true;
            }
        }

        if (doorOpened && areAllPlayersInExitDoor()) {
            triggerHorrorVictory();
        }
    }
}

function nowOrElapsed(lastMs) {
    return Date.now() - (lastMs || 0);
}

function triggerHorrorVictory() {
    if (victoryTriggered) return;
    victoryTriggered = true;
    cancelShotCharge();

    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');

    if (controls) controls.unlock();
    saveScore();
    updateLeaderboards();

    if (winScoreEl) winScoreEl.textContent = kills;
    const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
    const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
    if (winTimeEl) winTimeEl.textContent = mins + ':' + secs;
    if (uiEl) uiEl.classList.add('hidden');
    if (victoryScreenEl) victoryScreenEl.classList.remove('hidden');

    let countdown = 4;
    if (winRedirectTimerEl) winRedirectTimerEl.textContent = countdown;
    if (winRedirectInterval) clearInterval(winRedirectInterval);
    winRedirectInterval = setInterval(function() {
        countdown--;
        if (winRedirectTimerEl) winRedirectTimerEl.textContent = countdown;
        if (countdown <= 0) {
            clearInterval(winRedirectInterval);
            winRedirectInterval = null;
            if (victoryScreenEl) victoryScreenEl.classList.add('hidden');
            resetGameState();
            openMainMenu();
        }
    }, 1000);
}

// --- PROCEDURAL TEXTURES ---
function createProceduralTextures() {
    if (typeof THREE === 'undefined') return;

    const cabinCanvas = document.createElement('canvas');
    cabinCanvas.width = 512;
    cabinCanvas.height = 512;
    const cCtx = cabinCanvas.getContext('2d');
    cCtx.fillStyle = '#4a2c18';
    cCtx.fillRect(0, 0, 512, 512);

    for (let y = 0; y < 512; y += 32) {
        cCtx.fillStyle = y % 64 === 0 ? '#3a2111' : '#58351e';
        cCtx.fillRect(0, y, 512, 30);
        cCtx.fillStyle = '#241309';
        cCtx.fillRect(0, y + 30, 512, 2);

        for (let x = 0; x < 512; x += 6) {
            cCtx.fillStyle = Math.random() > 0.5 ? 'rgba(20,10,4,0.22)' : 'rgba(130,85,48,0.12)';
            cCtx.fillRect(x, y + 2, 3, 26);
        }
    }
    sharedCabinWoodTex = new THREE.CanvasTexture(cabinCanvas);
    sharedCabinWoodTex.wrapS = THREE.RepeatWrapping;
    sharedCabinWoodTex.wrapT = THREE.RepeatWrapping;

    const barkCanvas = document.createElement('canvas');
    barkCanvas.width = 256;
    barkCanvas.height = 256;
    const bCtx = barkCanvas.getContext('2d');
    bCtx.fillStyle = '#26170d';
    bCtx.fillRect(0, 0, 256, 256);
    for (let x = 0; x < 256; x += 5) {
        bCtx.fillStyle = x % 10 === 0 ? '#160d07' : '#362113';
        bCtx.fillRect(x, 0, 3, 256);
    }
    sharedWoodTex = new THREE.CanvasTexture(barkCanvas);
    sharedWoodTex.wrapS = THREE.RepeatWrapping;
    sharedWoodTex.wrapT = THREE.RepeatWrapping;
    sharedWoodTex.repeat.set(2, 3);

    const stoneCanvas = document.createElement('canvas');
    stoneCanvas.width = 256;
    stoneCanvas.height = 256;
    const sCtx = stoneCanvas.getContext('2d');
    sCtx.fillStyle = '#2d312f';
    sCtx.fillRect(0, 0, 256, 256);
    for (let i = 0; i < 600; i++) {
        sCtx.fillStyle = Math.random() > 0.5 ? '#3d423f' : '#1c201e';
        sCtx.fillRect(Math.random() * 256, Math.random() * 256, 6 + Math.random() * 10, 4 + Math.random() * 8);
    }
    sharedStoneTex = new THREE.CanvasTexture(stoneCanvas);
    sharedStoneTex.wrapS = THREE.RepeatWrapping;
    sharedStoneTex.wrapT = THREE.RepeatWrapping;
    sharedStoneTex.repeat.set(2, 2);
}

// --- INTRO CUTSCENE, BLOOD IMPACT & TABBED MENU ---
function setupIntroCutscene() {
    if (!introCutsceneEl) {
        playBloodSplatterIntroEffect(openMainMenu);
        return;
    }

    introCutsceneEl.addEventListener('click', function() {
        initAudio();
        if (introLine1El && !introLine1El.classList.contains('show')) {
            introLine1El.classList.add('show');
        }
    });

    if (skipIntroBtn) {
        skipIntroBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            initAudio();
            finishIntroCutscene();
        });
    }

    introTimers.push(
        setTimeout(function() {
            if (introLine1El) introLine1El.classList.add('show');
        }, 450)
    );

    introTimers.push(
        setTimeout(function() {
            if (introLine2El) introLine2El.classList.add('show');
        }, 1900)
    );

    introTimers.push(
        setTimeout(function() {
            if (introLine3El) introLine3El.classList.add('show');
        }, 3200)
    );

    introTimers.push(
        setTimeout(function() {
            finishIntroCutscene();
        }, 5600)
    );
}

function finishIntroCutscene() {
    if (introFinished) return;
    introFinished = true;
    introTimers.forEach(function(t) {
        clearTimeout(t);
    });
    introTimers = [];

    if (introCutsceneEl) {
        introCutsceneEl.classList.add('fade-out');
        setTimeout(function() {
            introCutsceneEl.classList.add('hidden');
            playBloodSplatterIntroEffect(openMainMenu);
        }, 700);
    } else {
        playBloodSplatterIntroEffect(openMainMenu);
    }
}

function openMainMenu() {
    cancelShotCharge();
    isInMenu = true;
    if (uiEl) uiEl.classList.add('hidden');
    if (mainMenuEl) mainMenuEl.classList.remove('hidden');
    renderRoomsList();
    refreshActiveRoomFromRegistry();
}

function setupMenuAndSettingsUI() {
    const tabButtons = document.querySelectorAll('.tab-btn');
    const menuPages = document.querySelectorAll('.menu-page');

    tabButtons.forEach(function(btn) {
        btn.addEventListener('click', function() {
            const targetId = btn.getAttribute('data-page');
            tabButtons.forEach(function(b) {
                b.classList.remove('active');
            });
            menuPages.forEach(function(p) {
                p.classList.remove('active');
            });

            btn.classList.add('active');
            const targetPage = targetId ? document.getElementById(targetId) : null;
            if (targetPage) targetPage.classList.add('active');

            if (targetId === 'page-online') {
                renderRoomsList();
                refreshActiveRoomFromRegistry();
            }
        });
    });

    if (playGameBtn) {
        playGameBtn.addEventListener('click', function() {
            initAudio();
            if (isGameOver || victoryTriggered) resetGameState();
            isInMenu = false;
            if (mainMenuEl) mainMenuEl.classList.add('hidden');
            if (uiEl) uiEl.classList.remove('hidden');
            if (controls) controls.lock();
        });
    }

    if (backToMenuBtn) {
        backToMenuBtn.addEventListener('click', function(e) {
            e.stopPropagation();
            if (controls) controls.unlock();
            openMainMenu();
        });
    }

    if (sensSliderEl && sensValueEl) {
        sensSliderEl.addEventListener('input', function() {
            mouseSensitivity = parseFloat(sensSliderEl.value);
            sensValueEl.textContent = mouseSensitivity.toFixed(2);
            if (controls) controls.pointerSpeed = mouseSensitivity;
        });
    }

    if (brightnessSliderEl && brightnessValueEl) {
        brightnessSliderEl.addEventListener('input', function() {
            gameBrightness = parseInt(brightnessSliderEl.value, 10);
            brightnessValueEl.textContent = gameBrightness + '%';
            applyBrightness();
        });
    }

    if (resetSettingsBtn) {
        resetSettingsBtn.addEventListener('click', function() {
            mouseSensitivity = 1.0;
            gameBrightness = 100;
            if (sensSliderEl) sensSliderEl.value = '1.0';
            if (sensValueEl) sensValueEl.textContent = '1.00';
            if (brightnessSliderEl) brightnessSliderEl.value = '100';
            if (brightnessValueEl) brightnessValueEl.textContent = '100%';
            if (controls) controls.pointerSpeed = 1.0;
            applyBrightness();
        });
    }
}

function applyBrightness() {
    document.body.style.filter = 'brightness(' + gameBrightness / 100 + ')';
}

// --- FLASHLIGHT ON F (STRONG SPOTLIGHT + CONE BEAM) ---
function setupFlashlight() {
    if (!camera) return;
    flashlight = new THREE.SpotLight(0xe6fff0, 0, 26, Math.PI / 5.2, 0.52, 1.15);
    flashlight.position.set(0.16, -0.1, 0);

    flashlightTarget = new THREE.Object3D();
    flashlightTarget.position.set(0.1, -0.25, -14);

    camera.add(flashlight);
    camera.add(flashlightTarget);
    flashlight.target = flashlightTarget;

    flashlightSpotSpotLight = new THREE.SpotLight(0xc8f7dc, 0, 12, Math.PI / 7.5, 0.7, 1.4);
    flashlightSpotSpotLight.position.set(0.16, -0.1, 0);
    flashlightSpotSpotLight.target = flashlightTarget;
    camera.add(flashlightSpotSpotLight);

    const beamGeo = new THREE.ConeGeometry(1.45, 9.5, 20, 1, true);
    beamGeo.translate(0, -4.75, 0);
    beamGeo.rotateX(-Math.PI / 2);
    const beamMat = new THREE.MeshBasicMaterial({
        color: 0xbef5d6,
        transparent: true,
        opacity: 0.065,
        side: THREE.DoubleSide,
        depthWrite: false
    });
    flashlightBeamMesh = new THREE.Mesh(beamGeo, beamMat);
    flashlightBeamMesh.position.set(0.16, -0.12, -0.25);
    flashlightBeamMesh.visible = false;
    camera.add(flashlightBeamMesh);
}

function toggleFlashlight() {
    if (!flashlight) return;
    isFlashlightOn = !isFlashlightOn;
    flashlight.intensity = isFlashlightOn ? 4.8 : 0;
    if (flashlightSpotSpotLight) {
        flashlightSpotSpotLight.intensity = isFlashlightOn ? 2.4 : 0;
    }
    if (flashlightBeamMesh) {
        flashlightBeamMesh.visible = isFlashlightOn;
    }
    if (flashlightStatusEl) {
        flashlightStatusEl.textContent = isFlashlightOn ? 'ON' : 'OFF';
    }
    playSound('click');
}

// --- TOP SPAWN DIRECTION ALERT ---
function showTopSpawnAlert(spawnX, spawnZ) {
    if (!topSpawnAlertEl || !controls || !camera) return;
    const playerPos = controls.getObject().position;
    const forward = new THREE.Vector3();
    camera.getWorldDirection(forward);
    forward.y = 0;
    forward.normalize();

    const right = new THREE.Vector3().crossVectors(forward, new THREE.Vector3(0, 1, 0)).normalize();
    const toZombie = new THREE.Vector3(spawnX - playerPos.x, 0, spawnZ - playerPos.z).normalize();

    const sideDot = toZombie.dot(right);
    const percentX = Math.max(12, Math.min(88, 50 + sideDot * 38));

    topSpawnAlertEl.style.background =
        'radial-gradient(ellipse at ' +
        percentX +
        '% 0%, rgba(255, 18, 50, 0.88) 0%, rgba(155, 0, 22, 0.35) 45%, transparent 75%)';
    topSpawnAlertEl.classList.add('active');

    if (topAlertTimeout) clearTimeout(topAlertTimeout);
    topAlertTimeout = setTimeout(function() {
        topSpawnAlertEl.classList.remove('active');
    }, 1150);
}

// --- WIND GRASS ---
function createDenseWindGrass() {
    if (!scene) return;
    const bladeGeo = new THREE.ConeGeometry(0.085, 0.95, 4);
    bladeGeo.translate(0, 0.475, 0);

    const grassMats = [
        new THREE.MeshStandardMaterial({ color: 0x0d2411, roughness: 0.9 }),
        new THREE.MeshStandardMaterial({ color: 0x133016, roughness: 0.88 }),
        new THREE.MeshStandardMaterial({ color: 0x091a0c, roughness: 0.94 })
    ];

    let clusterCenterX = 0;
    let clusterCenterZ = 0;

    for (let i = 0; i < 750; i++) {
        const isClusterCenter = i % 10 === 0;

        if (isClusterCenter) {
            clusterCenterX = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
            clusterCenterZ = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        }

        const rawX = isClusterCenter ? clusterCenterX : clusterCenterX + (Math.random() - 0.5) * 3.8;
        const rawZ = isClusterCenter ? clusterCenterZ : clusterCenterZ + (Math.random() - 0.5) * 3.8;

        const gx = Math.max(-MAP_LIMIT + 1, Math.min(MAP_LIMIT - 1, rawX));
        const gz = Math.max(-MAP_LIMIT + 1, Math.min(MAP_LIMIT - 1, rawZ));

        if (isInsideCabinArea(gx, gz, 1.4) || isInsideShedArea(gx, gz, 1.2)) continue;

        const mat = grassMats[i % grassMats.length];
        const blade = new THREE.Mesh(bladeGeo, mat);
        const scaleY = 0.75 + Math.random() * 1.15;
        blade.scale.set(0.8 + Math.random() * 0.7, scaleY, 0.8 + Math.random() * 0.7);
        blade.position.set(gx, 0, gz);
        blade.rotation.y = Math.random() * Math.PI * 2;
        scene.add(blade);

        grassBlades.push({
            mesh: blade,
            baseX: gx,
            baseZ: gz,
            phase: gx * 0.14 + gz * 0.11 + Math.random() * 1.5,
            bendAmount: 0.14 + Math.random() * 0.14
        });
    }
}

function updateWindGrass() {
    const windTime = gameTime * 2.35;
    const gust = 0.75 + 0.35 * Math.sin(gameTime * 0.85);

    for (let i = 0; i < grassBlades.length; i++) {
        const gb = grassBlades[i];
        const swayX = Math.sin(windTime + gb.phase) * gb.bendAmount * gust;
        const swayZ = Math.cos(windTime * 0.78 + gb.phase) * (gb.bendAmount * 0.65) * gust;

        gb.mesh.rotation.z = swayX;
        gb.mesh.rotation.x = swayZ;
    }
}

// --- FALLING LEAVES & AMBIENT AUDIO ---
function createFallingLeaves() {
    if (!scene) return;
    const leafGeo = new THREE.PlaneGeometry(0.2, 0.12);
    const leafColors = [0x37521d, 0x5c3615, 0x6e2719, 0x24421b];

    for (let i = 0; i < 95; i++) {
        const mat = new THREE.MeshBasicMaterial({
            color: leafColors[i % leafColors.length],
            side: THREE.DoubleSide
        });
        const leaf = new THREE.Mesh(leafGeo, mat);
        leaf.position.set(
            (Math.random() - 0.5) * 90,
            1 + Math.random() * 14,
            (Math.random() - 0.5) * 90
        );
        scene.add(leaf);
        fallingLeaves.push({
            mesh: leaf,
            fallSpeed: 0.55 + Math.random() * 0.65,
            swayPhase: Math.random() * Math.PI * 2,
            swaySpeed: 1.4 + Math.random() * 1.6,
            spinSpeed: (Math.random() - 0.5) * 3.5
        });
    }
}

function updateFallingLeaves(delta) {
    if (!controls) return;
    const playerPos = controls.getObject().position;
    for (const lf of fallingLeaves) {
        lf.swayPhase += lf.swaySpeed * delta;
        lf.mesh.position.y -= lf.fallSpeed * delta;
        lf.mesh.position.x += (1.1 + Math.sin(lf.swayPhase) * 1.4) * delta;
        lf.mesh.position.z += Math.cos(lf.swayPhase * 0.8) * 0.9 * delta;
        lf.mesh.rotation.x += lf.spinSpeed * delta;
        lf.mesh.rotation.y += lf.spinSpeed * 0.7 * delta;

        if (lf.mesh.position.y < 0.08 || lf.mesh.position.distanceTo(playerPos) > 55) {
            lf.mesh.position.set(
                playerPos.x + (Math.random() - 0.5) * 44,
                7 + Math.random() * 9,
                playerPos.z + (Math.random() - 0.5) * 44
            );
        }
    }
}

function initWindSound() {
    if (!audioCtx || windGainNode) return;

    const bufferSize = audioCtx.sampleRate * 2;
    const noiseBuffer = audioCtx.createBuffer(1, bufferSize, audioCtx.sampleRate);
    const output = noiseBuffer.getChannelData(0);
    let lastOut = 0.0;
    for (let i = 0; i < bufferSize; i++) {
        const white = Math.random() * 2 - 1;
        output[i] = (lastOut + 0.02 * white) / 1.02;
        lastOut = output[i];
        output[i] *= 2.6;
    }

    const whiteNoise = audioCtx.createBufferSource();
    whiteNoise.buffer = noiseBuffer;
    whiteNoise.loop = true;

    windFilterNode = audioCtx.createBiquadFilter();
    windFilterNode.type = 'bandpass';
    windFilterNode.frequency.value = 340;
    windFilterNode.Q.value = 1.6;

    windGainNode = audioCtx.createGain();
    windGainNode.gain.value = isMusicEnabled ? 0.032 : 0;

    whiteNoise.connect(windFilterNode);
    windFilterNode.connect(windGainNode);
    windGainNode.connect(audioCtx.destination);
    whiteNoise.start();

    const grassNoise = audioCtx.createBufferSource();
    grassNoise.buffer = noiseBuffer;
    grassNoise.loop = true;

    grassRustleFilterNode = audioCtx.createBiquadFilter();
    grassRustleFilterNode.type = 'bandpass';
    grassRustleFilterNode.frequency.value = 1850;
    grassRustleFilterNode.Q.value = 2.2;

    grassRustleGainNode = audioCtx.createGain();
    grassRustleGainNode.gain.value = isMusicEnabled ? 0.018 : 0;

    grassNoise.connect(grassRustleFilterNode);
    grassRustleFilterNode.connect(grassRustleGainNode);
    grassRustleGainNode.connect(audioCtx.destination);
    grassNoise.start();
}

function updateWindSound() {
    if (!audioCtx || !windGainNode || !windFilterNode || !controls) return;
    if (!isMusicEnabled || isInMenu || isGameOver || victoryTriggered) {
        windGainNode.gain.setTargetAtTime(0, audioCtx.currentTime, 0.15);
        if (grassRustleGainNode) grassRustleGainNode.gain.setTargetAtTime(0, audioCtx.currentTime, 0.15);
        return;
    }
    const playerPos = controls.getObject().position;
    const insideShelter =
        isInsideCabinArea(playerPos.x, playerPos.z, -0.2) || isInsideShedArea(playerPos.x, playerPos.z, -0.2);
    const gustWave = Math.sin(gameTime * 1.35);

    const targetVol = insideShelter ? 0.01 : 0.036 + gustWave * 0.014;
    const targetFreq = insideShelter ? 180 : 320 + gustWave * 110;

    windGainNode.gain.setTargetAtTime(targetVol, audioCtx.currentTime, 0.2);
    windFilterNode.frequency.setTargetAtTime(targetFreq, audioCtx.currentTime, 0.2);

    if (grassRustleGainNode && grassRustleFilterNode) {
        const moveBoost = moveForward || moveBackward || moveLeft || moveRight ? 0.014 : 0;
        const rustleVol = insideShelter ? 0.002 : Math.max(0.004, 0.02 + gustWave * 0.011 + moveBoost);
        const rustleFreq = 1750 + gustWave * 420;
        grassRustleGainNode.gain.setTargetAtTime(rustleVol, audioCtx.currentTime, 0.14);
        grassRustleFilterNode.frequency.setTargetAtTime(rustleFreq, audioCtx.currentTime, 0.14);
    }
}

// --- CABIN & DOOR (E + 6s ZOMBIE BREACH) ---
function isInsideCabinArea(x, z, padding) {
    const pad = typeof padding === 'number' ? padding : 2.0;
    return (
        Math.abs(x - CABIN_POS.x) < CABIN_SIZE.halfW + pad &&
        Math.abs(z - CABIN_POS.z) < CABIN_SIZE.halfD + pad
    );
}

function addWallWithCollider(centerX, centerY, centerZ, width, height, depth, material) {
    if (!scene) return;
    const geo = new THREE.BoxGeometry(width, height, depth);
    const mesh = new THREE.Mesh(geo, material);
    mesh.position.set(centerX, centerY, centerZ);
    scene.add(mesh);

    wallColliders.push({
        minX: centerX - width / 2,
        maxX: centerX + width / 2,
        minZ: centerZ - depth / 2,
        maxZ: centerZ + depth / 2
    });
}

function createCabin() {
    if (!scene) return;
    const cx = CABIN_POS.x;
    const cz = CABIN_POS.z;
    const hw = CABIN_SIZE.halfW;
    const hd = CABIN_SIZE.halfD;
    const wallH = 3.8;
    const wallT = 0.5;
    const doorWidth = 2.3;

    const woodWallMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.06,
        roughness: 0.85,
        metalness: 0.05
    });

    const darkWoodMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x69503e,
        bumpMap: sharedCabinWoodTex,
        bumpScale: 0.08,
        roughness: 0.9
    });

    const stoneMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        bumpMap: sharedStoneTex,
        bumpScale: 0.09,
        roughness: 0.92
    });

    const glassMat = new THREE.MeshStandardMaterial({
        color: 0xffb85c,
        emissive: 0x663300,
        emissiveIntensity: 0.45,
        roughness: 0.2,
        metalness: 0.1
    });

    const foundation = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 0.8, 0.35, hd * 2 + 0.8), stoneMat);
    foundation.position.set(cx, 0.15, cz);
    scene.add(foundation);

    const porch = new THREE.Mesh(new THREE.BoxGeometry(3.4, 0.22, 1.8), darkWoodMat);
    porch.position.set(cx, 0.11, cz + hd + 0.9);
    scene.add(porch);

    const floor = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 - 0.1, 0.16, hd * 2 - 0.1), woodWallMat);
    floor.position.set(cx, 0.22, cz);
    scene.add(floor);

    addWallWithCollider(cx, wallH / 2 + 0.15, cz - hd, hw * 2 + wallT, wallH, wallT, woodWallMat);
    addWallWithCollider(cx - hw, wallH / 2 + 0.15, cz, wallT, wallH, hd * 2, woodWallMat);
    addWallWithCollider(cx + hw, wallH / 2 + 0.15, cz, wallT, wallH, hd * 2, woodWallMat);

    const sideSegmentW = (hw * 2 - doorWidth) / 2;
    addWallWithCollider(cx - hw + sideSegmentW / 2, wallH / 2 + 0.15, cz + hd, sideSegmentW, wallH, wallT, woodWallMat);
    addWallWithCollider(cx + hw - sideSegmentW / 2, wallH / 2 + 0.15, cz + hd, sideSegmentW, wallH, wallT, woodWallMat);

    const headerH = 1.0;
    const header = new THREE.Mesh(new THREE.BoxGeometry(doorWidth, headerH, wallT), darkWoodMat);
    header.position.set(cx, wallH + 0.15 - headerH / 2, cz + hd);
    scene.add(header);

    const postPositions = [
        [cx - hw, cz - hd],
        [cx + hw, cz - hd],
        [cx - hw, cz + hd],
        [cx + hw, cz + hd]
    ];
    for (const posPair of postPositions) {
        const post = new THREE.Mesh(new THREE.BoxGeometry(0.62, wallH + 0.3, 0.62), darkWoodMat);
        post.position.set(posPair[0], wallH / 2 + 0.2, posPair[1]);
        scene.add(post);
    }

    const doorH = wallH - headerH;
    cabinDoorGroup = new THREE.Group();
    const doorPanel = new THREE.Mesh(new THREE.BoxGeometry(doorWidth - 0.12, doorH, 0.18), darkWoodMat);
    doorPanel.position.set((doorWidth - 0.12) / 2, 0, 0);
    cabinDoorGroup.add(doorPanel);

    const doorHandle = new THREE.Mesh(
        new THREE.SphereGeometry(0.065, 8, 8),
        new THREE.MeshStandardMaterial({ color: 0xc9a24c, metalness: 0.8, roughness: 0.25 })
    );
    doorHandle.position.set(doorWidth - 0.32, -0.1, 0.13);
    cabinDoorGroup.add(doorHandle);

    cabinDoorGroup.position.set(cx - doorWidth / 2 + 0.06, doorH / 2 + 0.15, cz + hd + 0.08);
    cabinDoorIsOpen = false;
    cabinDoorBroken = false;
    cabinDoorTargetAngle = cabinDoorClosedAngle;
    cabinDoorGroup.rotation.set(0, cabinDoorClosedAngle, 0);
    scene.add(cabinDoorGroup);

    const winGroup = new THREE.Group();
    const pane = new THREE.Mesh(new THREE.BoxGeometry(1.3, 1.1, 0.08), glassMat);
    winGroup.add(pane);
    const frameTop = new THREE.Mesh(new THREE.BoxGeometry(1.46, 0.12, 0.22), darkWoodMat);
    frameTop.position.y = 0.56;
    const frameBot = new THREE.Mesh(new THREE.BoxGeometry(1.52, 0.14, 0.28), darkWoodMat);
    frameBot.position.y = -0.56;
    const frameLeft = new THREE.Mesh(new THREE.BoxGeometry(0.12, 1.2, 0.22), darkWoodMat);
    frameLeft.position.x = -0.66;
    const frameRight = new THREE.Mesh(new THREE.BoxGeometry(0.12, 1.2, 0.22), darkWoodMat);
    frameRight.position.x = 0.66;
    const crossBar = new THREE.Mesh(new THREE.BoxGeometry(1.3, 0.06, 0.14), darkWoodMat);
    winGroup.add(frameTop, frameBot, frameLeft, frameRight, crossBar);
    winGroup.position.set(cx + hw + 0.22, 2.2, cz);
    winGroup.rotation.y = Math.PI / 2;
    scene.add(winGroup);

    const roofLeft = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.5, 0.28, hd * 1.48), darkWoodMat);
    roofLeft.position.set(cx, wallH + 1.25, cz - hd * 0.45);
    roofLeft.rotation.x = Math.PI / 5.5;
    scene.add(roofLeft);

    const roofRight = new THREE.Mesh(new THREE.BoxGeometry(hw * 2 + 1.5, 0.28, hd * 1.48), darkWoodMat);
    roofRight.position.set(cx, wallH + 1.25, cz + hd * 0.45);
    roofRight.rotation.x = -Math.PI / 5.5;
    scene.add(roofRight);

    const chimney = new THREE.Mesh(new THREE.BoxGeometry(1.0, 2.6, 1.0), stoneMat);
    chimney.position.set(cx - 2.2, wallH + 1.7, cz - 1.5);
    scene.add(chimney);

    const fenceRadius = 7.4;
    for (let i = -3; i <= 3; i++) {
        if (i === 0) continue;
        const fx = cx + i * 2.1;
        const fz = cz + fenceRadius;
        const post = new THREE.Mesh(new THREE.BoxGeometry(0.16, 1.05, 0.16), darkWoodMat);
        post.position.set(fx, 0.52, fz);
        scene.add(post);

        const rail = new THREE.Mesh(new THREE.BoxGeometry(2.1, 0.09, 0.06), darkWoodMat);
        rail.position.set(fx + 1.05, 0.72, fz);
        if (i < 3) scene.add(rail);
    }

    const cabinLight = new THREE.PointLight(0xff8833, 1.25, 14);
    cabinLight.position.set(cx, 3.1, cz);
    scene.add(cabinLight);

    const lampBulb = new THREE.Mesh(
        new THREE.SphereGeometry(0.16, 10, 10),
        new THREE.MeshBasicMaterial({ color: 0xffb866 })
    );
    lampBulb.position.set(cx, 3.25, cz);
    scene.add(lampBulb);
}

function toggleCabinDoorByPlayer() {
    if (!cabinDoorGroup || cabinDoorBroken || !controls) return;
    const playerPos = controls.getObject().position;
    const distDoor = Math.hypot(playerPos.x - cabinDoorPos.x, playerPos.z - cabinDoorPos.z);
    if (distDoor > 3.6) return;

    cabinDoorIsOpen = !cabinDoorIsOpen;
    cabinDoorTargetAngle = cabinDoorIsOpen ? cabinDoorOpenAngle : cabinDoorClosedAngle;
    playSound('click');
    showBannerAlert(
        'CABIN DOOR',
        cabinDoorIsOpen ? 'CABIN DOOR OPENED' : 'CABIN DOOR CLOSED',
        cabinDoorIsOpen ? 'Zombies can enter if nearby.' : 'Zombies need ~6s to break it down.',
        cabinDoorIsOpen ? 'danger' : 'safe'
    );
}

function updateCabinDoor(delta) {
    cabinDoorColliders = [];

    if (!cabinDoorGroup) return;

    if (cabinDoorBroken) {
        cabinDoorGroup.rotation.z = THREE.MathUtils.lerp(cabinDoorGroup.rotation.z, -Math.PI / 2.2, delta * 9);
        cabinDoorGroup.position.y = THREE.MathUtils.lerp(cabinDoorGroup.position.y, 0.2, delta * 9);
        return;
    }

    cabinDoorGroup.rotation.y = THREE.MathUtils.lerp(cabinDoorGroup.rotation.y, cabinDoorTargetAngle, delta * 10);

    if (cabinDoorBreachTimer > 0) {
        cabinDoorGroup.rotation.z = Math.sin(gameTime * 45) * 0.035;
    } else {
        cabinDoorGroup.rotation.z = THREE.MathUtils.lerp(cabinDoorGroup.rotation.z, 0, delta * 10);
    }

    if (!cabinDoorIsOpen) {
        cabinDoorColliders.push({
            minX: CABIN_POS.x - 1.15,
            maxX: CABIN_POS.x + 1.15,
            minZ: CABIN_POS.z + CABIN_SIZE.halfD - 0.25,
            maxZ: CABIN_POS.z + CABIN_SIZE.halfD + 0.25
        });
    }
}

function resolveWallCollisions(pos, radius) {
    const allColliders = cabinDoorColliders.length > 0 ? wallColliders.concat(cabinDoorColliders) : wallColliders;
    for (const w of allColliders) {
        const closestX = Math.max(w.minX, Math.min(pos.x, w.maxX));
        const closestZ = Math.max(w.minZ, Math.min(pos.z, w.maxZ));

        const dx = pos.x - closestX;
        const dz = pos.z - closestZ;
        const distSq = dx * dx + dz * dz;

        if (distSq < radius * radius) {
            const dist = Math.sqrt(distSq);
            if (dist > 0.0001) {
                const overlap = radius - dist;
                pos.x += (dx / dist) * overlap;
                pos.z += (dz / dist) * overlap;
            } else {
                const leftPen = Math.abs(pos.x - w.minX);
                const rightPen = Math.abs(pos.x - w.maxX);
                const topPen = Math.abs(pos.z - w.minZ);
                const bottomPen = Math.abs(pos.z - w.maxZ);
                const minPen = Math.min(leftPen, rightPen, topPen, bottomPen);

                if (minPen === leftPen) pos.x = w.minX - radius;
                else if (minPen === rightPen) pos.x = w.maxX + radius;
                else if (minPen === topPen) pos.z = w.minZ - radius;
                else pos.z = w.maxZ + radius;
            }
        }
    }
}

// --- GRENADE ---
function createGrenadeMesh() {
    const group = new THREE.Group();
    const metalMat = new THREE.MeshStandardMaterial({
        color: 0x456334,
        roughness: 0.45,
        metalness: 0.45
    });
    const darkSteelMat = new THREE.MeshStandardMaterial({
        color: 0x2a2e2b,
        roughness: 0.35,
        metalness: 0.8
    });

    const body = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.11, 0.24, 12), metalMat);
    group.add(body);

    for (const r of[-0.06, 0, 0.06]) {
        const rib = new THREE.Mesh(new THREE.TorusGeometry(0.115, 0.012, 6, 14), darkSteelMat);
        rib.rotation.x = Math.PI / 2;
        rib.position.y = r;
        group.add(rib);
    }

    const cap = new THREE.Mesh(new THREE.CylinderGeometry(0.05, 0.06, 0.07, 10), darkSteelMat);
    cap.position.y = 0.15;
    group.add(cap);

    const pinRing = new THREE.Mesh(
        new THREE.TorusGeometry(0.035, 0.008, 6, 12),
        new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.9, roughness: 0.2 })
    );
    pinRing.position.set(0.06, 0.16, 0);
    group.add(pinRing);

    const glowRing = new THREE.Mesh(
        new THREE.TorusGeometry(0.12, 0.014, 6, 12),
        new THREE.MeshBasicMaterial({ color: 0xff2a00 })
    );
    glowRing.rotation.x = Math.PI / 2;
    glowRing.position.y = 0.03;
    group.add(glowRing);

    return group;
}

function spawnGrenadePickup() {
    if (!scene) return;
    if (grenadePickup) {
        scene.remove(grenadePickup);
        grenadePickup = null;
    }

    const crateMat = new THREE.MeshStandardMaterial({
        map: sharedCabinWoodTex,
        color: 0x7a5230,
        roughness: 0.85
    });
    const crate = new THREE.Mesh(new THREE.BoxGeometry(0.85, 0.72, 0.85), crateMat);
    crate.position.set(CABIN_POS.x, 0.56, CABIN_POS.z - 1.8);
    scene.add(crate);

    const mesh = createGrenadeMesh();
    mesh.scale.set(1.55, 1.55, 1.55);
    mesh.position.set(CABIN_POS.x, 1.15, CABIN_POS.z - 1.8);
    scene.add(mesh);
    grenadePickup = mesh;
}

function updateGrenadePickup(delta) {
    if (!controls || !scene) return;
    if (!grenadePickup) {
        if (grenadeCount === 0 && thrownGrenades.length === 0) {
            grenadeRespawnTimer += delta;
            if (grenadeRespawnTimer >= 15) {
                grenadeRespawnTimer = 0;
                const mesh = createGrenadeMesh();
                mesh.scale.set(1.55, 1.55, 1.55);
                mesh.position.set(CABIN_POS.x, 1.15, CABIN_POS.z - 1.8);
                scene.add(mesh);
                grenadePickup = mesh;
            }
        }
        return;
    }

    grenadePickup.rotation.y += delta * 2.2;
    grenadePickup.position.y = 1.15 + Math.sin(gameTime * 3.5) * 0.08;

    const playerPos = controls.getObject().position;
    const dist = Math.hypot(playerPos.x - grenadePickup.position.x, playerPos.z - grenadePickup.position.z);

    if (dist < 1.8 && !isGameOver && playerHealth > 0) {
        scene.remove(grenadePickup);
        grenadePickup = null;
        grenadeCount++;
        if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
        playSound('pickup');
        equipWeapon('grenade');
    }
}

function throwGrenade() {
    if (grenadeCount <= 0 || !camera || !scene) return;

    grenadeCount--;
    if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;

    const gMesh = createGrenadeMesh();
    gMesh.position.copy(camera.position);

    const dir = new THREE.Vector3();
    camera.getWorldDirection(dir);
    const throwVel = dir.multiplyScalar(15.5);
    throwVel.y += 4.5;

    scene.add(gMesh);
    thrownGrenades.push({
        mesh: gMesh,
        velocity: throwVel,
        timer: 2.0
    });

    if (grenadeCount === 0) {
        equipWeapon('blaster');
    }
}

function detonateGrenade(pos) {
    if (!scene || !controls) return;
    playSound('explosion');

    for (let i = 0; i < 36; i++) {
        const isFire = i % 2 === 0;
        const pGeo = new THREE.SphereGeometry(isFire ? 0.18 : 0.1, 6, 6);
        const pMat = new THREE.MeshBasicMaterial({ color: isFire ? 0xff5500 : 0xffcc22 });
        const p = new THREE.Mesh(pGeo, pMat);
        p.position.copy(pos);
        p.position.y += 0.3;
        scene.add(p);

        const vel = new THREE.Vector3(
            (Math.random() - 0.5) * 0.75,
            Math.random() * 0.55 + 0.15,
            (Math.random() - 0.5) * 0.75
        );
        explosionParticles.push({ mesh: p, velocity: vel, life: 28 });
    }

    if (bossMesh && !bossState.dying) {
        const dBoss = bossMesh.position.distanceTo(pos);
        if (dBoss <= 8.0) {
            damageBoss(6);
        }
    }

    const blastRadius = 7.5;
    for (let j = zombies.length - 1; j >= 0; j--) {
        const z = zombies[j];
        const dist = z.position.distanceTo(pos);
        if (dist <= blastRadius) {
            createBloodSplatter(z.position);
            scene.remove(z);
            zombies.splice(j, 1);
            kills++;
            if (killsEl) killsEl.textContent = kills;
        }
    }

    if (FRIENDLY_FIRE) {
        const playerPos = controls.getObject().position;
        const distToPlayer = Math.hypot(playerPos.x - pos.x, playerPos.z - pos.z);
        if (!isPlayerInShedZone() && distToPlayer < 6.5 && !isGameOver && playerHealth > 0) {
            const selfDamage = distToPlayer < 3.2 ? 3 : 2;
            playerHealth = Math.max(0, playerHealth - selfDamage);
            if (healthEl) healthEl.textContent = playerHealth + '/5';
            if (playerHealth <= 0) gameOver();
        }
    }
}

function updateThrownGrenades(delta) {
    if (!scene) return;
    for (let i = thrownGrenades.length - 1; i >= 0; i--) {
        const g = thrownGrenades[i];
        g.timer -= delta;

        g.velocity.y -= 24.0 * delta;
        g.mesh.position.addScaledVector(g.velocity, delta);
        g.mesh.rotation.x += 10 * delta;
        g.mesh.rotation.z += 8 * delta;

        if (g.mesh.position.y < 0.15) {
            g.mesh.position.y = 0.15;
            g.velocity.y = -g.velocity.y * 0.35;
            g.velocity.x *= 0.65;
            g.velocity.z *= 0.65;
        }

        for (const w of wallColliders) {
            if (
                g.mesh.position.x > w.minX - 0.15 &&
                g.mesh.position.x < w.maxX + 0.15 &&
                g.mesh.position.z > w.minZ - 0.15 &&
                g.mesh.position.z < w.maxZ + 0.15
            ) {
                g.velocity.x = -g.velocity.x * 0.5;
                g.velocity.z = -g.velocity.z * 0.5;
            }
        }

        if (g.timer <= 0) {
            detonateGrenade(g.mesh.position.clone());
            scene.remove(g.mesh);
            thrownGrenades.splice(i, 1);
        }
    }

    for (let i = explosionParticles.length - 1; i >= 0; i--) {
        const ep = explosionParticles[i];
        ep.mesh.position.add(ep.velocity);
        ep.velocity.y -= 0.015;
        ep.life--;
        if (ep.life <= 0) {
            scene.remove(ep.mesh);
            explosionParticles.splice(i, 1);
        }
    }
}

function triggerPhase(phaseNum) {
    if (isGameOver || playerHealth <= 0 || bossSpawned) return;
    currentPhase = Math.min(phaseNum, MAX_PHASES);
    if (phaseIndicatorEl) {
        phaseIndicatorEl.textContent = currentPhase + ' / ' + MAX_PHASES;
    }

    const cfg = PHASE_CONFIG[currentPhase];
    if (cfg) {
        showBannerAlert('PHASE ALERT', cfg.title, cfg.subtitle);
    }

    playPhaseSound(currentPhase);
    spawnTimer = 0;
}

function playPhaseSound(phaseNum) {
    if (!audioCtx || !isMusicEnabled) return;
    const now = audioCtx.currentTime;
    const osc = audioCtx.createOscillator();
    const gain = audioCtx.createGain();

    osc.type = 'triangle';
    const baseFreq = 190 + phaseNum * 35;
    osc.frequency.setValueAtTime(baseFreq, now);
    osc.frequency.exponentialRampToValueAtTime(baseFreq * 1.25, now + 0.16);

    gain.gain.setValueAtTime(0.001, now);
    gain.gain.linearRampToValueAtTime(0.045, now + 0.02);
    gain.gain.exponentialRampToValueAtTime(0.0008, now + 0.18);

    osc.connect(gain);
    gain.connect(audioCtx.destination);
    osc.start(now);
    osc.stop(now + 0.19);
}

function toggleMusic() {
    isMusicEnabled = !isMusicEnabled;
    if (isMusicEnabled) {
        if (musicToggleBtn) musicToggleBtn.textContent = 'SOUND: ON (M)';
        bgMusic.play().catch(function() {});
    } else {
        if (musicToggleBtn) musicToggleBtn.textContent = 'SOUND: OFF (M)';
        bgMusic.pause();
    }
    updateWindSound();
}

function initAudio() {
    if (isMusicEnabled) {
        bgMusic.play().catch(function() {});
    }
    if (!audioCtx) {
        const AudioContextClass = window.AudioContext || window.webkitAudioContext;
        if (AudioContextClass) {
            audioCtx = new AudioContextClass();
            const osc = audioCtx.createOscillator();
            const gain = audioCtx.createGain();
            osc.type = 'sine';
            osc.frequency.setValueAtTime(55, audioCtx.currentTime);
            gain.gain.setValueAtTime(0.05, audioCtx.currentTime);
            osc.connect(gain);
            gain.connect(audioCtx.destination);
            osc.start();
        }
    }
    initWindSound();
}

function playSound(type) {
    if (!audioCtx) return;
    const osc = audioCtx.createOscillator();
    const gain = audioCtx.createGain();
    osc.connect(gain);
    gain.connect(audioCtx.destination);

    if (type === 'laser') {
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(640, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(110, audioCtx.currentTime + 0.16);
        gain.gain.setValueAtTime(0.11, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.16);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.16);
    } else if (type === 'charged_laser') {
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(240, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(55, audioCtx.currentTime + 0.34);
        gain.gain.setValueAtTime(0.24, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.34);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.34);
    } else if (type === 'punch') {
        osc.type = 'square';
        osc.frequency.setValueAtTime(150, audioCtx.currentTime);
        osc.frequency.linearRampToValueAtTime(40, audioCtx.currentTime + 0.1);
        gain.gain.setValueAtTime(0.15, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.1);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.1);
    } else if (type === 'hit') {
        osc.type = 'triangle';
        osc.frequency.setValueAtTime(300, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(80, audioCtx.currentTime + 0.08);
        gain.gain.setValueAtTime(0.15, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.08);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.08);
    } else if (type === 'pickup') {
        osc.type = 'sine';
        osc.frequency.setValueAtTime(420, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(760, audioCtx.currentTime + 0.12);
        gain.gain.setValueAtTime(0.12, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.01, audioCtx.currentTime + 0.12);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.12);
    } else if (type === 'explosion') {
        osc.type = 'sawtooth';
        osc.frequency.setValueAtTime(120, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(22, audioCtx.currentTime + 0.45);
        gain.gain.setValueAtTime(0.28, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.45);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.45);
    } else if (type === 'click') {
        osc.type = 'sine';
        osc.frequency.setValueAtTime(880, audioCtx.currentTime);
        osc.frequency.exponentialRampToValueAtTime(520, audioCtx.currentTime + 0.04);
        gain.gain.setValueAtTime(0.06, audioCtx.currentTime);
        gain.gain.exponentialRampToValueAtTime(0.005, audioCtx.currentTime + 0.04);
        osc.start();
        osc.stop(audioCtx.currentTime + 0.04);
    }
}

// --- SKY, STARS, CLOUDS & REALISTIC FOREST ---
function createSkyAndStars() {
    if (!scene) return;
    const skyCanvas = document.createElement('canvas');
    skyCanvas.width = 512;
    skyCanvas.height = 512;
    const sCtx = skyCanvas.getContext('2d');
    const grad = sCtx.createLinearGradient(0, 0, 0, 512);
    grad.addColorStop(0.0, '#000102');
    grad.addColorStop(0.55, '#020605');
    grad.addColorStop(0.88, '#050c09');
    grad.addColorStop(1.0, '#0c0305');
    sCtx.fillStyle = grad;
    sCtx.fillRect(0, 0, 512, 512);

    const skyTex = new THREE.CanvasTexture(skyCanvas);
    const skyGeo = new THREE.SphereGeometry(650, 32, 20);
    const skyMat = new THREE.MeshBasicMaterial({ map: skyTex, side: THREE.BackSide, fog: false });
    const sky = new THREE.Mesh(skyGeo, skyMat);
    scene.add(sky);

    const moonGeo = new THREE.SphereGeometry(20, 24, 24);
    const moonMat = new THREE.MeshBasicMaterial({ color: 0x8ea699, fog: false });
    const moon = new THREE.Mesh(moonGeo, moonMat);
    moon.position.set(170, 145, -240);
    scene.add(moon);

    const haloGeo = new THREE.SphereGeometry(32, 24, 24);
    const haloMat = new THREE.MeshBasicMaterial({
        color: 0x2c473a,
        transparent: true,
        opacity: 0.09,
        fog: false
    });
    const halo = new THREE.Mesh(haloGeo, haloMat);
    halo.position.copy(moon.position);
    scene.add(halo);

    const starGeo = new THREE.BufferGeometry();
    const starCount = 420;
    const starPositions = [];
    for (let i = 0; i < starCount; i++) {
        starPositions.push(
            (Math.random() - 0.5) * 950,
            Math.random() * 420 + 60,
            (Math.random() - 0.5) * 950
        );
    }
    starGeo.setAttribute('position', new THREE.Float32BufferAttribute(starPositions, 3));
    const starMat = new THREE.PointsMaterial({
        color: 0x8ea896,
        size: 1.7,
        transparent: true,
        opacity: 0.28,
        fog: false
    });
    const starField = new THREE.Points(starGeo, starMat);
    scene.add(starField);
    stars.push({ mesh: starField, mat: starMat });

    const cloudMat = new THREE.MeshBasicMaterial({
        color: 0x060c09,
        transparent: true,
        opacity: 0.28,
        fog: false
    });
    for (let c = 0; c < 18; c++) {
        const cloudGroup = new THREE.Group();
        for (let p = 0; p < 3; p++) {
            const puff = new THREE.Mesh(new THREE.DodecahedronGeometry(14 + Math.random() * 10, 1), cloudMat);
            puff.position.set((p - 1) * 14, (Math.random() - 0.5) * 3, (Math.random() - 0.5) * 8);
            puff.scale.y = 0.35;
            cloudGroup.add(puff);
        }
        cloudGroup.position.set(
            (Math.random() - 0.5) * 420,
            95 + Math.random() * 45,
            (Math.random() - 0.5) * 420
        );
        scene.add(cloudGroup);
        clouds.push({ mesh: cloudGroup, speed: 0.8 + Math.random() * 1.2 });
    }
}

function buildDetailedRealisticTreeGroup(scaleMod, isBorder, trunkMat, leavesMat1, leavesMat2) {
    const tree = new THREE.Group();
    const trunkHeight = (6.4 + Math.random() * 2.6) * scaleMod;
    const trunkRadius = isBorder ? 0.92 : 0.52;

    const trunkGeo = new THREE.CylinderGeometry(trunkRadius * 0.45, trunkRadius * 1.25, trunkHeight, 12);
    const trunk = new THREE.Mesh(trunkGeo, trunkMat);
    trunk.position.y = trunkHeight / 2;
    trunk.rotation.z = (Math.random() - 0.5) * 0.04;
    tree.add(trunk);

    for (let r = 0; r < 5; r++) {
        const rootAng = (r / 5) * Math.PI * 2 + Math.random() * 0.35;
        const root = new THREE.Mesh(
            new THREE.CylinderGeometry(trunkRadius * 0.16, trunkRadius * 0.45, 1.55 * scaleMod, 7),
            trunkMat
        );
        root.position.set(
            Math.cos(rootAng) * trunkRadius * 0.78,
            0.35 * scaleMod,
            Math.sin(rootAng) * trunkRadius * 0.78
        );
        root.rotation.z = Math.cos(rootAng) * 0.52;
        root.rotation.x = -Math.sin(rootAng) * 0.52;
        tree.add(root);
    }

    const tierCount = isBorder ? 7 : 6;
    for (let t = 0; t < tierCount; t++) {
        const tierFrac = t / Math.max(1, tierCount - 1);
        const tierY = (trunkHeight * 0.42 + t * 1.15) * scaleMod;
        const tierRadius = (3.4 - tierFrac * 2.45) * scaleMod * (0.9 + Math.random() * 0.22);
        const branchCount = Math.max(4, 8 - t);

        for (let b = 0; b < branchCount; b++) {
            const ang = (b / branchCount) * Math.PI * 2 + t * 0.55 + Math.random() * 0.25;
            const branchLen = tierRadius * (0.65 + Math.random() * 0.35);

            const branch = new THREE.Mesh(
                new THREE.CylinderGeometry(0.04 * scaleMod, 0.11 * scaleMod, branchLen, 6),
                trunkMat
            );
            branch.position.set(
                Math.cos(ang) * (branchLen * 0.45),
                tierY - branchLen * 0.12,
                Math.sin(ang) * (branchLen * 0.45)
            );
            branch.rotation.z = -Math.cos(ang) * 1.15;
            branch.rotation.x = Math.sin(ang) * 1.15;
            tree.add(branch);

            const foliageMat = (t + b) % 2 === 0 ? leavesMat1 : leavesMat2;
            const foliage = new THREE.Mesh(
                new THREE.ConeGeometry(Math.max(0.45, tierRadius * 0.52), 1.45 * scaleMod, 8),
                foliageMat
            );
            foliage.position.set(
                Math.cos(ang) * branchLen * 0.88,
                tierY + 0.15 * scaleMod,
                Math.sin(ang) * branchLen * 0.88
            );
            foliage.rotation.z = -Math.cos(ang) * 0.35;
            foliage.rotation.x = Math.sin(ang) * 0.35;
            tree.add(foliage);
        }

        const crown = new THREE.Mesh(
            new THREE.ConeGeometry(Math.max(0.55, tierRadius * 0.72), 1.75 * scaleMod, 10),
            t % 2 === 0 ? leavesMat1 : leavesMat2
        );
        crown.position.y = tierY + 0.45 * scaleMod;
        crown.rotation.y = Math.random() * Math.PI;
        tree.add(crown);
    }

    return tree;
}

function createTreeMesh(x, z, trunkMat, leavesMat1, leavesMat2, isBorder) {
    if (!scene) return;
    const scaleMod = isBorder ? 1.35 : 1.0;
    const tree = buildDetailedRealisticTreeGroup(scaleMod, isBorder, trunkMat, leavesMat1, leavesMat2);
    tree.position.set(x, 0, z);
    tree.userData = { hitboxRadius: isBorder ? 1.4 : 0.85 };
    scene.add(tree);
    trees.push(tree);

    acquireTreeGltf(function(gltf) {
        if (!gltf || !gltf.scene || !tree.parent) return;
        const downloadedTree = gltf.scene.clone(true);
        groundModelToFloor(downloadedTree, (isBorder ? 9.5 : 7.2) * scaleMod);
        while (tree.children.length > 0) {
            tree.remove(tree.children[0]);
        }
        tree.add(downloadedTree);
    });
}

function createRealisticForestAndGrass() {
    if (!scene) return;
    const canvas = document.createElement('canvas');
    canvas.width = 1024;
    canvas.height = 1024;
    const ctx = canvas.getContext('2d');

    ctx.fillStyle = '#050e08';
    ctx.fillRect(0, 0, 1024, 1024);

    for (let i = 0; i < 62000; i++) {
        ctx.fillStyle = Math.random() > 0.35 ? '#08170d' : '#0e2414';
        ctx.fillRect(Math.random() * 1024, Math.random() * 1024, 2, 10);
    }

    ctx.strokeStyle = 'rgba(28, 18, 11, 0.6)';
    ctx.lineWidth = 42;
    ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(512, 565);
    ctx.quadraticCurveTo(560, 480, 584, 450);
    ctx.stroke();

    const leafColors = ['#24160b', '#2e1b0d', '#121d0c', '#36100c'];
    for (let i = 0; i < 2400; i++) {
        ctx.fillStyle = leafColors[Math.floor(Math.random() * leafColors.length)];
        ctx.beginPath();
        ctx.ellipse(
            Math.random() * 1024,
            Math.random() * 1024,
            4 + Math.random() * 3,
            2,
            Math.random() * Math.PI,
            0,
            Math.PI * 2
        );
        ctx.fill();
    }

    const grassTexture = new THREE.CanvasTexture(canvas);
    grassTexture.wrapS = THREE.RepeatWrapping;
    grassTexture.wrapT = THREE.RepeatWrapping;
    grassTexture.repeat.set(52, 52);

    const groundGeo = new THREE.PlaneGeometry(230, 230);
    const groundMat = new THREE.MeshStandardMaterial({
        map: grassTexture,
        bumpMap: grassTexture,
        bumpScale: 0.15,
        roughness: 0.94
    });
    const ground = new THREE.Mesh(groundGeo, groundMat);
    ground.rotation.x = -Math.PI / 2;
    scene.add(ground);

    const trunkMat = new THREE.MeshStandardMaterial({
        map: sharedWoodTex,
        bumpMap: sharedWoodTex,
        bumpScale: 0.08,
        roughness: 0.95
    });
    const leavesMat1 = new THREE.MeshStandardMaterial({ color: 0x061309, roughness: 0.9 });
    const leavesMat2 = new THREE.MeshStandardMaterial({ color: 0x0b1d0e, roughness: 0.88 });
    const borderLeavesMat = new THREE.MeshStandardMaterial({ color: 0x030a05, roughness: 0.96 });

    for (let i = 0; i < 145; i++) {
        const x = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 12);
        const z = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 12);
        if (Math.abs(x) < 7 && Math.abs(z) < 7) continue;
        if (isInsideCabinArea(x, z, 3.5)) continue;
        if (isInsideShedArea(x, z, 3.2)) continue;
        if (Math.hypot(x - exitDoorPos.x, z - exitDoorPos.z) < 4.0) continue;

        createTreeMesh(x, z, trunkMat, leavesMat1, leavesMat2, false);
    }

    const borderStep = 2.6;
    for (let pos = -MAP_LIMIT - 6; pos <= MAP_LIMIT + 6; pos += borderStep) {
        for (let layer = 0; layer < 2; layer++) {
            const offset = layer * 3.2;
            if (Math.abs(pos - exitDoorPos.x) > 2.4) {
                createTreeMesh(pos + (Math.random() - 0.5), -MAP_LIMIT - 2 - offset, trunkMat, borderLeavesMat, leavesMat1, true);
            }
            createTreeMesh(pos + (Math.random() - 0.5), MAP_LIMIT + 2 + offset, trunkMat, borderLeavesMat, leavesMat1, true);
            createTreeMesh(-MAP_LIMIT - 2 - offset, pos + (Math.random() - 0.5), trunkMat, borderLeavesMat, leavesMat1, true);
            createTreeMesh(MAP_LIMIT + 2 + offset, pos + (Math.random() - 0.5), trunkMat, borderLeavesMat, leavesMat1, true);
        }
    }

    const lampPostMat = new THREE.MeshStandardMaterial({ color: 0x1e2421, metalness: 0.7, roughness: 0.4 });
    const lanternBulbMat = new THREE.MeshBasicMaterial({ color: 0xffb35c });
    const postCoords = [
        [CABIN_POS.x - 4.2, CABIN_POS.z + 5.6],
        [CABIN_POS.x + 4.2, CABIN_POS.z + 5.6],
        [0, 4],
        [0, -45]
    ];
    for (const coord of postCoords) {
        const lx = coord[0];
        const lz = coord[1];
        const postGroup = new THREE.Group();
        const pole = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.12, 3.6, 8), lampPostMat);
        pole.position.y = 1.8;
        const head = new THREE.Mesh(new THREE.CylinderGeometry(0.24, 0.16, 0.42, 6), lanternBulbMat);
        head.position.y = 3.75;
        postGroup.add(pole, head);
        postGroup.position.set(lx, 0, lz);
        scene.add(postGroup);

        const pLight = new THREE.PointLight(0xff9b3d, 0.55, 8.5);
        pLight.position.set(lx, 3.6, lz);
        scene.add(pLight);
    }

    const bushMat = new THREE.MeshStandardMaterial({ color: 0x08140a, roughness: 0.94 });
    for (let i = 0; i < 80; i++) {
        const bx = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 10);
        const bz = (Math.random() - 0.5) * (MAP_LIMIT * 2 - 10);
        if (Math.abs(bx) < 6 && Math.abs(bz) < 6) continue;
        if (isInsideCabinArea(bx, bz, 2.5) || isInsideShedArea(bx, bz, 2.2)) continue;

        const bushGroup = new THREE.Group();
        for (let b = 0; b < 3; b++) {
            const sphere = new THREE.Mesh(new THREE.SphereGeometry(0.7 + Math.random() * 0.5, 8, 8), bushMat);
            sphere.position.set((Math.random() - 0.5) * 0.6, 0.3 + b * 0.25, (Math.random() - 0.5) * 0.6);
            bushGroup.add(sphere);
        }
        bushGroup.position.set(bx, 0, bz);
        scene.add(bushGroup);
        bushes.push(bushGroup);
    }

    const rockMat = new THREE.MeshStandardMaterial({
        map: sharedStoneTex,
        bumpMap: sharedStoneTex,
        bumpScale: 0.08,
        roughness: 0.95
    });
    const logMat = new THREE.MeshStandardMaterial({
        map: sharedWoodTex,
        bumpMap: sharedWoodTex,
        bumpScale: 0.07,
        roughness: 0.95
    });

    for (let i = 0; i < 65; i++) {
        const rx = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        const rz = (Math.random() - 0.5) * (MAP_LIMIT * 1.9);
        if (Math.hypot(rx, rz) < 6 || isInsideCabinArea(rx, rz, 2.0) || isInsideShedArea(rx, rz, 2.0)) continue;

        const rockCluster = new THREE.Group();
        const mainRock = new THREE.Mesh(
            new THREE.DodecahedronGeometry(0.38 + Math.random() * 0.68, 1),
            rockMat
        );
        mainRock.position.set(0, 0.22, 0);
        mainRock.rotation.set(Math.random(), Math.random(), Math.random());
        rockCluster.add(mainRock);

        if (i % 2 === 0) {
            const subRock = new THREE.Mesh(
                new THREE.DodecahedronGeometry(0.2 + Math.random() * 0.32, 0),
                rockMat
            );
            subRock.position.set(0.42, 0.12, 0.25);
            rockCluster.add(subRock);
        }

        rockCluster.position.set(rx, 0, rz);
        scene.add(rockCluster);
    }

    for (let i = 0; i < 26; i++) {
        const lx = (Math.random() - 0.5) * (MAP_LIMIT * 1.8);
        const lz = (Math.random() - 0.5) * (MAP_LIMIT * 1.8);
        if (Math.hypot(lx, lz) < 8 || isInsideCabinArea(lx, lz, 3.0) || isInsideShedArea(lx, lz, 2.5)) continue;

        const logGroup = new THREE.Group();
        const log = new THREE.Mesh(new THREE.CylinderGeometry(0.26, 0.32, 3.2, 8), logMat);
        log.rotation.z = Math.PI / 2;
        log.position.set(0, 0.24, 0);
        logGroup.add(log);

        const stump = new THREE.Mesh(new THREE.CylinderGeometry(0.35, 0.42, 0.65, 8), logMat);
        stump.position.set(1.85, 0.32, 0.2);
        logGroup.add(stump);

        logGroup.rotation.y = Math.random() * Math.PI;
        logGroup.position.set(lx, 0, lz);
        scene.add(logGroup);
    }
}

// --- WEAPONS ---
function loadWeapons() {
    if (!camera || !scene) return;

    if (loader && typeof loader.load === 'function') {
        loader.load(
            'blaster.glb',
            function(gltf) {
                weaponModel = gltf.scene;
                weaponModel.scale.set(0.12, 0.12, 0.12);
                weaponModel.position.set(0.2, -0.18, -0.35);
                weaponModel.rotation.y = Math.PI;
                camera.add(weaponModel);
                scene.add(camera);
            },
            undefined,
            function() {
                const blasterGroup = new THREE.Group();
                const chassisMat = new THREE.MeshStandardMaterial({ color: 0x232926, metalness: 0.75, roughness: 0.3 });
                const coreMat = new THREE.MeshBasicMaterial({ color: 0x00ff77 });

                const body = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.09, 0.28), chassisMat);
                const barrel = new THREE.Mesh(new THREE.CylinderGeometry(0.022, 0.028, 0.16, 10), chassisMat);
                barrel.rotation.x = Math.PI / 2;
                barrel.position.set(0, 0.015, -0.18);
                const sight = new THREE.Mesh(new THREE.BoxGeometry(0.03, 0.02, 0.12), coreMat);
                sight.position.set(0, 0.055, -0.02);

                blasterGroup.add(body, barrel, sight);
                blasterGroup.position.set(0.2, -0.16, -0.32);
                weaponModel = blasterGroup;
                camera.add(weaponModel);
                scene.add(camera);
            }
        );
    }

    const fistGroup = new THREE.Group();
    const skinMat = new THREE.MeshStandardMaterial({ color: 0xc48b69, roughness: 0.75 });
    const knuckle = new THREE.Mesh(new THREE.BoxGeometry(0.11, 0.11, 0.13), skinMat);
    const forearm = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.055, 0.16, 8), skinMat);
    forearm.rotation.x = Math.PI / 2;
    forearm.position.set(0, -0.01, 0.11);
    fistGroup.add(knuckle, forearm);
    fistGroup.position.set(0.2, -0.24, -0.3);
    fistGroup.visible = false;
    fistModel = fistGroup;
    camera.add(fistModel);

    grenadeHandModel = createGrenadeMesh();
    grenadeHandModel.scale.set(0.85, 0.85, 0.85);
    grenadeHandModel.position.set(0.22, -0.22, -0.35);
    grenadeHandModel.visible = false;
    camera.add(grenadeHandModel);

    bandageHandModel = createBandageMesh();
    bandageHandModel.scale.set(1.1, 1.1, 1.1);
    bandageHandModel.position.set(0.22, -0.22, -0.34);
    bandageHandModel.visible = false;
    camera.add(bandageHandModel);
}

function equipWeapon(type) {
    if (type !== 'blaster') {
        cancelShotCharge();
    }
    if (type === 'grenade' && grenadeCount <= 0) return;
    if (type === 'bandage' && bandageCount <= 0) return;
    currentWeapon = type;

    if (weaponModel) weaponModel.visible = type === 'blaster';
    if (fistModel) fistModel.visible = type === 'fists';
    if (grenadeHandModel) grenadeHandModel.visible = type === 'grenade';
    if (bandageHandModel) bandageHandModel.visible = type === 'bandage';

    if (weaponEl) {
        if (type === 'blaster') weaponEl.textContent = 'BLASTER (1)';
        else if (type === 'fists') weaponEl.textContent = 'FISTS (2)';
        else if (type === 'grenade') weaponEl.textContent = 'GRENADE (' + grenadeCount + ') [3]';
        else if (type === 'bandage') weaponEl.textContent = 'BANDAGE (' + bandageCount + ') [4]';
    }
}

function onKeyDown(event) {
    switch (event.code) {
        case 'KeyW':
            moveForward = true;
            break;
        case 'KeyS':
            moveBackward = true;
            break;
        case 'KeyA':
            moveLeft = true;
            break;
        case 'KeyD':
            moveRight = true;
            break;
        case 'KeyE':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) toggleCabinDoorByPlayer();
            break;
        case 'KeyF':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) toggleFlashlight();
            break;
        case 'KeyG':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered) tossCurrentItemToPartner();
            break;
        case 'KeyM':
            toggleMusic();
            break;
        case 'Space':
            if (controls && controls.isLocked && !isGameOver && !victoryTriggered && isGrounded) {
                verticalVelocity = JUMP_FORCE;
                isGrounded = false;
                if (moveForward) {
                    velocity.z -= JUMP_FORWARD_BOOST;
                }
            }
            break;
        case 'ShiftLeft':
        case 'ShiftRight':
            if (!staminaExhausted) shiftPressed = true;
            break;
        case 'Digit1':
            equipWeapon('blaster');
            break;
        case 'Digit2':
            equipWeapon('fists');
            break;
        case 'Digit3':
            equipWeapon('grenade');
            break;
        case 'Digit4':
            equipWeapon('bandage');
            break;
    }
}

function onKeyUp(event) {
    switch (event.code) {
        case 'KeyW':
            moveForward = false;
            break;
        case 'KeyS':
            moveBackward = false;
            break;
        case 'KeyA':
            moveLeft = false;
            break;
        case 'KeyD':
            moveRight = false;
            break;
        case 'ShiftLeft':
        case 'ShiftRight':
            shiftPressed = false;
            break;
    }
}

function updatePlayerMovement(delta) {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered) return;

    const isMoving = moveForward || moveBackward || moveLeft || moveRight;
    isRunning = isMoving && shiftPressed && !staminaExhausted && moveForward;

    if (isRunning) {
        stamina -= delta * 35;
        if (stamina <= 0) {
            stamina = 0;
            staminaExhausted = true;
        }
    } else {
        stamina += delta * 20;
        if (stamina >= maxStamina) {
            stamina = maxStamina;
            staminaExhausted = false;
        }
    }

    if (staminaBarEl) {
        staminaBarEl.style.width = (stamina / maxStamina) * 100 + '%';
    }

    const speedMultiplier = isRunning ? 2.5 : 1.0;

    velocity.x -= velocity.x * 10.0 * delta;
    velocity.z -= velocity.z * 10.0 * delta;

    direction.z = Number(moveForward) - Number(moveBackward);
    direction.x = Number(moveRight) - Number(moveLeft);
    direction.normalize();

    if (moveForward || moveBackward) velocity.z -= direction.z * 18.0 * speedMultiplier * delta;
    if (moveLeft || moveRight) velocity.x -= direction.x * 18.0 * speedMultiplier * delta;

    controls.moveRight(-velocity.x * delta);
    controls.moveForward(-velocity.z * delta);

    const playerPos = controls.getObject().position;
    const playerRadius = 0.55;

    for (const tree of trees) {
        const dx = playerPos.x - tree.position.x;
        const dz = playerPos.z - tree.position.z;
        const dist = Math.sqrt(dx * dx + dz * dz);
        const minDist = (tree.userData.hitboxRadius || 0.85) + playerRadius;

        if (dist < minDist && dist > 0.0001) {
            const overlap = minDist - dist;
            playerPos.x += (dx / dist) * overlap;
            playerPos.z += (dz / dist) * overlap;
        }
    }

    resolveWallCollisions(playerPos, playerRadius);

    if (playerPos.x < -MAP_LIMIT) playerPos.x = -MAP_LIMIT;
    if (playerPos.x > MAP_LIMIT) playerPos.x = MAP_LIMIT;
    if (playerPos.z < -MAP_LIMIT) playerPos.z = -MAP_LIMIT;
    if (playerPos.z > MAP_LIMIT) playerPos.z = MAP_LIMIT;

    verticalVelocity -= GRAVITY * delta;
    playerPos.y += verticalVelocity * delta;

    if (playerPos.y <= EYE_HEIGHT) {
        playerPos.y = EYE_HEIGHT;
        verticalVelocity = 0;
        isGrounded = true;
    }
}

function createDiggingEffect(x, z) {
    if (!scene) return null;
    const patchGroup = new THREE.Group();
    patchGroup.position.set(x, 0.02, z);

    const holeGeo = new THREE.CircleGeometry(0.95, 14);
    holeGeo.rotateX(-Math.PI / 2);
    const holeMat = new THREE.MeshStandardMaterial({ color: 0x1a0f08, roughness: 1.0 });
    const holeMesh = new THREE.Mesh(holeGeo, holeMat);
    patchGroup.add(holeMesh);

    const clods = [];
    const clodGeo = new THREE.DodecahedronGeometry(0.11, 0);
    const clodMat = new THREE.MeshStandardMaterial({ color: 0x362011, roughness: 0.95 });

    for (let i = 0; i < 14; i++) {
        const clod = new THREE.Mesh(clodGeo, clodMat);
        const ang = Math.random() * Math.PI * 2;
        const r = 0.2 + Math.random() * 0.75;
        clod.position.set(Math.cos(ang) * r, 0.05, Math.sin(ang) * r);
        const vy = 0.06 + Math.random() * 0.1;
        const vx = Math.cos(ang) * (0.02 + Math.random() * 0.04);
        const vz = Math.sin(ang) * (0.02 + Math.random() * 0.04);
        patchGroup.add(clod);
        clods.push({ mesh: clod, vx: vx, vy: vy, vz: vz });
    }

    scene.add(patchGroup);
    const patchObj = { group: patchGroup, clods: clods, age: 0, maxAge: 2.2 };
    dirtPatches.push(patchObj);
    return patchObj;
}

function updateDiggingEffects(delta) {
    if (!scene) return;
    for (let i = dirtPatches.length - 1; i >= 0; i--) {
        const p = dirtPatches[i];
        p.age += delta;

        for (const c of p.clods) {
            if (p.age < 1.35) {
                c.mesh.position.x += c.vx * 0.35;
                c.mesh.position.z += c.vz * 0.35;
                c.mesh.position.y += c.vy;
                c.vy -= 0.006;
                if (c.mesh.position.y < 0.04) {
                    c.mesh.position.y = 0.04;
                    c.vy = 0.04 + Math.random() * 0.05;
                }
                c.mesh.rotation.x += 0.12;
                c.mesh.rotation.z += 0.1;
            } else {
                c.mesh.position.y = THREE.MathUtils.lerp(c.mesh.position.y, 0.02, delta * 4);
            }
        }

        if (p.age >= p.maxAge) {
            scene.remove(p.group);
            dirtPatches.splice(i, 1);
        }
    }
}

function updateEmergingZombies(delta) {
    if (!scene) return;
    for (let i = emergingZombies.length - 1; i >= 0; i--) {
        const ez = emergingZombies[i];
        if (isGameOver || victoryTriggered || playerHealth <= 0) {
            scene.remove(ez.mesh);
            emergingZombies.splice(i, 1);
            continue;
        }

        ez.elapsed += delta;
        ez.mesh.position.y = 0;
        const p = Math.min(1, ez.elapsed / ez.duration);
        ez.mesh.scale.setScalar(0.65 + 0.35 * p);
        updateZombieMoveAnim(ez.mesh.userData, true, delta);

        if (ez.elapsed >= ez.duration) {
            ez.mesh.position.y = 0;
            ez.mesh.scale.setScalar(1.0);
            zombies.push(ez.mesh);
            emergingZombies.splice(i, 1);
        }
    }
}

function isSpawnSpotClear(x, z, minRadius) {
    const r = typeof minRadius === 'number' ? minRadius : 1.5;
    if (Math.abs(x) > MAP_LIMIT - 2 || Math.abs(z) > MAP_LIMIT - 2) return false;
    if (isInsideCabinArea(x, z, 2.6) || isInsideShedArea(x, z, 2.6)) return false;

    for (let i = 0; i < trees.length; i++) {
        const t = trees[i];
        const hitR = (t.userData && t.userData.hitboxRadius) || 0.9;
        if (Math.hypot(x - t.position.x, z - t.position.z) < hitR + r) {
            return false;
        }
    }

    const allColliders = cabinDoorColliders.length > 0 ? wallColliders.concat(cabinDoorColliders) : wallColliders;
    for (let j = 0; j < allColliders.length; j++) {
        const w = allColliders[j];
        if (x > w.minX - r && x < w.maxX + r && z > w.minZ - r && z < w.maxZ + r) {
            return false;
        }
    }

    return true;
}

function spawnZombieWave() {
    if (isGameOver || victoryTriggered || playerHealth <= 0 || !controls || !controls.isLocked) return;
    if (bossSpawned && !bossDefeated) return;

    const phaseCfg = PHASE_CONFIG[currentPhase];
    const count = bossDefeated ? 1 : (phaseCfg && phaseCfg.count) || 1;
    for (let i = 0; i < count; i++) {
        spawnSingleZombie();
    }
}

function spawnSingleZombie() {
    if (isGameOver || victoryTriggered || playerHealth <= 0 || !controls || !controls.isLocked || !scene) return;
    if (bossSpawned && !bossDefeated) return;
    if (zombies.length + emergingZombies.length >= 24) return;

    const nearest = findNearestTargetForPoint(0, 0, true);
    const playerPos = nearest ? nearest.target.pos : controls.getObject().position;

    let spawnX = 0;
    let spawnZ = 0;
    let validSpawn = false;

    for (let attempt = 0; attempt < 35; attempt++) {
        const angle = Math.random() * Math.PI * 2;
        const dist = 12 + Math.random() * 18;
        const candidateX = playerPos.x + Math.sin(angle) * dist;
        const candidateZ = playerPos.z + Math.cos(angle) * dist;

        if (isSpawnSpotClear(candidateX, candidateZ, 1.5)) {
            spawnX = candidateX;
            spawnZ = candidateZ;
            validSpawn = true;
            break;
        }
    }

    if (!validSpawn) {
        for (let rStep = 6; rStep <= 24; rStep += 3) {
            for (let aStep = 0; aStep < 8; aStep++) {
                const ang = (aStep / 8) * Math.PI * 2;
                const fx = Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, playerPos.x + Math.cos(ang) * rStep));
                const fz = Math.max(-MAP_LIMIT + 3, Math.min(MAP_LIMIT - 3, playerPos.z + Math.sin(ang) * rStep));
                if (isSpawnSpotClear(fx, fz, 1.2)) {
                    spawnX = fx;
                    spawnZ = fz;
                    validSpawn = true;
                    break;
                }
            }
            if (validSpawn) break;
        }
    }

    if (!validSpawn) {
        spawnX = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, playerPos.x + 8));
        spawnZ = Math.max(-MAP_LIMIT + 4, Math.min(MAP_LIMIT - 4, playerPos.z + 8));
    }

    showTopSpawnAlert(spawnX, spawnZ);
    createDiggingEffect(spawnX, spawnZ);

    const limbGroup = buildZombieCharacterGroup(1.0);
    const zombieBehavior = {
        hp: 3,
        lastAttackTime: 0,
        mixer: null,
        walkAction: null,
        limbGroup: limbGroup,
        zigzagPhase: Math.random() * Math.PI * 2,
        zigzagFreq: 2.0 + Math.random() * 2.0,
        zigzagAmp: 0.35 + Math.random() * 0.4,
        dodgeTimer: 1 + Math.random() * 2,
        dodgeDir: Math.random() > 0.5 ? 1 : -1,
        wanderAngle: Math.random() * Math.PI * 2,
        wanderTimer: 0.5 + Math.random() * 1.2
    };

    let spawnedMeshReady = false;

    const placeZombieOnSurface = function(meshObj) {
        if (spawnedMeshReady || isGameOver || victoryTriggered || playerHealth <= 0 || !scene) return;
        spawnedMeshReady = true;
        meshObj.position.set(spawnX, 0, spawnZ);
        meshObj.userData = zombieBehavior;
        scene.add(meshObj);
        emergingZombies.push({ mesh: meshObj, elapsed: 0, duration: 0.25 });
    };

    acquireZombieGltf(function(gltf) {
        if (spawnedMeshReady || isGameOver || victoryTriggered || playerHealth <= 0 || !scene) return;
        if (gltf && gltf.scene) {
            const skeletonZombie = gltf.scene.clone(true);
            groundModelToFloor(skeletonZombie, 1.85);
            zombieBehavior.limbGroup = null;
            bindZombieMovementAnimation(skeletonZombie, gltf, zombieBehavior);
            placeZombieOnSurface(skeletonZombie);
        } else {
            placeZombieOnSurface(limbGroup);
        }
    });

    setTimeout(function() {
        if (!spawnedMeshReady && !isGameOver && !victoryTriggered && playerHealth > 0 && scene) {
            placeZombieOnSurface(limbGroup);
        }
    }, 650);
}

function createFallbackZombie(x, z, behaviorData, existingLimbGroup) {
    if (!scene) return;
    const group = existingLimbGroup || buildZombieCharacterGroup(1.0);
    group.position.set(x, 0, z);
    group.userData = behaviorData;
    scene.add(group);
    emergingZombies.push({ mesh: group, elapsed: 0, duration: 0.25 });
}

function createBloodSplatter(pos) {
    if (!scene) return;
    const particleCount = 12;
    const pGeo = new THREE.SphereGeometry(0.05, 6, 6);
    const pMat = new THREE.MeshBasicMaterial({ color: 0xcc0000 });

    for (let i = 0; i < particleCount; i++) {
        const p = new THREE.Mesh(pGeo, pMat);
        p.position.copy(pos);
        p.position.y += 1;
        scene.add(p);

        const vel = new THREE.Vector3(
            (Math.random() - 0.5) * 0.3,
            Math.random() * 0.2 + 0.1,
            (Math.random() - 0.5) * 0.3
        );
        bloodParticles.push({ mesh: p, velocity: vel, life: 30 });
    }
}

// --- CROSSHAIR RAYCAST AIM, 4s CHARGE (5 DMG) & LONG FAST BEAM ---
function computeChargedDamage(chargeSeconds) {
    const ratio = Math.max(0, Math.min(1, chargeSeconds / MAX_CHARGE_TIME));
    return Math.max(
        MIN_BEAM_DAMAGE,
        Math.min(MAX_BEAM_DAMAGE, Math.round(MIN_BEAM_DAMAGE + ratio * (MAX_BEAM_DAMAGE - MIN_BEAM_DAMAGE)))
    );
}

function cancelShotCharge() {
    isChargingShot = false;
    shotChargeTime = 0;
    if (chargeHudEl) chargeHudEl.classList.add('hidden');
    if (chargeBarEl) chargeBarEl.style.width = '0%';
    if (crosshairEl) {
        crosshairEl.classList.remove('charging', 'max-charged');
        crosshairEl.style.transform = 'translate(-50%, -50%) scale(1)';
    }
}

function updateShotCharge(delta) {
    if (!isChargingShot) return;
    if (isInMenu || isGameOver || victoryTriggered || playerHealth <= 0 || !controls || !controls.isLocked || currentWeapon !== 'blaster') {
        cancelShotCharge();
        return;
    }

    shotChargeTime = Math.min(MAX_CHARGE_TIME, shotChargeTime + delta);
    const ratio = shotChargeTime / MAX_CHARGE_TIME;
    const dmg = computeChargedDamage(shotChargeTime);

    if (chargeHudEl) chargeHudEl.classList.remove('hidden');
    if (chargeDmgValueEl) chargeDmgValueEl.textContent = String(dmg);
    if (chargePercentEl) chargePercentEl.textContent = Math.round(ratio * 100) + '%';
    if (chargeBarEl) chargeBarEl.style.width = (ratio * 100) + '%';

    if (crosshairEl) {
        const scale = 1 + ratio * 0.55;
        crosshairEl.style.transform = 'translate(-50%, -50%) scale(' + scale.toFixed(2) + ')';
        crosshairEl.classList.toggle('charging', ratio > 0 && ratio < 1);
        crosshairEl.classList.toggle('max-charged', ratio >= 1);
    }

    if (weaponModel) {
        weaponModel.scale.setScalar(0.12 + ratio * 0.03);
    }
}

function getCrosshairAimPoint(maxDist) {
    const distanceCap = typeof maxDist === 'number' ? maxDist : 110;
    camera.updateMatrixWorld();
    shotRaycaster.setFromCamera(new THREE.Vector2(0, 0), camera);

    const origin = shotRaycaster.ray.origin.clone();
    const dir = shotRaycaster.ray.direction.clone().normalize();
    let bestDist = distanceCap;
    let hitBoss = false;
    let hitZombie = null;
    let hitPoint = origin.clone().addScaledVector(dir, bestDist);

    const allColliders = cabinDoorColliders.length > 0 ? wallColliders.concat(cabinDoorColliders) : wallColliders;
    for (const w of allColliders) {
        const box = new THREE.Box3(
            new THREE.Vector3(w.minX, 0, w.minZ),
            new THREE.Vector3(w.maxX, 3.8, w.maxZ)
        );
        const pt = new THREE.Vector3();
        if (shotRaycaster.ray.intersectBox(box, pt)) {
            const d = origin.distanceTo(pt);
            if (d < bestDist) {
                bestDist = d;
                hitPoint = pt.clone();
                hitBoss = false;
                hitZombie = null;
            }
        }
    }

    if (bossMesh && !bossState.dying) {
        const bossCenter = bossMesh.position.clone().add(new THREE.Vector3(0, 2.2, 0));
        const bossSphere = new THREE.Sphere(bossCenter, 2.35);
        const pt = new THREE.Vector3();
        if (shotRaycaster.ray.intersectSphere(bossSphere, pt)) {
            const d = origin.distanceTo(pt);
            if (d < bestDist) {
                bestDist = d;
                hitPoint = pt.clone();
                hitBoss = true;
                hitZombie = null;
            }
        }
    }

    for (let i = 0; i < zombies.length; i++) {
        const z = zombies[i];
        const zCenter = z.position.clone().add(new THREE.Vector3(0, 1.05, 0));
        const zSphere = new THREE.Sphere(zCenter, 1.35);
        const pt = new THREE.Vector3();
        if (shotRaycaster.ray.intersectSphere(zSphere, pt)) {
            const d = origin.distanceTo(pt);
            if (d < bestDist) {
                bestDist = d;
                hitPoint = pt.clone();
                hitBoss = false;
                hitZombie = z;
            }
        }
    }

    return {
        point: hitPoint,
        distance: bestDist,
        hitBoss: hitBoss,
        hitZombie: hitZombie
    };
}

function getWeaponMuzzleWorldPosition(fallbackTargetPoint) {
    if (weaponModel) {
        const muzzleLocal = new THREE.Vector3(0, 0.015, -0.26);
        const worldPos = muzzleLocal.applyMatrix4(weaponModel.matrixWorld);
        if (Number.isFinite(worldPos.x) && Number.isFinite(worldPos.y) && Number.isFinite(worldPos.z)) {
            return worldPos;
        }
    }
    const camPos = camera.position.clone();
    const forward = new THREE.Vector3();
    camera.getWorldDirection(forward);
    camPos.addScaledVector(forward, 0.8);
    camPos.y -= 0.14;
    return fallbackTargetPoint ? camPos : camPos;
}

function spawnFastLongBeam(startPos, endPos, chargeRatio) {
    if (!scene) return;
    const fullVec = new THREE.Vector3().subVectors(endPos, startPos);
    const totalLen = Math.max(0.5, fullVec.length());
    const dir = fullVec.clone().normalize();

    const beamColor = chargeRatio >= 0.99 ? 0xff1e42 : (chargeRatio > 0.25 ? 0xfacc15 : 0x00ff77);
    const radius = 0.025 + chargeRatio * 0.095;
    const visualLength = Math.min(totalLen, 18 + chargeRatio * 24);

    const beamGeo = new THREE.CylinderGeometry(radius, radius * 1.15, visualLength, 8);
    beamGeo.rotateX(Math.PI / 2);
    const beamMat = new THREE.MeshBasicMaterial({
        color: beamColor,
        transparent: true,
        opacity: 0.95
    });

    const beamMesh = new THREE.Mesh(beamGeo, beamMat);
    const initialHead = startPos.clone().addScaledVector(dir, Math.min(totalLen, visualLength * 0.5));
    beamMesh.position.copy(initialHead);
    beamMesh.lookAt(endPos);

    scene.add(beamMesh);
    beamEffects.push({
        mesh: beamMesh,
        mat: beamMat,
        start: startPos.clone(),
        end: endPos.clone(),
        dir: dir,
        totalLen: totalLen,
        visualLength: visualLength,
        travelDist: visualLength * 0.5,
        speed: 145 + chargeRatio * 75,
        life: 0.22 + chargeRatio * 0.14,
        maxLife: 0.22 + chargeRatio * 0.14
    });
}

function updateBeamEffects(delta) {
    if (!scene) return;
    for (let i = beamEffects.length - 1; i >= 0; i--) {
        const b = beamEffects[i];
        b.life -= delta;
        b.travelDist = Math.min(b.totalLen, b.travelDist + b.speed * delta);

        const currentCenter = b.start.clone().addScaledVector(b.dir, Math.min(b.totalLen, b.travelDist));
        b.mesh.position.copy(currentCenter);
        b.mat.opacity = Math.max(0, b.life / b.maxLife);

        if (b.life <= 0) {
            scene.remove(b.mesh);
            b.mesh.geometry.dispose();
            b.mat.dispose();
            beamEffects.splice(i, 1);
        }
    }
}

function fireChargedBlaster(chargeSeconds) {
    const currentTime = Date.now();
    if (currentTime - lastShootTime < BLASTER_COOLDOWN) return;
    lastShootTime = currentTime;

    const ratio = Math.max(0, Math.min(1, chargeSeconds / MAX_CHARGE_TIME));
    const damage = computeChargedDamage(chargeSeconds);

    playSound(ratio >= 0.65 ? 'charged_laser' : 'laser');

    if (weaponModel) {
        isAnimating = true;
        weaponModel.position.z += 0.06 + ratio * 0.05;
        setTimeout(function() {
            if (weaponModel) weaponModel.position.z -= 0.06 + ratio * 0.05;
            if (weaponModel) weaponModel.scale.setScalar(0.12);
            isAnimating = false;
        }, 110);
    }

    const aim = getCrosshairAimPoint(110);
    const muzzlePos = getWeaponMuzzleWorldPosition(aim.point);
    spawnFastLongBeam(muzzlePos, aim.point, ratio);

    if (aim.hitBoss && bossMesh && !bossState.dying) {
        playSound('hit');
        damageBoss(damage);
    } else if (aim.hitZombie) {
        const z = aim.hitZombie;
        const zIndex = zombies.indexOf(z);
        if (zIndex !== -1) {
            z.userData.hp -= damage;
            playSound('hit');
            createBloodSplatter(z.position);
            if (z.userData.hp <= 0) {
                scene.remove(z);
                zombies.splice(zIndex, 1);
                kills++;
                if (killsEl) killsEl.textContent = kills;
            }
        }
    }
}

function onMouseDownAction(e) {
    if (e.button !== 0) return;
    if (!controls || !controls.isLocked || isInMenu || isGameOver || victoryTriggered || playerHealth <= 0 || !camera || !scene) {
        return;
    }

    if (currentWeapon === 'blaster') {
        isChargingShot = true;
        shotChargeTime = 0;
        updateShotCharge(0);
        return;
    }

    performAction();
}

function onMouseUpAction(e) {
    if (e.button !== 0) return;
    if (!isChargingShot) return;

    const heldTime = shotChargeTime;
    cancelShotCharge();

    if (controls && controls.isLocked && !isInMenu && !isGameOver && !victoryTriggered && playerHealth > 0 && currentWeapon === 'blaster') {
        fireChargedBlaster(heldTime);
    }
}

function performAction() {
    if (!controls || !controls.isLocked || isGameOver || victoryTriggered || playerHealth <= 0 || isAnimating || !camera || !scene) {
        return;
    }

    const currentTime = Date.now();

    if (currentWeapon === 'bandage') {
        if (currentTime - lastShootTime < BANDAGE_COOLDOWN) return;
        lastShootTime = currentTime;
        useBandageHeal();
        return;
    }

    if (currentWeapon === 'grenade') {
        throwGrenade();
        return;
    }

    if (currentWeapon === 'blaster') {
        fireChargedBlaster(0);
    } else if (currentWeapon === 'fists') {
        if (currentTime - lastShootTime < FIST_COOLDOWN) return;
        lastShootTime = currentTime;
        playSound('punch');

        if (fistModel) {
            isAnimating = true;
            fistModel.position.z -= 0.2;
            setTimeout(function() {
                if (fistModel) fistModel.position.z += 0.2;
                isAnimating = false;
            }, 120);
        }

        const playerPos = controls.getObject().position;

        if (bossMesh && !bossState.dying && bossMesh.position.distanceTo(playerPos) < 4.5) {
            playSound('hit');
            damageBoss(1);
        }

        for (let index = zombies.length - 1; index >= 0; index--) {
            const z = zombies[index];
            const dist = z.position.distanceTo(playerPos);
            if (dist < 3.5) {
                z.userData.hp--;
                playSound('hit');
                createBloodSplatter(z.position);
                if (z.userData.hp <= 0) {
                    scene.remove(z);
                    zombies.splice(index, 1);
                    kills++;
                    if (killsEl) killsEl.textContent = kills;
                }
            }
        }
    }
}

function animate() {
    requestAnimationFrame(animate);

    if (!clock || !renderer || !scene || !camera) return;

    const delta = Math.min(clock.getDelta(), 0.1);

    for (const c of clouds) {
        c.mesh.position.x += c.speed * delta;
        if (c.mesh.position.x > 250) c.mesh.position.x = -250;
    }

    updateWindGrass();
    updateFallingLeaves(delta);
    updateWindSound();
    updateCabinDoor(delta);
    updateShedSafeZone(delta);
    updateWorldPickups(delta);
    updateRemotePlayers(delta);
    updateShotCharge(delta);
    updateBeamEffects(delta);

    if (isFlashlightOn && flashlight) {
        const flicker = Math.sin(gameTime * 19) * 0.18;
        flashlight.intensity = 4.8 + flicker;
        if (flashlightSpotSpotLight) {
            flashlightSpotSpotLight.intensity = 2.4 + flicker * 0.5;
        }
        if (flashlightBeamMesh) {
            flashlightBeamMesh.material.opacity = 0.062 + Math.sin(gameTime * 11) * 0.012;
        }
    }

    if (controls && controls.isLocked && !isGameOver && !victoryTriggered && playerHealth > 0) {
        gameTime += delta;
        const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
        const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
        if (timerEl) timerEl.textContent = mins + ':' + secs;

        if (!bossSpawned && !bossDefeated) {
            const expectedPhase = Math.min(MAX_PHASES, Math.floor(gameTime / PHASE_DURATION) + 1);
            if (expectedPhase > currentPhase) {
                triggerPhase(expectedPhase);
            }

            if (gameTime >= BOSS_SPAWN_TIME) {
                spawnGiantBoss();
            } else if (currentPhase > 0) {
                const phaseCfg = PHASE_CONFIG[currentPhase];
                const interval = (phaseCfg && phaseCfg.interval) || 4.0;
                spawnTimer += delta;
                if (spawnTimer >= interval) {
                    spawnTimer = 0;
                    spawnZombieWave();
                }
            }
        } else if (bossDefeated && !victoryTriggered) {
            spawnTimer += delta;
            if (spawnTimer >= 7.5 && zombies.length + emergingZombies.length < 6) {
                spawnTimer = 0;
                spawnSingleZombie();
            }
        }
    }

    updateGrenadePickup(delta);
    updateThrownGrenades(delta);
    updateDiggingEffects(delta);
    updateEmergingZombies(delta);
    updatePlayerMovement(delta);
    updateBossAndEscape(delta);

    for (let i = bullets.length - 1; i >= 0; i--) {
        const b = bullets[i];
        b.mesh.position.add(b.velocity);
        b.life--;

        let hit = false;
        if (bossMesh && !bossState.dying) {
            const bossCenter = bossMesh.position.clone().add(new THREE.Vector3(0, 2.2, 0));
            if (b.mesh.position.distanceTo(bossCenter) < 2.35) {
                damageBoss(1);
                hit = true;
            }
        }

        if (!hit) {
            for (let j = zombies.length - 1; j >= 0; j--) {
                const z = zombies[j];
                const zCenter = z.position.clone().add(new THREE.Vector3(0, 1.0, 0));
                if (b.mesh.position.distanceTo(zCenter) < 1.25) {
                    z.userData.hp--;
                    playSound('hit');
                    createBloodSplatter(z.position);
                    hit = true;
                    if (z.userData.hp <= 0) {
                        scene.remove(z);
                        zombies.splice(j, 1);
                        kills++;
                        if (killsEl) killsEl.textContent = kills;
                    }
                    break;
                }
            }
        }

        if (hit || b.life <= 0) {
            scene.remove(b.mesh);
            bullets.splice(i, 1);
        }
    }

    let anyZombieBreachingCabinDoor = false;
    const playerPos = controls ? controls.getObject().position : new THREE.Vector3(0, EYE_HEIGHT, 12);

    for (let i = zombies.length - 1; i >= 0; i--) {
        const z = zombies[i];
        z.position.y = 0;

        if (isGameOver || victoryTriggered || playerHealth <= 0) {
            updateZombieMoveAnim(z.userData, false, delta);
            continue;
        }

        const nearestTarget = findNearestTargetForPoint(z.position.x, z.position.z, false);
        if (!nearestTarget) {
            updateZombieMoveAnim(z.userData, false, delta);
            continue;
        }

        const targetPos = nearestTarget.target.pos;
        const dist = nearestTarget.distance;

        z.userData.zigzagPhase += z.userData.zigzagFreq * delta;
        z.userData.dodgeTimer -= delta;
        if (z.userData.dodgeTimer <= 0) {
            z.userData.dodgeTimer = 0.8 + Math.random() * 1.4;
            z.userData.dodgeDir *= -1;
        }

        const targetInCabin = isInsideCabinArea(targetPos.x, targetPos.z, -0.2);
        const zombieInCabin = isInsideCabinArea(z.position.x, z.position.z, -0.2);
        const shouldBreachCabinDoor =
            targetInCabin && !zombieInCabin && !cabinDoorIsOpen && !cabinDoorBroken;

        let moveTargetX = targetPos.x;
        let moveTargetZ = targetPos.z;

        if (shouldBreachCabinDoor) {
            moveTargetX = cabinDoorPos.x;
            moveTargetZ = cabinDoorPos.z + 0.65;
        }

        const dx = moveTargetX - z.position.x;
        const dz = moveTargetZ - z.position.z;
        const moveDist = Math.hypot(dx, dz);
        const dir = new THREE.Vector3(dx, 0, dz);
        if (dir.lengthSq() > 0.0001) dir.normalize();

        const perp = new THREE.Vector3(-dir.z, 0, dir.x);
        const zigzagOffset = Math.sin(z.userData.zigzagPhase) * z.userData.zigzagAmp;
        const dodgeOffset = z.userData.dodgeDir * 0.22;

        const moveDir = new THREE.Vector3()
            .addScaledVector(dir, 1.0)
            .addScaledVector(perp, zigzagOffset + dodgeOffset);
        if (moveDir.lengthSq() > 0.0001) moveDir.normalize();

        const speed = 2.75 + Math.min(1.6, currentPhase * 0.28);
        const distToDoor = Math.hypot(z.position.x - cabinDoorPos.x, z.position.z - (cabinDoorPos.z + 0.65));

        if (shouldBreachCabinDoor && distToDoor < 1.65) {
            anyZombieBreachingCabinDoor = true;
            updateZombieMoveAnim(z.userData, false, delta);
        } else if (moveDist > 1.2) {
            z.position.addScaledVector(moveDir, speed * delta);
            resolveWallCollisions(z.position, 0.55);
            updateZombieMoveAnim(z.userData, true, delta);
        } else {
            updateZombieMoveAnim(z.userData, false, delta);
        }

        z.lookAt(moveTargetX, 0, moveTargetZ);

        if (nearestTarget.target.isLocal && dist < 1.65) {
            const now = Date.now();
            if (now - z.userData.lastAttackTime > 1000) {
                z.userData.lastAttackTime = now;
                playerHealth = Math.max(0, playerHealth - 1);
                if (healthEl) healthEl.textContent = playerHealth + '/5';

                document.body.style.backgroundColor = '#550000';
                setTimeout(function() {
                    document.body.style.backgroundColor = '#010302';
                }, 100);

                if (playerHealth <= 0) {
                    gameOver();
                }
            }
        }
    }

    if (anyZombieBreachingCabinDoor && !cabinDoorBroken && !cabinDoorIsOpen) {
        cabinDoorBreachTimer += delta;
        if (cabinDoorBreachTimer >= CABIN_DOOR_BREAK_TIME) {
            cabinDoorBroken = true;
            cabinDoorIsOpen = true;
            cabinDoorBreachTimer = 0;
            playSound('explosion');
            showBannerAlert(
                'DOOR BROKEN',
                'CABIN DOOR BREACHED!',
                'Zombies broke through the door!'
            );
        }
    } else if (!anyZombieBreachingCabinDoor) {
        cabinDoorBreachTimer = Math.max(0, cabinDoorBreachTimer - delta * 1.5);
    }

    for (let i = bloodParticles.length - 1; i >= 0; i--) {
        const p = bloodParticles[i];
        p.mesh.position.add(p.velocity);
        p.velocity.y -= 0.01;
        p.life--;
        if (p.life <= 0) {
            scene.remove(p.mesh);
            bloodParticles.splice(i, 1);
        }
    }

    if (flashlightTarget && camera) {
        camera.updateMatrixWorld();
    }

    if (playerPos) {
        // Keep world in darkness outside flashlight / safe lamps
    }

    renderer.render(scene, camera);
}

function gameOver() {
    if (isGameOver) return;
    isGameOver = true;
    cancelShotCharge();
    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');

    if (controls) controls.unlock();
    saveScore();
    updateLeaderboards();

    if (finalScoreEl) finalScoreEl.textContent = kills;
    const mins = String(Math.floor(gameTime / 60)).padStart(2, '0');
    const secs = String(Math.floor(gameTime % 60)).padStart(2, '0');
    if (finalTimeEl) finalTimeEl.textContent = mins + ':' + secs;
    if (uiEl) uiEl.classList.add('hidden');
    if (gameOverEl) gameOverEl.classList.remove('hidden');

    let countdown = 3;
    if (redirectTimerEl) redirectTimerEl.textContent = countdown;
    if (redirectInterval) clearInterval(redirectInterval);
    redirectInterval = setInterval(function() {
        countdown--;
        if (redirectTimerEl) redirectTimerEl.textContent = countdown;
        if (countdown <= 0) {
            clearInterval(redirectInterval);
            redirectInterval = null;
            returnToMainMenu();
        }
    }, 1000);
}

function returnToMainMenu() {
    if (redirectInterval) {
        clearInterval(redirectInterval);
        redirectInterval = null;
    }
    if (winRedirectInterval) {
        clearInterval(winRedirectInterval);
        winRedirectInterval = null;
    }
    if (gameOverEl) gameOverEl.classList.add('hidden');
    if (victoryScreenEl) victoryScreenEl.classList.add('hidden');
    resetGameState();
    openMainMenu();
}

function resetGameState() {
    isGameOver = false;
    victoryTriggered = false;
    cancelShotCharge();
    playerHealth = 5;
    kills = 0;
    gameTime = 0;
    currentPhase = 0;
    spawnTimer = 0;
    stamina = maxStamina;
    staminaExhausted = false;
    verticalVelocity = 0;
    isGrounded = true;
    shedHealAccumulator = 0;
    wasPlayerInShed = false;

    cabinDoorIsOpen = false;
    cabinDoorBroken = false;
    cabinDoorBreachTimer = 0;
    cabinDoorTargetAngle = cabinDoorClosedAngle;
    if (cabinDoorGroup) {
        cabinDoorGroup.rotation.set(0, cabinDoorClosedAngle, 0);
        cabinDoorGroup.position.y = 1.475;
    }

    bossSpawned = false;
    bossDefeated = false;
    if (bossMesh && scene) {
        scene.remove(bossMesh);
        bossMesh = null;
    }
    setBossWalkAnimationPaused(false);
    bossState = {
        hp: BOSS_MAX_HP,
        hitsTaken: 0,
        enraged: false,
        attackTimer: 5.0,
        nextAttackIndex: 0,
        summonTimer: 7.0,
        dying: false,
        deathTimer: 0,
        jumping: false,
        jumpTimer: 0,
        crouching: false,
        crouchTimer: 0,
        jumpStart: new THREE.Vector3(),
        jumpTarget: new THREE.Vector3(),
        jumpHeight: 6.5,
        lastTouchTime: 0,
        mixer: null,
        walkAction: null,
        attackAction: null,
        limbGroup: null,
        hitFlash: 0
    };

    if (bossHudEl) bossHudEl.classList.add('hidden');
    if (escapePromptEl) escapePromptEl.classList.add('hidden');

    if (keyPickupMesh && scene) {
        scene.remove(keyPickupMesh);
        keyPickupMesh = null;
    }
    hasExitKey = false;
    doorOpeningStarted = false;
    doorOpenTimer = 0;
    doorOpened = false;
    if (exitDoorLeaf) {
        exitDoorLeaf.rotation.y = 0;
    }
    if (exitDoorGroup && exitDoorGroup.userData && exitDoorGroup.userData.lockGlow) {
        exitDoorGroup.userData.lockGlow.material.color.setHex(0xff1e42);
    }
    if (keyStatusEl) keyStatusEl.textContent = 'NO';

    for (const r of thrownRocks) {
        if (r.mesh && scene) scene.remove(r.mesh);
    }
    thrownRocks = [];

    for (const wz of warningZones) {
        if (wz.mesh && scene) scene.remove(wz.mesh);
    }
    warningZones = [];

    for (const sp of shardParticles) {
        if (sp.mesh && scene) scene.remove(sp.mesh);
    }
    shardParticles = [];

    grenadeCount = 0;
    grenadeRespawnTimer = 0;
    for (const g of thrownGrenades) {
        if (g.mesh && scene) scene.remove(g.mesh);
    }
    thrownGrenades = [];
    for (const ep of explosionParticles) {
        if (ep.mesh && scene) scene.remove(ep.mesh);
    }
    explosionParticles = [];
    spawnGrenadePickup();

    bandageCount = 1;
    bandageSpawnTimer = 0;
    for (const bp of bandagePickups) {
        if (bp.mesh && scene) scene.remove(bp.mesh);
    }
    bandagePickups = [];
    spawnInitialBandages();

    if (grenadeCountEl) grenadeCountEl.textContent = grenadeCount;
    if (bandageCountEl) bandageCountEl.textContent = bandageCount;

    isFlashlightOn = false;
    if (flashlight) flashlight.intensity = 0;
    if (flashlightSpotSpotLight) flashlightSpotSpotLight.intensity = 0;
    if (flashlightBeamMesh) flashlightBeamMesh.visible = false;
    if (flashlightStatusEl) flashlightStatusEl.textContent = 'OFF';

    if (healthEl) healthEl.textContent = playerHealth + '/5';
    if (killsEl) killsEl.textContent = kills;
    if (timerEl) timerEl.textContent = '00:00';
    if (phaseIndicatorEl) phaseIndicatorEl.textContent = '0 / ' + MAX_PHASES;
    if (staminaBarEl) staminaBarEl.style.width = '100%';

    if (controls) {
        controls.getObject().position.set(0, EYE_HEIGHT, 12);
    }
    if (velocity) velocity.set(0, 0, 0);
    equipWeapon('blaster');

    for (const z of zombies) {
        if (scene) scene.remove(z);
    }
    zombies = [];

    for (const ez of emergingZombies) {
        if (ez.mesh && scene) scene.remove(ez.mesh);
    }
    emergingZombies = [];

    for (const p of dirtPatches) {
        if (p.group && scene) scene.remove(p.group);
    }
    dirtPatches = [];
}

function saveScore() {
    if (kills === 0 && gameTime < 1) return;
    let scores = [];
    try {
        scores = JSON.parse(localStorage.getItem('zombieSurvivalScores')) || [];
    } catch (e) {
        scores = [];
    }
    scores.push({
        kills: kills,
        time: Math.floor(gameTime),
        date: new Date().toLocaleDateString()
    });
    scores.sort(function(a, b) {
        return b.kills - a.kills || b.time - a.time;
    });
    scores = scores.slice(0, 5);
    try {
        localStorage.setItem('zombieSurvivalScores', JSON.stringify(scores));
    } catch (e) {
        // Ignore storage errors
    }
}

function updateLeaderboards() {
    let scores = [];
    try {
        scores = JSON.parse(localStorage.getItem('zombieSurvivalScores')) || [];
    } catch (e) {
        scores = [];
    }
    const html =
        scores.length === 0 ?
        '<li>No records yet</li>' :
        scores
        .map(function(s, idx) {
            const m = String(Math.floor(s.time / 60)).padStart(2, '0');
            const sec = String(s.time % 60).padStart(2, '0');
            return (
                '<li><span>#' +
                (idx + 1) +
                ' ' +
                s.kills +
                ' kills</span><span>' +
                m +
                ':' +
                sec +
                '</span></li>'
            );
        })
        .join('');

    if (highScoresList) highScoresList.innerHTML = html;
    if (gameOverScores) gameOverScores.innerHTML = html;
}

function onWindowResize() {
    if (!camera || !renderer) return;
    camera.aspect = window.innerWidth / window.innerHeight;
    camera.updateProjectionMatrix();
    renderer.setSize(window.innerWidth, window.innerHeight);

    const bloodCanvas = document.getElementById('blood-splatter-overlay');
    if (bloodCanvas) {
        bloodCanvas.width = window.innerWidth;
        bloodCanvas.height = window.innerHeight;
    }
}

window.addEventListener('DOMContentLoaded', init);