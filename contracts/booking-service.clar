;; =============================================================================
;; STUDY ROOM BOOKING SYSTEM
;; =============================================================================
;; A comprehensive shared space reservation system for students and coworkers
;; Features: Time slot booking, equipment requests, usage analytics
;; Version: 1.0.0
;; =============================================================================

;; =============================================================================
;; CONSTANTS
;; =============================================================================

;; Error codes
(define-constant ERR-NOT-AUTHORIZED (err u100))
(define-constant ERR-ROOM-NOT-FOUND (err u101))
(define-constant ERR-INVALID-TIME-SLOT (err u102))
(define-constant ERR-SLOT-ALREADY-BOOKED (err u103))
(define-constant ERR-BOOKING-NOT-FOUND (err u104))
(define-constant ERR-CANNOT-CANCEL (err u105))
(define-constant ERR-INVALID-DURATION (err u106))
(define-constant ERR-EQUIPMENT-NOT-AVAILABLE (err u107))
(define-constant ERR-MAX-BOOKINGS-EXCEEDED (err u108))
(define-constant ERR-BOOKING-TOO-FAR_AHEAD (err u109))

;; System constants
(define-constant CONTRACT-OWNER tx-sender)
(define-constant MAX-BOOKINGS-PER-USER u10)
(define-constant MAX-ADVANCE-BOOKING-DAYS u30)
(define-constant MIN-BOOKING-DURATION u1) ;; 1 hour minimum
(define-constant MAX-BOOKING-DURATION u8) ;; 8 hours maximum
(define-constant BLOCKS-PER-HOUR u144) ;; Approximately 144 blocks per hour
(define-constant BLOCKS-PER-DAY u3456) ;; Approximately 3456 blocks per day

;; =============================================================================
;; DATA STRUCTURES
;; =============================================================================

;; Room definition
(define-map rooms
  { room-id: uint }
  {
    name: (string-ascii 50),
    capacity: uint,
    equipment: (list 10 (string-ascii 30)),
    active: bool,
    hourly-rate: uint ;; In microSTX
  }
)

;; Booking record
(define-map bookings
  { booking-id: uint }
  {
    room-id: uint,
    user: principal,
    start-block: uint,
    end-block: uint,
    equipment-requested: (list 5 (string-ascii 30)),
    status: (string-ascii 20), ;; "active", "completed", "cancelled"
    created-at: uint,
    total-cost: uint
  }
)

;; User statistics
(define-map user-stats
  { user: principal }
  {
    total-bookings: uint,
    total-hours: uint,
    total-spent: uint,
    active-bookings: uint,
    last-booking: uint
  }
)

;; Room availability tracking (room-id, block-start -> booking-id)
(define-map room-schedule
  { room-id: uint, time-slot: uint }
  { booking-id: uint, duration: uint }
)

;; Equipment inventory
(define-map equipment-inventory
  { equipment-name: (string-ascii 30) }
  {
    total-quantity: uint,
    available-quantity: uint,
    rental-rate: uint ;; Additional cost per hour
  }
)

;; =============================================================================
;; DATA VARIABLES
;; =============================================================================

(define-data-var next-room-id uint u1)
(define-data-var next-booking-id uint u1)
(define-data-var total-revenue uint u0)
(define-data-var total-bookings uint u0)

;; =============================================================================
;; PRIVATE FUNCTIONS
;; =============================================================================

(define-private (is-contract-owner)
  (is-eq tx-sender CONTRACT-OWNER))

(define-private (get-time-slot-key (block-height uint))
  ;; Round down to nearest hour boundary
  (/ block-height BLOCKS-PER-HOUR))

(define-private (validate-time-slot (start-block uint) (duration uint))
  (and
    ;; Start time must be in the future
    (> start-block stacks-block-height)
    ;; Duration must be within limits
    (and (>= duration MIN-BOOKING-DURATION)
         (<= duration MAX-BOOKING-DURATION))
    ;; Booking cannot be too far in advance
    (<= start-block (+ stacks-block-height (* MAX-ADVANCE-BOOKING-DAYS BLOCKS-PER-DAY)))
  ))

;; Simple availability check - no recursion needed for max 8 hour bookings
(define-private (is-slot-free (room-id uint) (time-slot uint))
  (is-none (map-get? room-schedule {room-id: room-id, time-slot: time-slot})))

(define-private (check-all-slots-available (room-id uint) (start-slot uint) (duration uint))
  (if (<= duration u1)
    (is-slot-free room-id start-slot)
    (if (<= duration u2)
      (and (is-slot-free room-id start-slot)
           (is-slot-free room-id (+ start-slot u1)))
      (if (<= duration u3)
        (and (is-slot-free room-id start-slot)
             (is-slot-free room-id (+ start-slot u1))
             (is-slot-free room-id (+ start-slot u2)))
        (if (<= duration u4)
          (and (is-slot-free room-id start-slot)
               (is-slot-free room-id (+ start-slot u1))
               (is-slot-free room-id (+ start-slot u2))
               (is-slot-free room-id (+ start-slot u3)))
          (if (<= duration u5)
            (and (is-slot-free room-id start-slot)
                 (is-slot-free room-id (+ start-slot u1))
                 (is-slot-free room-id (+ start-slot u2))
                 (is-slot-free room-id (+ start-slot u3))
                 (is-slot-free room-id (+ start-slot u4)))
            (if (<= duration u6)
              (and (is-slot-free room-id start-slot)
                   (is-slot-free room-id (+ start-slot u1))
                   (is-slot-free room-id (+ start-slot u2))
                   (is-slot-free room-id (+ start-slot u3))
                   (is-slot-free room-id (+ start-slot u4))
                   (is-slot-free room-id (+ start-slot u5)))
              (if (<= duration u7)
                (and (is-slot-free room-id start-slot)
                     (is-slot-free room-id (+ start-slot u1))
                     (is-slot-free room-id (+ start-slot u2))
                     (is-slot-free room-id (+ start-slot u3))
                     (is-slot-free room-id (+ start-slot u4))
                     (is-slot-free room-id (+ start-slot u5))
                     (is-slot-free room-id (+ start-slot u6)))
                ;; duration = 8
                (and (is-slot-free room-id start-slot)
                     (is-slot-free room-id (+ start-slot u1))
                     (is-slot-free room-id (+ start-slot u2))
                     (is-slot-free room-id (+ start-slot u3))
                     (is-slot-free room-id (+ start-slot u4))
                     (is-slot-free room-id (+ start-slot u5))
                     (is-slot-free room-id (+ start-slot u6))
                     (is-slot-free room-id (+ start-slot u7))))))))))

(define-private (reserve-all-slots (room-id uint) (booking-id uint) (start-slot uint) (duration uint))
  (begin
    (map-set room-schedule {room-id: room-id, time-slot: start-slot} {booking-id: booking-id, duration: u1})
    (if (> duration u1) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u1)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u2) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u2)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u3) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u3)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u4) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u4)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u5) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u5)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u6) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u6)} {booking-id: booking-id, duration: u1}) true)
    (if (> duration u7) (map-set room-schedule {room-id: room-id, time-slot: (+ start-slot u7)} {booking-id: booking-id, duration: u1}) true)
    true))

(define-private (calculate-booking-cost (room-id uint) (duration uint) (equipment-list (list 5 (string-ascii 30))))
  (let (
    (room-data (unwrap-panic (map-get? rooms {room-id: room-id})))
    (base-cost (* duration (get hourly-rate room-data)))
    (equipment-cost (fold calculate-equipment-cost equipment-list u0))
  )
  (+ base-cost (* equipment-cost duration))))

(define-private (calculate-equipment-cost (equipment (string-ascii 30)) (acc uint))
  (match (map-get? equipment-inventory {equipment-name: equipment})
    equipment-data (+ acc (get rental-rate equipment-data))
    acc))

(define-private (update-user-stats (user principal) (duration uint) (cost uint))
  (let ((current-stats (default-to
    {total-bookings: u0, total-hours: u0, total-spent: u0, active-bookings: u0, last-booking: u0}
    (map-get? user-stats {user: user}))))
    (map-set user-stats {user: user}
      {
        total-bookings: (+ (get total-bookings current-stats) u1),
        total-hours: (+ (get total-hours current-stats) duration),
        total-spent: (+ (get total-spent current-stats) cost),
        active-bookings: (+ (get active-bookings current-stats) u1),
        last-booking: stacks-block-height
      })))

(define-private (can-user-book (user principal))
  (let ((user-data (map-get? user-stats {user: user})))
    (match user-data
      stats (< (get active-bookings stats) MAX-BOOKINGS-PER-USER)
      true)))

;; =============================================================================
;; ADMIN FUNCTIONS
;; =============================================================================

(define-public (add-room (name (string-ascii 50)) (capacity uint) (equipment (list 10 (string-ascii 30))) (hourly-rate uint))
  (let ((room-id (var-get next-room-id)))
    (asserts! (is-contract-owner) ERR-NOT-AUTHORIZED)
    (map-set rooms {room-id: room-id}
      {
        name: name,
        capacity: capacity,
        equipment: equipment,
        active: true,
        hourly-rate: hourly-rate
      })
    (var-set next-room-id (+ room-id u1))
    (ok room-id)))

(define-public (update-room-status (room-id uint) (active bool))
  (let ((room-data (unwrap! (map-get? rooms {room-id: room-id}) ERR-ROOM-NOT-FOUND)))
    (asserts! (is-contract-owner) ERR-NOT-AUTHORIZED)
    (map-set rooms {room-id: room-id} (merge room-data {active: active}))
    (ok true)))

(define-public (add-equipment (equipment-name (string-ascii 30)) (quantity uint) (rental-rate uint))
  (begin
    (asserts! (is-contract-owner) ERR-NOT-AUTHORIZED)
    (map-set equipment-inventory {equipment-name: equipment-name}
      {
        total-quantity: quantity,
        available-quantity: quantity,
        rental-rate: rental-rate
      })
    (ok true)))

;; =============================================================================
;; PUBLIC BOOKING FUNCTIONS
;; =============================================================================

(define-public (create-booking
  (room-id uint)
  (start-block uint)
  (duration uint)
  (equipment-requested (list 5 (string-ascii 30))))
  (let (
    (booking-id (var-get next-booking-id))
    (end-block (+ start-block (* duration BLOCKS-PER-HOUR)))
    (total-cost (calculate-booking-cost room-id duration equipment-requested))
  )
    ;; Validation checks
    (asserts! (validate-time-slot start-block duration) ERR-INVALID-TIME-SLOT)
    (asserts! (check-room-availability room-id start-block duration) ERR-SLOT-ALREADY-BOOKED)
    (asserts! (can-user-book tx-sender) ERR-MAX-BOOKINGS-EXCEEDED)

    ;; Create booking record
    (map-set bookings {booking-id: booking-id}
      {
        room-id: room-id,
        user: tx-sender,
        start-block: start-block,
        end-block: end-block,
        equipment-requested: equipment-requested,
        status: "active",
        created-at: stacks-block-height,
        total-cost: total-cost
      })

    ;; Reserve time slots
    (reserve-all-slots room-id booking-id (get-time-slot-key start-block) duration)

    ;; Update statistics
    (update-user-stats tx-sender duration total-cost)
    (var-set total-revenue (+ (var-get total-revenue) total-cost))
    (var-set total-bookings (+ (var-get total-bookings) u1))
    (var-set next-booking-id (+ booking-id u1))

    (ok booking-id)))

(define-public (cancel-booking (booking-id uint))
  (let ((booking-data (unwrap! (map-get? bookings {booking-id: booking-id}) ERR-BOOKING-NOT-FOUND)))
    ;; Check authorization and cancellation window
    (asserts! (is-eq tx-sender (get user booking-data)) ERR-NOT-AUTHORIZED)
    (asserts! (is-eq (get status booking-data) "active") ERR-CANNOT-CANCEL)
    (asserts! (> (get start-block booking-data) (+ stacks-block-height BLOCKS-PER-HOUR)) ERR-CANNOT-CANCEL)

    ;; Update booking status
    (map-set bookings {booking-id: booking-id}
      (merge booking-data {status: "cancelled"}))

    ;; Update user stats (decrease active bookings)
    (let ((user-data (unwrap-panic (map-get? user-stats {user: tx-sender}))))
      (map-set user-stats {user: tx-sender}
        (merge user-data {active-bookings: (- (get active-bookings user-data) u1)})))

    (ok true)))

;; =============================================================================
;; READ-ONLY FUNCTIONS
;; =============================================================================

(define-read-only (get-room (room-id uint))
  (map-get? rooms {room-id: room-id}))

(define-read-only (get-booking (booking-id uint))
  (map-get? bookings {booking-id: booking-id}))

(define-read-only (get-user-stats (user principal))
  (map-get? user-stats {user: user}))

(define-read-only (check-room-availability (room-id uint) (start-block uint) (duration uint))
  (let ((slot-key (get-time-slot-key start-block)))
    (and
      ;; Check if room exists and is active
      (match (map-get? rooms {room-id: room-id})
        room-data (get active room-data)
        false)
      ;; Check availability for all slots in the duration
      (check-all-slots-available room-id slot-key duration))))

(define-read-only (get-booking-cost (room-id uint) (duration uint) (equipment-requested (list 5 (string-ascii 30))))
  (if (is-some (map-get? rooms {room-id: room-id}))
    (ok (calculate-booking-cost room-id duration equipment-requested))
    ERR-ROOM-NOT-FOUND))

(define-read-only (get-system-stats)
  {
    total-revenue: (var-get total-revenue),
    total-bookings: (var-get total-bookings),
    total-rooms: (- (var-get next-room-id) u1),
    current-block: stacks-block-height
  })

(define-read-only (get-room-schedule (room-id uint) (time-slot uint))
  (map-get? room-schedule {room-id: room-id, time-slot: time-slot}))

(define-read-only (get-equipment-info (equipment-name (string-ascii 30)))
  (map-get? equipment-inventory {equipment-name: equipment-name}))

;; =============================================================================
;; UTILITY FUNCTIONS
;; =============================================================================

(define-read-only (get-current-time-slot)
  (get-time-slot-key stacks-block-height))

(define-read-only (blocks-to-time-slot (block-height uint))
  (get-time-slot-key block-height))

(define-read-only (time-slot-to-blocks (time-slot uint))
  (* time-slot BLOCKS-PER-HOUR))

;; =============================================================================
;; INITIALIZATION
;; =============================================================================

;; Initialize with sample equipment
(map-set equipment-inventory {equipment-name: "projector"}
  {total-quantity: u5, available-quantity: u5, rental-rate: u1000})
(map-set equipment-inventory {equipment-name: "whiteboard"}
  {total-quantity: u10, available-quantity: u10, rental-rate: u500})
(map-set equipment-inventory {equipment-name: "laptop"}
  {total-quantity: u3, available-quantity: u3, rental-rate: u2000})
