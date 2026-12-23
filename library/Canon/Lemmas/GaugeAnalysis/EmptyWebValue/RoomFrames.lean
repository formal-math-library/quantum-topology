/-
Frames of a lift over the rooms of the marked ball.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Rooms
import Canon.Lemmas.GaugeAnalysis.Marking.SpinFrame

/-!
# Frames over the rooms

Let the changes of frames of a bundle over the bifold of the empty web become, in gauges on the
four charts, rotations that depend only on the signs between the pairs of square roots.  Over each
room of the marked ball the square roots have standard signs, so each lift of the bundle over the
ball less the link and the arc has a frame there over the gauges.  The frames can be chosen to
agree at the walls with a negative component.  At those with a positive component they then differ
by one quaternion for each component.

## Main definitions

* `GaugeAnalysis.EmptyWebValue.IsRootGauge`: gauges that turn the changes of frames into such rotations.
* `GaugeAnalysis.EmptyWebValue.IsRoomFrame`: frames over the rooms with the quaternions at the walls.

## Main result

* `GaugeAnalysis.EmptyWebValue.IsRootGauge.exists_isRoomFrame`: they exist for each lift.
-/

open scoped Topology Quaternion ComplexConjugate
open Set Filter InstantonWeb GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas InstantonWeb.FlatModel
open GaugeAnalysis.Marking hiding entry
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-! ### Signs of roots in a half plane -/

/-- The direction in the middle of the roots of the numbers in a half plane. -/
def guide (a : Bool) : ℂ := if a then ⟨-1, 1⟩ else ⟨1, 1⟩

/-- A root of a number in a half plane is not orthogonal to the middle direction. -/
theorem re_mul_guide_ne_zero {a : Bool} {w : ℂ} (hw : w ≠ 0) (h : w ^ 2 ∈ halfPlane a) :
    (w * conj (guide a)).re ≠ 0 := by
  intro h0
  refine hw (Complex.ext ?_ ?_) <;> cases a <;>
    simp [guide, halfPlane, pow_two] at h0 h ⊢ <;> nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- The sign between two roots on one ray by their signs against a direction. -/
theorem opposite_eq_xor {w w' g : ℂ} (h : SameRay w w') (h0 : (w' * conj g).re ≠ 0) :
    opposite w w' = Bool.xor (opposite w g) (opposite w' g) := by
  obtain ⟨t, ht, rfl⟩ := h.exists_real
  rw [opposite_smul h.2.1]
  have e : ((t : ℂ) * w' * conj g).re = t * (w' * conj g).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  unfold opposite
  rw [e]
  generalize (w' * conj g).re = c at h0
  rcases lt_or_gt_of_ne ht with h1 | h1 <;> rcases lt_or_gt_of_ne h0 with h2 | h2 <;>
    simp [h1, h2, h1.not_gt, h2.not_gt, mul_neg_iff]

/-- The two middle directions see a root of a real number alike if it is negative and differently
if it is positive. -/
theorem opposite_guide {w : ℂ} (h : (w ^ 2).im = 0) {s : Bool}
    (hs : if s then 0 < (w ^ 2).re else (w ^ 2).re < 0) :
    opposite w (guide true) = Bool.xor (opposite w (guide false)) s := by
  obtain ⟨x, y⟩ := w
  have e1 : ((⟨x, y⟩ : ℂ) * conj (guide true)).re = y - x := by
    simp [guide]
    ring
  have e2 : ((⟨x, y⟩ : ℂ) * conj (guide false)).re = x + y := by simp [guide]
  unfold opposite
  rw [e1, e2]
  have h' : x * y = 0 := by
    simp [pow_two] at h
    linarith
  rcases mul_eq_zero.1 h' with rfl | rfl <;> cases s <;> simp [pow_two] at hs ⊢
  · exact absurd hs (mul_self_nonneg y).not_gt
  · exact absurd hs (mul_self_nonneg x).not_gt
  · rcases lt_or_gt_of_ne hs with h1 | h1 <;> simp [h1, h1.not_gt]

/-! ### The changes of frames -/

variable {r : ℝ} {hr : 0 < r} {P : BifoldBundle (flatAtlas hr)} {G : Bool × Bool → E3 → ℍ[ℝ]}
  {ρ : (Bool → Bool) → End3}

/-- The signs between the pairs of roots at two points over one point. -/
def rootSigns (i j : Bool × Bool) (x y : E3) (k : Bool) : Bool :=
  opposite (entry k (rootPair j y)) (entry k (rootPair i x))

/-- The gauges `G` on the bands turn the changes of frames into rotations that depend on the signs
between the pairs of roots and multiply like these. -/
structure IsRootGauge (P : BifoldBundle (flatAtlas hr)) (G : Bool × Bool → E3 → ℍ[ℝ])
    (ρ : (Bool → Bool) → End3) : Prop where
  /-- The gauges have length one. -/
  norm_eq_one : ∀ i, ∀ x ∈ band i, ‖G i x‖ = 1
  /-- They are continuous. -/
  continuousOn : ∀ i, ContinuousOn (G i) (band i)
  /-- The changes of frames are turned into the rotations. -/
  change_eq : ∀ i j x y, (flatAtlas hr).IsRegularPoint i x → (flatAtlas hr).IsRegularPoint j y →
    coverPoint r i x = coverPoint r j y →
      conjTurn (G j y) * P.transition i j x y * star (conjTurn (G i x)) = ρ (rootSigns i j x y)
  /-- Each rotation has a quaternion over it. -/
  exists_lifts : ∀ s, ∃ q, LiftsRotation q (ρ s)
  /-- The rotations multiply like the signs. -/
  turn_mul : ∀ s t, ρ s * ρ t = ρ fun k => Bool.xor (s k) (t k)

namespace IsRootGauge

variable (h : IsRootGauge P G ρ)

include h

theorem turn_zero : ρ (fun _ => false) = 1 := by
  obtain ⟨q, hq⟩ := h.exists_lifts fun _ => false
  have h1 := h.turn_mul (fun _ => false) fun _ => false
  simp only [Bool.xor_false] at h1
  calc ρ (fun _ => false) = ρ (fun _ => false) * ρ (fun _ => false) * star (ρ fun _ => false) := by
        rw [mul_assoc, (lifts_star hq).2, mul_one]
    _ = 1 := by rw [h1, (lifts_star hq).2]

theorem star_turn (s : Bool → Bool) : star (ρ s) = ρ s := by
  obtain ⟨q, hq⟩ := h.exists_lifts s
  have h1 := h.turn_mul s s
  simp only [Bool.xor_self, h.turn_zero] at h1
  calc star (ρ s) = ρ s * ρ s * star (ρ s) := by rw [h1, one_mul]
    _ = ρ s := by rw [mul_assoc, (lifts_star hq).2, mul_one]

/-- The changes of frames from the rotations of the signs. -/
theorem transition_eq {i j : Bool × Bool} {x y : E3} (hx : (flatAtlas hr).IsRegularPoint i x)
    (hy : (flatAtlas hr).IsRegularPoint j y) (hxy : coverPoint r i x = coverPoint r j y) :
    P.transition i j x y =
      star (conjTurn (G j y)) * ρ (rootSigns i j x y) * conjTurn (G i x) := by
  have h1 := lifts_star (liftsRotation_conjTurn (h.norm_eq_one i x hx.1))
  have h2 := star_mul_self_of_lifts (liftsRotation_conjTurn (h.norm_eq_one i x hx.1))
  have h3 := star_mul_self_of_lifts (liftsRotation_conjTurn (h.norm_eq_one j y hy.1))
  rw [← h.change_eq i j x y hx hy hxy]
  simp only [← mul_assoc]
  rw [h3, one_mul, mul_assoc, h2, mul_one]

end IsRootGauge

/-! ### Signs over a room -/

/-- The signs of the roots at a point of a chart over a room. -/
def roomSigns (v : Bool → Bool) (i : Bool × Bool) (x : E3) (k : Bool) : Bool :=
  opposite (entry k (rootPair i x)) (guide (v k))

/-- The squares of the roots are on the rays of the components. -/
theorem exists_entry_sq (hr : 0 < r) (i : Bool × Bool) (x : E3) : ∃ l : ℝ, 0 < l ∧
    ∀ k, entry k (linkPair r (coverPoint r i x)) = (l : ℂ) * entry k (rootPair i x) ^ 2 :=
  ⟨_, rayTime_pos hr (squares_rootPair_ne_zero i x), fun k => by
    rw [linkPair_coverPoint hr, entry_smul, entry_squares]⟩

theorem entry_sq_mem_halfPlane (hr : 0 < r) {i : Bool × Bool} {x : E3} {k a : Bool}
    (h : entry k (linkPair r (coverPoint r i x)) ∈ halfPlane a) :
    entry k (rootPair i x) ^ 2 ∈ halfPlane a := by
  obtain ⟨l, hl, e⟩ := exists_entry_sq hr i x
  cases a <;> simp only [halfPlane, mem_ofPred_eq, if_true, if_false, Bool.false_eq_true, e k,
    Complex.im_ofReal_mul] at h ⊢
  · exact (mul_nonneg_iff_of_pos_left hl).1 h
  · exact le_of_mul_le_mul_left (by rwa [mul_zero]) hl

/-- The signs between two points are the sums of their signs over a room. -/
theorem rootSigns_eq_xor (hr : 0 < r) {i j : Bool × Bool} {x y : E3} {v : Bool → Bool}
    (hx : (flatAtlas hr).IsRegularPoint i x) (hxy : coverPoint r i x = coverPoint r j y)
    (hv : coverPoint r i x ∈ room r v) :
    rootSigns i j x y = fun k => Bool.xor (roomSigns v j y k) (roomSigns v i x k) :=
  funext fun k => opposite_eq_xor (sameRay_entry hr hxy k (entry_ne_zero i hx.2 k))
    (re_mul_guide_ne_zero (entry_ne_zero i hx.2 k) (entry_sq_mem_halfPlane hr (hv.2 k)))

/-- Over a room the signs are locally constant. -/
theorem eventually_roomSigns_eq (hr : 0 < r) {i : Bool × Bool} {x : E3} {v : Bool → Bool}
    (hx : (flatAtlas hr).IsRegularPoint i x) (hv : coverPoint r i x ∈ room r v) :
    ∀ᶠ y in 𝓝 x, roomSigns v i y = roomSigns v i x := by
  have hk : ∀ k, ∀ᶠ y in 𝓝 x, roomSigns v i y k = roomSigns v i x k := fun k => by
    have h0 := re_mul_guide_ne_zero (entry_ne_zero i hx.2 k) (entry_sq_mem_halfPlane hr (hv.2 k))
    have hc : ContinuousAt (fun y => (entry k (rootPair i y) * conj (guide (v k))).re) x :=
      Complex.continuous_re.continuousAt.comp
        ((continuous_entry_rootPair i k).continuousAt.mul continuousAt_const)
    unfold roomSigns opposite
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · filter_upwards [hc.eventually (eventually_lt_nhds h1)] with y hy
      rw [decide_eq_true hy, decide_eq_true h1]
    · filter_upwards [hc.eventually (eventually_gt_nhds h1)] with y hy
      rw [decide_eq_false hy.not_gt, decide_eq_false h1.not_gt]
  filter_upwards [hk false, hk true] with y h1 h2
  funext k
  cases k
  · exact h1
  · exact h2

/-- **Frames over the rooms.** -/
theorem IsRootGauge.exists_roomFrame (h : IsRootGauge P G ρ) (L : SpinLift P (offArc r))
    (v : Bool → Bool) : ∃ Φ, IsSpinFrame L (room r v) Φ ∧ ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      coverPoint r p.1 x ∈ room r v →
        LiftsRotation (G p.1 x * Φ p x) (ρ (roomSigns v p.1 x)) := by
  have := contractibleSpace_room hr v
  choose q hq using h.exists_lifts
  have hc : ∀ i, ContinuousOn (fun x => star (G i x) * q (roomSigns v i x))
      {x | (flatAtlas hr).IsRegularPoint i x ∧ coverPoint r i x ∈ room r v} := fun i x hx => by
    refine ContinuousWithinAt.mul ((h.continuousOn i).continuousAt
      (((flatAtlas hr).isOpen_domain i).mem_nhds hx.1.1)).continuousWithinAt.star ?_
    refine ((continuousAt_const (y := q (roomSigns v i x))).congr ?_).continuousWithinAt
    filter_upwards [eventually_roomSigns_eq hr hx.1 hx.2] with y hy
    rw [hy]
  obtain ⟨Φ, h1, h2⟩ := exists_isSpinFrame L (T := room r v) (fun m hm => hm.1) hc
    fun i j x y hx hy e hm => by
      have h3 := lifts_mul (lifts_star (liftsRotation_conjTurn (h.norm_eq_one j y hy.1))).1
        (hq (roomSigns v j y))
      have h4 := lifts_mul (lifts_star (liftsRotation_conjTurn (h.norm_eq_one i x hx.1))).1
        (hq (roomSigns v i x))
      have h5 := lifts_mul h3 (lifts_star h4).1
      rw [h.transition_eq hx hy e, rootSigns_eq_xor hr hx e hm, ← h.turn_mul]
      have h6 : star (star (conjTurn (G i x)) * ρ (roomSigns v i x)) =
          ρ (roomSigns v i x) * conjTurn (G i x) := by rw [star_mul, star_star, h.star_turn]
      rw [h6] at h5
      simpa only [mul_assoc] using h5
  refine ⟨Φ, h1, fun p hp x hx hm => ?_⟩
  have hG := unit_mul_star (h.norm_eq_one p.1 x ((L.isOpen_piece p hp).2 x hx).1.1)
  rcases h2 p hp x hx hm with e | e <;> rw [e]
  · rw [← mul_assoc, hG.1, one_mul]
    exact hq _
  · rw [mul_neg, ← mul_assoc, hG.1, one_mul]
    exact liftsRotation_neg (hq _)

/-! ### Frames over neighbouring rooms -/

/-- The half planes with `a` for the component `k` and `t` for the other. -/
def pick (k a t : Bool) : Bool → Bool := fun l => if l = k then a else t

/-- The sign `s` for the component `k` alone. -/
def onlyAt (k s : Bool) : Bool → Bool := fun l => if l = k then s else false

theorem onlyAt_false (k : Bool) : onlyAt k false = fun _ => false := by
  funext l
  simp [onlyAt]

/-- Signs are sums of signs for one component. -/
theorem xor_onlyAt (s : Bool → Bool) :
    (fun k => Bool.xor (onlyAt false (s false) k) (onlyAt true (s true) k)) = s := by
  funext k
  cases k <;> simp [onlyAt]

theorem wall_subset_room (k a t s : Bool) : wall r k t s ⊆ room r (pick k a t) := by
  refine fun m hm => ⟨hm.1, fun l => ?_⟩
  by_cases h : l = k
  · subst h
    rw [pick, if_pos rfl]
    cases a <;> simp [halfPlane, hm.2.1]
  · rw [pick, if_neg h, show l = !k by revert h; cases l <;> cases k <;> simp]
    exact hm.2.2.2

/-- Over a wall the signs for the two rooms differ where the component is positive. -/
theorem roomSigns_pick (hr : 0 < r) {i : Bool × Bool} {x : E3} {k t s : Bool}
    (hm : coverPoint r i x ∈ wall r k t s) : roomSigns (pick k true t) i x =
      fun l => Bool.xor (roomSigns (pick k false t) i x l) (onlyAt k s l) := by
  funext l
  by_cases h : l = k
  · subst h
    obtain ⟨c, hc, e⟩ := exists_entry_sq hr i x
    have h1 := hm.2.1
    have h2 := hm.2.2.1
    rw [e l, Complex.im_ofReal_mul, mul_eq_zero] at h1
    simp only [roomSigns, pick, onlyAt, if_true]
    refine opposite_guide (h1.resolve_left hc.ne') ?_
    rw [e l, Complex.re_ofReal_mul] at h2
    cases s
    · exact (pos_iff_neg_of_mul_neg h2).1 hc
    · exact (mul_pos_iff_of_pos_left hc).1 h2
  · simp only [roomSigns, pick, onlyAt, if_neg h, Bool.xor_false]

/-- **The jump of the frames at a wall.** -/
theorem IsRootGauge.exists_jump (h : IsRootGauge P G ρ) {L : SpinLift P (offArc r)}
    {Φ : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ]}
    (hΦ : ∀ v, IsSpinFrame L (room r v) (Φ v)) (hG : ∀ v, ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      coverPoint r p.1 x ∈ room r v → LiftsRotation (G p.1 x * Φ v p x) (ρ (roomSigns v p.1 x)))
    (k t s : Bool) : ∃ q, LiftsRotation q (ρ (onlyAt k s)) ∧ ∀ p ∈ L.pieces, ∀ x ∈ p.2,
      coverPoint r p.1 x ∈ wall r k t s → Φ (pick k true t) p x = Φ (pick k false t) p x * q := by
  obtain ⟨c, hc⟩ := h.exists_lifts (onlyAt k s)
  obtain ⟨q, hq, hq'⟩ := IsSpinFrame.exists_eq_mul (L := L) (T := wall r k t s) (fun m hm => hm.1)
    (isPreconnected_wall hr k t s) ((hΦ (pick k false t)).mono (wall_subset_room k false t s))
    ((hΦ (pick k true t)).mono (wall_subset_room k true t s)) (c := c) fun p hp x hx hm => by
      have h1 := hG (pick k true t) p hp x hx (wall_subset_room k true t s hm)
      have h2 := lifts_mul (hG (pick k false t) p hp x hx (wall_subset_room k false t s hm)) hc
      rw [h.turn_mul, ← roomSigns_pick hr hm] at h2
      have hn : G p.1 x ≠ 0 := fun e => by
        have := h.norm_eq_one p.1 x ((L.isOpen_piece p hp).2 x hx).1.1
        simp [e] at this
      rcases CircleModel.eq_or_neg_of_lifts h1 h2 with e | e
      · exact Or.inl (mul_left_cancel₀ hn (by rw [e, mul_assoc]))
      · exact Or.inr (mul_left_cancel₀ hn (by rw [e, mul_assoc, mul_neg, mul_neg]))
  refine ⟨q, ?_, hq'⟩
  rcases hq with rfl | rfl
  · exact hc
  · exact liftsRotation_neg hc

/-- Frames of the lift over the rooms that agree on the walls with a negative component and differ
by one quaternion for each component on those with a positive one. -/
structure IsRoomFrame (L : SpinLift P (offArc r)) (G : Bool × Bool → E3 → ℍ[ℝ])
    (ρ : (Bool → Bool) → End3) (g : Bool → ℍ[ℝ])
    (Φ : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ]) : Prop where
  /-- They are frames. -/
  isSpinFrame : ∀ v, IsSpinFrame L (room r v) (Φ v)
  /-- The gauges turn them over the rotations of the signs. -/
  liftsRotation : ∀ v, ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈ room r v →
    LiftsRotation (G p.1 x * Φ v p x) (ρ (roomSigns v p.1 x))
  /-- The quaternions at the walls. -/
  eq_mul : ∀ k t s, ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈ wall r k t s →
    Φ (pick k true t) p x = Φ (pick k false t) p x * if s then g k else 1
  /-- They lie over the rotations of the signs. -/
  liftsRotation_jump : ∀ k, LiftsRotation (g k) (ρ (onlyAt k true))

theorem pick_comm (k a t : Bool) : pick k a t = pick (!k) t a := by
  funext l
  revert k l
  decide +revert

/-- **Normalised frames over the rooms.** -/
theorem IsRootGauge.exists_isRoomFrame (h : IsRootGauge P G ρ) (L : SpinLift P (offArc r)) :
    ∃ g Φ, IsRoomFrame L G ρ g Φ := by
  choose Φ₀ hΦ₀ hG₀ using h.exists_roomFrame L
  obtain ⟨m₀, hm₀⟩ := exists_mem_wall hr (s := fun _ => false) (Or.inl rfl)
  obtain ⟨p₀, hp₀, x₀, hx₀, rfl⟩ := L.exists_piece m₀ (hm₀ false false).1
  have hroom : ∀ v, coverPoint r p₀.1 x₀ ∈ room r v := fun v => by
    have := wall_subset_room false (v false) (v true) false (hm₀ false (v true))
    rwa [show pick false (v false) (v true) = v by funext l; cases l <;> rfl] at this
  -- the frames agree up to sign at the base point
  have hsigns : ∀ v, roomSigns v p₀.1 x₀ = roomSigns (fun _ => false) p₀.1 x₀ := fun v => by
    funext k
    have h1 := congrFun (roomSigns_pick hr (hm₀ k true)) k
    simp only [roomSigns, pick, onlyAt, if_true, Bool.xor_false] at h1 ⊢
    cases v k
    · rfl
    · exact h1
  have hne : ∀ v, Φ₀ v p₀ x₀ ≠ 0 := fun v e => by
    have := (hΦ₀ v).norm_eq_one p₀ hp₀ x₀ hx₀ (hroom v)
    simp [e] at this
  have hGne : ∀ p ∈ L.pieces, ∀ x ∈ p.2, G p.1 x ≠ 0 := fun p hp x hx e => by
    have := h.norm_eq_one p.1 x ((L.isOpen_piece p hp).2 x hx).1.1
    simp [e] at this
  have hsgn : ∀ v, ∃ e : ℍ[ℝ], (e = 1 ∨ e = -1) ∧
      Φ₀ v p₀ x₀ * e = Φ₀ (fun _ => false) p₀ x₀ := fun v => by
    have h1 := hG₀ v p₀ hp₀ x₀ hx₀ (hroom v)
    rw [hsigns] at h1
    rcases CircleModel.eq_or_neg_of_lifts (hG₀ _ p₀ hp₀ x₀ hx₀ (hroom fun _ => false)) h1 with e | e
    · exact ⟨1, Or.inl rfl, mul_left_cancel₀ (hGne p₀ hp₀ x₀ hx₀) (by rw [mul_one, e])⟩
    · exact ⟨-1, Or.inr rfl, mul_left_cancel₀ (hGne p₀ hp₀ x₀ hx₀) (by
        rw [mul_neg, mul_one, mul_neg, e])⟩
  choose e he hΦe using hsgn
  let Φ : (Bool → Bool) → (Bool × Bool) × Set E3 → E3 → ℍ[ℝ] := fun v p x => Φ₀ v p x * e v
  have hΦ : ∀ v, IsSpinFrame L (room r v) (Φ v) := fun v => (hΦ₀ v).mul_const (by
    rcases he v with e | e <;> simp [e])
  have hG : ∀ v, ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈ room r v →
      LiftsRotation (G p.1 x * Φ v p x) (ρ (roomSigns v p.1 x)) := fun v p hp x hx hm => by
    have h1 := hG₀ v p hp x hx hm
    show LiftsRotation (G p.1 x * (Φ₀ v p x * e v)) _
    rcases he v with e | e <;> rw [e]
    · rwa [mul_one]
    · rw [mul_neg, mul_one, mul_neg]
      exact liftsRotation_neg h1
  choose q hq hqm using fun k t s => h.exists_jump hΦ hG k t s
  have hcancel : ∀ v, ∀ p ∈ L.pieces, ∀ x ∈ p.2, coverPoint r p.1 x ∈ room r v →
      ∀ a b : ℍ[ℝ], Φ v p x * a = Φ v p x * b → a = b := fun v p hp x hx hm a b => by
    refine fun h1 => mul_left_cancel₀ (fun h2 => ?_) h1
    have := (hΦ v).norm_eq_one p hp x hx hm
    simp [h2] at this
  have hq1 : ∀ k t, q k t false = 1 := fun k t => by
    have h1 := hqm k t false p₀ hp₀ x₀ hx₀ (hm₀ k t)
    rw [show Φ (pick k true t) p₀ x₀ = Φ (pick k false t) p₀ x₀ from
      (hΦe _).trans (hΦe _).symm] at h1
    exact hcancel _ p₀ hp₀ x₀ hx₀ (hroom _) _ _ (by rw [mul_one, ← h1])
  have hqt : ∀ k t, q k t true = q k false true := fun k t => by
    obtain ⟨m, hm⟩ := exists_mem_wall hr (s := onlyAt k true) (by cases k <;> simp [onlyAt])
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m (hm false false).1
    have hk : ∀ t, coverPoint r p.1 x ∈ wall r k t true := fun t => by
      have := hm k t
      rwa [show onlyAt k true k = true by simp [onlyAt]] at this
    have hk' : ∀ a, Φ (pick k a true) p x = Φ (pick k a false) p x := fun a => by
      have h1 := hm (!k) a
      rw [show onlyAt k true (!k) = false by simp [onlyAt]] at h1
      have h2 := hqm (!k) a false p hp x hx h1
      rw [hq1, mul_one] at h2
      rw [pick_comm k a true, pick_comm k a false, h2]
    have h3 := hqm k false true p hp x hx (hk false)
    have h4 := hqm k true true p hp x hx (hk true)
    cases t
    · rfl
    rw [hk', hk', h3] at h4
    exact (hcancel _ p hp x hx (wall_subset_room k false false true (hk false)) _ _ h4).symm
  refine ⟨fun k => q k false true, Φ, hΦ, hG, fun k t s p hp x hx hm => ?_,
    fun k => hq k false true⟩
  rw [hqm k t s p hp x hx hm]
  cases s
  · rw [hq1, if_neg Bool.false_ne_true]
  · rw [hqt, if_pos rfl]

end GaugeAnalysis.EmptyWebValue

end
