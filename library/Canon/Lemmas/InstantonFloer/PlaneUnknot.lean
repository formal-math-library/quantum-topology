/-
Unit circles of the plane in Euclidean three-space and their unit tangent fields.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Plane unit circles and their unit tangent fields

`circle c` is the unit circle with centre `(c, 0, 0)` in the plane `z = 0` of Euclidean
three-space, the image of the smooth embedding `circleMap c` of the unit circle.  The quarter
turn `turn c p = (-y, x - c, 0)` of a point `p = (x, y, z)` about the centre is, at the points of
the circle, the unit vector tangent to the circle that points counterclockwise: it is the
velocity at time `0` of the rotation `rot c p` of `p` about the vertical axis through the
centre.  Every velocity of a curve that stays in the circle for small times is a multiple of
the quarter turn, a unit velocity is the quarter turn or its opposite, and a continuous field of
unit velocities along the circle is the quarter turn everywhere or its opposite everywhere.

* `InstantonFloer.PlaneUnknot.isSmoothEmbedding_circleMap`,
  `InstantonFloer.PlaneUnknot.range_circleMap`: the circle is a smoothly embedded circle.
* `InstantonFloer.PlaneUnknot.hasDerivAt_rot_mul`: the rotation run at speed `k` has velocity
  `k` times the quarter turn.
* `InstantonFloer.PlaneUnknot.eq_smul_turn_of_hasDerivAt`: velocities of curves in the circle.
* `InstantonFloer.PlaneUnknot.forall_eq_turn_or_forall_eq_neg_turn`: the two continuous unit
  tangent fields.
* `InstantonFloer.PlaneUnknot.pairTurn`: unit tangent fields of the two circles with centres
  `(0, 0, 0)` and `(3, 0, 0)` that run through the second circle in either sense.
-/

open Set Real Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace InstantonFloer.PlaneUnknot

/-- The unit circle with centre `(c, 0, 0)` in the plane `z = 0` of Euclidean three-space. -/
def circle (c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 - c) ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}

/-- The circle with centre `(c, 0, 0)` as a map of the unit circle. -/
def circleMap (c : ℝ) : Circle → EuclideanSpace ℝ (Fin 3) :=
  Manifold.circleDescent (Knot.xyCircle c)

/-- The quarter turn `(x, y, z) ↦ (-y, x - c, 0)` about `(c, 0, 0)`: at a point of the circle
with this centre, the unit tangent vector that points counterclockwise. -/
def turn (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 1, p 0 - c, 0]

/-- The rotation of `p` by the angle `s` about the vertical axis through `(c, 0, 0)`. -/
def rot (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c + (cos s * (p 0 - c) - sin s * p 1), sin s * (p 0 - c) + cos s * p 1, p 2]

/-- The circle map is a smooth embedding of the unit circle. -/
theorem isSmoothEmbedding_circleMap (c : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (circleMap c) := by
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) (Knot.contDiff_xyCircle c).contMDiff
    (Knot.periodic_xyCircle c) (fun t h0 => Knot.deriv_xyCircle_ne_zero c t ?_)
    fun _ _ h => Knot.xyCircle_injective h
  rw [mfderiv_eq_fderiv] at h0
  change fderiv ℝ (Knot.xyCircle c) t 1 = 0
  rw [h0]
  rfl

/-- The circle is the image of the circle map. -/
theorem range_circleMap (c : ℝ) : range (circleMap c) = circle c :=
  (Manifold.range_circleDescent (Knot.periodic_xyCircle c)).trans (Knot.range_xyCircle c)

/-- The circle is compact. -/
theorem isCompact_circle (c : ℝ) : IsCompact (circle c) := by
  rw [← range_circleMap]
  exact isCompact_range (isSmoothEmbedding_circleMap c).isEmbedding.continuous

/-- The circle is connected. -/
theorem isPreconnected_circle (c : ℝ) : IsPreconnected (circle c) := by
  rw [← range_circleMap]
  exact isPreconnected_range (isSmoothEmbedding_circleMap c).isEmbedding.continuous

/-- Two of the circles whose centres are at a distance greater than `2` are disjoint. -/
theorem disjoint_circle {c d : ℝ} (h : 2 < |c - d|) : Disjoint (circle c) (circle d) := by
  rw [show circle c = range (Knot.xyCircle c) from (Knot.range_xyCircle c).symm,
    show circle d = range (Knot.xyCircle d) from (Knot.range_xyCircle d).symm, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact absurd (Knot.abs_sub_le_two_of_xyCircle_eq ht.symm) (not_le.2 h)

/-- The quarter turn is continuous. -/
theorem continuous_turn (c : ℝ) : Continuous (turn c) := by
  unfold turn
  fun_prop

/-- The quarter turn of a point of the circle is a unit vector. -/
theorem norm_turn {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle c) :
    ‖turn c p‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  change ‖-p 1‖ ^ 2 + ‖p 0 - c‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hp.1, neg_sq (p 1), abs_zero (α := ℝ)]

/-- The quarter turn of a point of the circle is not its own opposite. -/
theorem turn_ne_neg_turn {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle c) :
    turn c p ≠ -turn c p := fun he => by
  have hn := norm_turn hp
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at he
  rw [he.resolve_left two_ne_zero, norm_zero] at hn
  exact zero_ne_one hn

/-- The rotation by the angle `0` is the identity. -/
theorem rot_zero (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : rot c p 0 = p := by
  ext i
  fin_cases i
  · change c + (cos 0 * (p 0 - c) - sin 0 * p 1) = p 0
    rw [cos_zero, sin_zero]
    ring
  · change sin 0 * (p 0 - c) + cos 0 * p 1 = p 1
    rw [cos_zero, sin_zero]
    ring
  · rfl

/-- The rotations of a point of the circle stay in the circle. -/
theorem rot_mem_circle {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle c) (s : ℝ) :
    rot c p s ∈ circle c := by
  refine ⟨?_, hp.2⟩
  change (c + (cos s * (p 0 - c) - sin s * p 1) - c) ^ 2 +
    (sin s * (p 0 - c) + cos s * p 1) ^ 2 = 1
  linear_combination ((p 0 - c) ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq s + hp.1

/-- The rotation of `p` run at the speed `k` has the velocity `k` times the quarter turn of `p`
at time `0`. -/
theorem hasDerivAt_rot_mul (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (k : ℝ) :
    HasDerivAt (fun s : ℝ => rot c p (k * s)) (k • turn c p) 0 := by
  have h1 := Knot.hasDerivAt_cos_mul k 0
  have h2 := Knot.hasDerivAt_sin_mul k 0
  rw [mul_zero, sin_zero, mul_zero, neg_zero] at h1
  rw [mul_zero, cos_zero, mul_one] at h2
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := ((h1.mul_const (p 0 - c)).sub (h2.mul_const (p 1))).const_add c
    refine h.congr_deriv ?_
    change 0 * (p 0 - c) - k * p 1 = k * -p 1
    ring
  · have h := (h2.mul_const (p 0 - c)).add (h1.mul_const (p 1))
    refine h.congr_deriv ?_
    change k * (p 0 - c) + 0 * p 1 = k * (p 0 - c)
    ring
  · have h := hasDerivAt_const (0 : ℝ) (p 2)
    refine h.congr_deriv ?_
    change (0 : ℝ) = k * 0
    ring

/-- The rotation of `p` has the quarter turn of `p` as velocity at time `0`. -/
theorem hasDerivAt_rot (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (rot c p) (turn c p) 0 := by
  simpa using hasDerivAt_rot_mul c p 1

/-- The velocity at time `0` of a curve that stays in the circle for small times is a multiple
of the quarter turn of its starting point. -/
theorem eq_smul_turn_of_hasDerivAt {c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ circle c)
    (h : HasDerivAt γ v 0) : v = (v 1 * (γ 0 0 - c) - v 0 * γ 0 1) • turn c (γ 0) := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (v i) 0 :=
    Knot.hasDerivAt_euclidean_iff.1 h
  have hx := hγ.self_of_nhds
  -- the squared distance to the axis is constant
  have hsq : HasDerivAt (fun s => (γ s 0 - c) ^ 2 + γ s 1 ^ 2)
      (2 * (γ 0 0 - c) ^ (2 - 1) * v 0 + 2 * γ 0 1 ^ (2 - 1) * v 1) 0 :=
    (((hc 0).sub_const c).pow 2).add ((hc 1).pow 2)
  have hconst : (fun _ => (1 : ℝ)) =ᶠ[𝓝 0] fun s => (γ s 0 - c) ^ 2 + γ s 1 ^ 2 :=
    hγ.mono fun s hs => hs.1.symm
  have h01 := (hsq.congr_of_eventuallyEq hconst).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  -- the height is constant
  have hz : (fun _ => (0 : ℝ)) =ᶠ[𝓝 0] fun s => γ s 2 := hγ.mono fun s hs => hs.2.symm
  have h2 := ((hc 2).congr_of_eventuallyEq hz).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [Nat.add_one_sub_one, pow_one] at h01
  ext i
  fin_cases i
  · change v 0 = (v 1 * (γ 0 0 - c) - v 0 * γ 0 1) * -(γ 0 1)
    linear_combination (-v 0) * hx.1 + ((γ 0 0 - c) / 2) * h01
  · change v 1 = (v 1 * (γ 0 0 - c) - v 0 * γ 0 1) * (γ 0 0 - c)
    linear_combination (-v 1) * hx.1 + (γ 0 1 / 2) * h01
  · change v 2 = (v 1 * (γ 0 0 - c) - v 0 * γ 0 1) * 0
    rw [mul_zero]
    exact h2

/-- A unit velocity at time `0` of a curve that stays in the circle for small times is the
quarter turn of its starting point or the opposite vector. -/
theorem eq_turn_or_eq_neg_turn {c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ circle c)
    (h : HasDerivAt γ v 0) (hv : ‖v‖ = 1) : v = turn c (γ 0) ∨ v = -turn c (γ 0) := by
  have hs := eq_smul_turn_of_hasDerivAt hγ h
  have hn : |v 1 * (γ 0 0 - c) - v 0 * γ 0 1| = 1 := by
    have := congrArg norm hs
    rwa [hv, norm_smul, norm_turn hγ.self_of_nhds, mul_one, Real.norm_eq_abs, eq_comm] at this
  rcases eq_or_eq_neg_of_abs_eq hn with h1 | h1
  · exact Or.inl (by rw [hs, h1, one_smul])
  · exact Or.inr (by rw [hs, h1, neg_one_smul])

/-- A continuous field of unit vectors along the circle, each of them the velocity of a curve
that stays in the circle, is the quarter turn at every point or its opposite at every point: the
circle has two orientations. -/
theorem forall_eq_turn_or_forall_eq_neg_turn {c : ℝ} {τ : circle c → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous τ) (h1 : ∀ x, ‖τ x‖ = 1)
    (ht : ∀ x : circle c, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = x ∧ range γ ⊆ circle c ∧
      HasDerivAt γ (τ x) 0) :
    (∀ x : circle c, τ x = turn c x) ∨ ∀ x : circle c, τ x = -turn c x := by
  have hx : ∀ x : circle c, τ x = turn c x ∨ τ x = -turn c x := fun x => by
    obtain ⟨γ, h0, hγ, hd⟩ := ht x
    simpa [h0] using eq_turn_or_eq_neg_turn
      (Eventually.of_forall fun s => hγ (mem_range_self s)) hd (h1 x)
  have : PreconnectedSpace (circle c) := Subtype.preconnectedSpace (isPreconnected_circle c)
  let f : circle c → ℝ := fun x => ⟪τ x, turn c x⟫_ℝ
  have hf : Continuous f := hc.inner ((continuous_turn c).comp continuous_subtype_val)
  have hf1 : ∀ x : circle c, τ x = turn c x → f x = 1 := fun x hx' => by
    change ⟪τ x, turn c x⟫_ℝ = 1
    rw [hx', real_inner_self_eq_norm_sq, norm_turn x.2, one_pow]
  have hf2 : ∀ x : circle c, τ x = -turn c x → f x = -1 := fun x hx' => by
    change ⟪τ x, turn c x⟫_ℝ = -1
    rw [hx', inner_neg_left, real_inner_self_eq_norm_sq, norm_turn x.2, one_pow]
  by_cases hall : ∀ x : circle c, τ x = turn c x
  · exact Or.inl hall
  · refine Or.inr fun x => ?_
    rcases hx x with hx' | hx'
    · exfalso
      obtain ⟨y, hy⟩ := not_forall.1 hall
      have hy' := (hx y).resolve_left hy
      obtain ⟨z, hz⟩ := intermediate_value_univ y x hf
        (show (0 : ℝ) ∈ Icc (f y) (f x) by rw [hf1 x hx', hf2 y hy']; constructor <;> norm_num)
      rcases hx z with h | h
      · rw [hf1 z h] at hz; norm_num at hz
      · rw [hf2 z h] at hz; norm_num at hz
    · exact hx'

/-! ### Two circles -/

/-- The field of unit tangent vectors of the two circles with centres `(0, 0, 0)` and
`(3, 0, 0)` that points counterclockwise along the first and, along the second, counterclockwise
for `b = true` and clockwise for `b = false`. -/
def pairTurn (b : Bool) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p 0 < 3 / 2 then turn 0 p else if b then turn 3 p else -turn 3 p

/-- The points of the circle with centre `(c, 0, 0)` have first coordinate between `c - 1` and
`c + 1`. -/
theorem abs_sub_le_one {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle c) :
    |p 0 - c| ≤ 1 := by
  rw [← abs_one, ← sq_le_sq]
  nlinarith [hp.1, sq_nonneg (p 1)]

/-- Along the first circle the field is the quarter turn about its centre. -/
theorem pairTurn_of_mem_zero (b : Bool) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle 0) :
    pairTurn b p = turn 0 p :=
  if_pos (by linarith [(abs_le.1 (abs_sub_le_one hp)).2])

/-- Along the second circle the field is the quarter turn about its centre or the opposite
vector. -/
theorem pairTurn_of_mem_three (b : Bool) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ circle 3) :
    pairTurn b p = if b then turn 3 p else -turn 3 p :=
  if_neg (by linarith [(abs_le.1 (abs_sub_le_one hp)).1])

/-- The field is continuous along the two circles. -/
theorem continuousOn_pairTurn (b : Bool) : ContinuousOn (pairTurn b) (circle 0 ∪ circle 3) := by
  have h1 : ContinuousOn (pairTurn b) {p | p 0 < 3 / 2} :=
    (continuous_turn 0).continuousOn.congr fun p hp => if_pos hp
  have h2 : ContinuousOn (pairTurn b) {p | 3 / 2 < p 0} := by
    have hc : Continuous fun p => if b then turn 3 p else -turn 3 p := by
      cases b
      · exact (continuous_turn 3).neg
      · exact continuous_turn 3
    exact hc.continuousOn.congr fun p hp => if_neg (not_lt.2 (le_of_lt hp))
  have ho1 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 < 3 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have ho2 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 3 / 2 < p 0} :=
    isOpen_lt continuous_const (by fun_prop)
  refine (h1.union_of_isOpen h2 ho1 ho2).mono ?_
  rintro p (hp | hp)
  · exact Or.inl (by
      change p 0 < 3 / 2
      linarith [(abs_le.1 (abs_sub_le_one hp)).2])
  · exact Or.inr (by
      change 3 / 2 < p 0
      linarith [(abs_le.1 (abs_sub_le_one hp)).1])

/-- The field consists of unit vectors along the two circles. -/
theorem norm_pairTurn (b : Bool) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ circle 0 ∪ circle 3) : ‖pairTurn b p‖ = 1 := by
  rcases hp with hp | hp
  · rw [pairTurn_of_mem_zero b hp, norm_turn hp]
  · rw [pairTurn_of_mem_three b hp]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [norm_neg, norm_turn hp]
    · simp only [if_true]
      rw [norm_turn hp]

/-- The vectors of the field are velocities of curves that stay in the two circles. -/
theorem exists_hasDerivAt_pairTurn (b : Bool) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ circle 0 ∪ circle 3) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = p ∧ range γ ⊆ circle 0 ∪ circle 3 ∧
      HasDerivAt γ (pairTurn b p) 0 := by
  rcases hp with hp | hp
  · rw [pairTurn_of_mem_zero b hp]
    exact ⟨rot 0 p, rot_zero 0 p, range_subset_iff.2 fun s => Or.inl (rot_mem_circle hp s),
      hasDerivAt_rot 0 p⟩
  · rw [pairTurn_of_mem_three b hp]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨fun s => rot 3 p (-1 * s), by simp [rot_zero],
        range_subset_iff.2 fun s => Or.inr (rot_mem_circle hp _), ?_⟩
      simpa using hasDerivAt_rot_mul 3 p (-1)
    · simp only [if_true]
      exact ⟨rot 3 p, rot_zero 3 p, range_subset_iff.2 fun s => Or.inr (rot_mem_circle hp s),
        hasDerivAt_rot 3 p⟩

end InstantonFloer.PlaneUnknot
