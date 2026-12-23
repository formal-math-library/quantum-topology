import Canon.Lemmas.KhovanovRozansky.CliffordTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A twist of the cylinder over the ball that turns a torus

The quarter turn `(x, y, z, t) ↦ (-z, y, x, t)` of `ℝ³ × ℝ` carries the torus of
`KhovanovRozansky.CliffordTorus.torus` to another torus, with the roles of the first and the third
coordinate exchanged.  This file gives that torus with its charts and its orientation, and joins
the identity to a map that is the quarter turn near the torus by a smooth family of
diffeomorphisms which do not move the points outside the open cylinder over the unit ball: the
point `(x, y, z, t)` is turned in the plane of `x` and `z` by the angle `s * (π / 2) * b`, where
`b`, a function of `x ^ 2 + z ^ 2`, `y` and `t`, is `1` near both tori and `0` near the boundary
of the cylinder.
-/

open Set Topology

namespace KhovanovRozansky.TorusTwist

open CliffordTorus

/-! ### The quarter turn -/

/-- The quarter turn `(x, y, z, t) ↦ (-z, y, x, t)`, as a linear equivalence. -/
def quarterLin : (((ℝ × ℝ) × ℝ) × ℝ) ≃ₗ[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) where
  toFun q := (((-q.1.2, q.1.1.2), q.1.1.1), q.2)
  invFun q := (((q.1.2, q.1.1.2), -q.1.1.1), q.2)
  map_add' a b := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    show -(a.1.2 + b.1.2) = -a.1.2 + -b.1.2
    ring
  map_smul' c a := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    show -(c * a.1.2) = c * -a.1.2
    ring
  left_inv q := by
    refine Prod.ext (Prod.ext (Prod.ext rfl rfl) ?_) rfl
    show - -q.1.2 = q.1.2
    ring
  right_inv q := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    show - -q.1.1.1 = q.1.1.1
    ring

/-- The quarter turn `(x, y, z, t) ↦ (-z, y, x, t)`. -/
noncomputable def quarter : (((ℝ × ℝ) × ℝ) × ℝ) ≃L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  quarterLin.toContinuousLinearEquiv

theorem quarter_apply (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    quarter q = (((-q.1.2, q.1.1.2), q.1.1.1), q.2) := rfl

theorem quarter_symm_apply (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    quarter.symm q = (((q.1.2, q.1.1.2), -q.1.1.1), q.2) := rfl

/-- The torus turned by a quarter: the product of the circle of radius `1 / 2` in the second and
third coordinates and the circle of radius `1 / 4` about `(0, 1 / 2)` in the first and the
last. -/
def rotTorus : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.2 ^ 2 + q.1.1.2 ^ 2 = 1 / 4 ∧ q.1.1.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}

theorem quarter_symm_mem_torus_iff (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    quarter.symm q ∈ torus ↔ q ∈ rotTorus := by
  rw [quarter_symm_apply]
  show (q.1.2 ^ 2 + q.1.1.2 ^ 2 = 1 / 4 ∧ (-q.1.1.1) ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16) ↔
    (q.1.2 ^ 2 + q.1.1.2 ^ 2 = 1 / 4 ∧ q.1.1.1 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16)
  rw [neg_sq]

theorem quarter_mem_rotTorus_iff (q : ((ℝ × ℝ) × ℝ) × ℝ) : quarter q ∈ rotTorus ↔ q ∈ torus := by
  rw [← quarter_symm_mem_torus_iff, ContinuousLinearEquiv.symm_apply_apply]

/-- The quarter turn carries the torus onto the turned torus. -/
theorem quarter_image_torus : quarter '' torus = rotTorus := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (quarter_mem_rotTorus_iff p).2 hp
  · intro hq
    exact ⟨quarter.symm q, (quarter_symm_mem_torus_iff q).2 hq,
      ContinuousLinearEquiv.apply_symm_apply _ _⟩

/-- The inverse quarter turn carries the turned torus onto the torus. -/
theorem quarter_symm_image_rotTorus : quarter.symm '' rotTorus = torus := by
  have h : (quarter.symm ∘ quarter : (((ℝ × ℝ) × ℝ) × ℝ) → (((ℝ × ℝ) × ℝ) × ℝ)) = id :=
    funext fun p => ContinuousLinearEquiv.symm_apply_apply _ _
  rw [← quarter_image_torus, ← image_comp, h, image_id]

/-- The turned torus is compact. -/
theorem isCompact_rotTorus : IsCompact rotTorus :=
  quarter_image_torus ▸ isCompact_torus.image quarter.continuous

/-- The coordinates of a point of the turned torus are bounded. -/
theorem abs_le_of_mem_rotTorus {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ rotTorus) :
    |q.1.1.1| ≤ 1 / 4 ∧ |q.1.1.2| ≤ 1 / 2 ∧ |q.1.2| ≤ 1 / 2 ∧ |q.2 - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := abs_le_of_mem_torus ((quarter_symm_mem_torus_iff q).2 hq)
  rw [quarter_symm_apply] at h1 h2 h3 h4
  exact ⟨by simpa using h3, h2, h1, h4⟩

/-- Every point of the turned torus has a neighbourhood in it that is homeomorphic to the
plane. -/
theorem exists_chart_rotTorus {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ rotTorus) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty (↥(rotTorus ∩ V) ≃ₜ ℝ × ℝ) := by
  obtain ⟨V, hV, hqV, ⟨e⟩⟩ := exists_chart_torus ((quarter_symm_mem_torus_iff q).2 hq)
  refine ⟨quarter.symm ⁻¹' V, hV.preimage quarter.symm.continuous, hqV, ?_⟩
  refine ⟨(quarter.symm.toHomeomorph.subtype fun q' => ?_).trans e⟩
  show (q' ∈ rotTorus ∧ quarter.symm q' ∈ V) ↔ (quarter.symm q' ∈ torus ∧ quarter.symm q' ∈ V)
  rw [quarter_symm_mem_torus_iff]

/-! ### The orientation of the turned torus -/

/-- The signs of the quarter turn on the four coordinates. -/
def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- The exchange of the first and the third coordinate by the quarter turn. -/
def perm : Fin 4 → Fin 4 := ![2, 1, 0, 3]

/-- The point of the torus that the quarter turn carries to a given point of the turned
torus. -/
noncomputable def back (q : rotTorus) : torus :=
  ⟨quarter.symm q.1, (quarter_symm_mem_torus_iff q.1).2 q.2⟩

theorem back_coe (q : rotTorus) :
    (back q : ((ℝ × ℝ) × ℝ) × ℝ) = (((q.1.1.2, q.1.1.1.2), -q.1.1.1.1), q.1.2) := rfl

theorem continuous_back : Continuous back :=
  (quarter.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem back_injective : Function.Injective back := fun _ _ h =>
  Subtype.ext (quarter.symm.injective (congrArg Subtype.val h))

/-- The tangent cone of the turned torus is the quarter turn of that of the torus. -/
theorem tangentConeAt_rotTorus (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    tangentConeAt ℝ rotTorus q = quarter '' tangentConeAt ℝ torus (quarter.symm q) := by
  have h1 : quarter '' torus = rotTorus := quarter_image_torus
  have h2 : quarter.symm '' rotTorus = torus := quarter_symm_image_rotTorus
  apply Subset.antisymm
  · intro w hw
    have := (quarter.symm.hasFDerivWithinAt (s := rotTorus) (x := q)).mapsTo_tangent_cone hw
    rw [h2] at this
    exact ⟨quarter.symm w, this, ContinuousLinearEquiv.apply_symm_apply _ _⟩
  · rintro w ⟨v, hv, rfl⟩
    have := (quarter.hasFDerivWithinAt (s := torus) (x := quarter.symm q)).mapsTo_tangent_cone hv
    rwa [h1, ContinuousLinearEquiv.apply_symm_apply] at this

/-- The orientation of the turned torus that the quarter turn carries over from the torus. -/
noncomputable def rotOrientation : Khovanov.SurfaceOrientation rotTorus where
  toFun q := fun a b =>
    sgn a * sgn b * CliffordTorus.orientation.toFun (back q) (perm a) (perm b)
  continuous_toFun := by
    refine continuous_pi fun a => continuous_pi fun b => continuous_const.mul ?_
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (CliffordTorus.orientation.continuous_toFun.comp continuous_back))
  exists_frame q := by
    obtain ⟨u, v, hspan, hω, hsum⟩ := CliffordTorus.orientation.exists_frame (back q)
    refine ⟨quarter u, quarter v, ?_, ?_, ?_⟩
    · calc Submodule.span ℝ {quarter u, quarter v}
          = (Submodule.span ℝ {u, v}).map quarterLin.toLinearMap := by
            rw [Submodule.map_span, image_pair]
            rfl
        _ = (Submodule.span ℝ (tangentConeAt ℝ torus (back q).1)).map quarterLin.toLinearMap := by
            rw [hspan]
        _ = Submodule.span ℝ (quarter '' tangentConeAt ℝ torus (quarter.symm q.1)) := by
            rw [Submodule.map_span]
            rfl
        _ = Submodule.span ℝ (tangentConeAt ℝ rotTorus q.1) := by rw [tangentConeAt_rotTorus]
    · rw [hω]
      funext a b
      fin_cases a <;> fin_cases b <;> simp [sgn, perm, quarter_apply] <;> ring
    · rw [← hsum]
      simp [Fin.sum_univ_four, sgn, perm]
      ring
  locally_graph q := by
    have h := CliffordTorus.orientation.locally_graph (back q)
    have hg : Filter.Tendsto (fun r : rotTorus × rotTorus => (back r.1, back r.2)) (𝓝 (q, q))
        (𝓝 (back q, back q)) :=
      ((continuous_back.comp continuous_fst).prodMk
        (continuous_back.comp continuous_snd)).continuousAt
    filter_upwards [hg.eventually h] with r hr hcond
    refine back_injective (hr fun j => ?_)
    have h0 := hcond 0
    have h1 := hcond 1
    have h2 := hcond 2
    have h3 := hcond 3
    simp [Fin.sum_univ_four, sgn, perm] at h0 h1 h2 h3
    fin_cases j <;> simp [Fin.sum_univ_four, back_coe]
    · linear_combination h2
    · linear_combination h1
    · linear_combination -h0
    · linear_combination h3

/-! ### The twist -/

/-- The cut-off of the twist: it is `1` near the torus and the turned torus, and `0` outside a
compact part of the open cylinder over the unit ball. -/
noncomputable def cutoff (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  Real.smoothTransition (8 * (1 / 2 - (q.1.1.1 ^ 2 + q.1.2 ^ 2))) *
    Real.smoothTransition (8 * (1 / 2 - q.1.1.2 ^ 2)) *
      Real.smoothTransition (8 * (q.2 * (1 - q.2)))

/-- The angle by which the twist of parameter `s` turns the point `q`. -/
noncomputable def angle (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ := s * (Real.pi / 2) * cutoff q

/-- The twist of parameter `s`: the point `q` is turned by the angle `angle s q` in the plane of
the first and the third coordinate. -/
noncomputable def twist (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : (((ℝ × ℝ) × ℝ) × ℝ) :=
  (((q.1.1.1 * Real.cos (angle s q) - q.1.2 * Real.sin (angle s q), q.1.1.2),
    q.1.1.1 * Real.sin (angle s q) + q.1.2 * Real.cos (angle s q)), q.2)

theorem cutoff_twist (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : cutoff (twist s q) = cutoff q := by
  have h : (twist s q).1.1.1 ^ 2 + (twist s q).1.2 ^ 2 = q.1.1.1 ^ 2 + q.1.2 ^ 2 := by
    show (q.1.1.1 * Real.cos (angle s q) - q.1.2 * Real.sin (angle s q)) ^ 2 +
      (q.1.1.1 * Real.sin (angle s q) + q.1.2 * Real.cos (angle s q)) ^ 2 = _
    linear_combination (q.1.1.1 ^ 2 + q.1.2 ^ 2) * Real.cos_sq_add_sin_sq (angle s q)
  unfold cutoff
  rw [h]
  rfl

theorem angle_twist (s s' : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : angle s' (twist s q) = angle s' q := by
  rw [angle, cutoff_twist, angle]

/-- The twist of parameter `-s` undoes the twist of parameter `s`. -/
theorem twist_neg_twist (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ) : twist (-s) (twist s q) = q := by
  have ha : angle (-s) (twist s q) = -angle s q := by
    rw [angle_twist, angle, angle]
    ring
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) rfl
  · show (twist s q).1.1.1 * Real.cos (angle (-s) (twist s q)) -
      (twist s q).1.2 * Real.sin (angle (-s) (twist s q)) = q.1.1.1
    rw [ha, Real.cos_neg, Real.sin_neg]
    show (q.1.1.1 * Real.cos (angle s q) - q.1.2 * Real.sin (angle s q)) * Real.cos (angle s q) -
      (q.1.1.1 * Real.sin (angle s q) + q.1.2 * Real.cos (angle s q)) * -Real.sin (angle s q) = _
    linear_combination q.1.1.1 * Real.cos_sq_add_sin_sq (angle s q)
  · show (twist s q).1.1.1 * Real.sin (angle (-s) (twist s q)) +
      (twist s q).1.2 * Real.cos (angle (-s) (twist s q)) = q.1.2
    rw [ha, Real.cos_neg, Real.sin_neg]
    show (q.1.1.1 * Real.cos (angle s q) - q.1.2 * Real.sin (angle s q)) * -Real.sin (angle s q) +
      (q.1.1.1 * Real.sin (angle s q) + q.1.2 * Real.cos (angle s q)) * Real.cos (angle s q) = _
    linear_combination q.1.2 * Real.cos_sq_add_sin_sq (angle s q)

/-- Where the cut-off vanishes the twist does not move the point. -/
theorem twist_of_cutoff_eq_zero {q : ((ℝ × ℝ) × ℝ) × ℝ} (h : cutoff q = 0) (s : ℝ) :
    twist s q = q := by
  have ha : angle s q = 0 := by rw [angle, h, mul_zero]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) rfl
  · show q.1.1.1 * Real.cos (angle s q) - q.1.2 * Real.sin (angle s q) = q.1.1.1
    rw [ha, Real.cos_zero, Real.sin_zero]
    ring
  · show q.1.1.1 * Real.sin (angle s q) + q.1.2 * Real.cos (angle s q) = q.1.2
    rw [ha, Real.cos_zero, Real.sin_zero]
    ring

/-- The twist of parameter `0` is the identity. -/
theorem twist_zero (q : ((ℝ × ℝ) × ℝ) × ℝ) : twist 0 q = q := by
  have ha : angle 0 q = 0 := by rw [angle, zero_mul, zero_mul]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) rfl
  · show q.1.1.1 * Real.cos (angle 0 q) - q.1.2 * Real.sin (angle 0 q) = q.1.1.1
    rw [ha, Real.cos_zero, Real.sin_zero]
    ring
  · show q.1.1.1 * Real.sin (angle 0 q) + q.1.2 * Real.cos (angle 0 q) = q.1.2
    rw [ha, Real.cos_zero, Real.sin_zero]
    ring

/-- Where the cut-off is `1` the twist of parameter `1` is the quarter turn. -/
theorem twist_one_of_cutoff_eq_one {q : ((ℝ × ℝ) × ℝ) × ℝ} (h : cutoff q = 1) :
    twist 1 q = quarter q := by
  have ha : angle 1 q = Real.pi / 2 := by rw [angle, h, one_mul, mul_one]
  rw [quarter_apply]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) rfl
  · show q.1.1.1 * Real.cos (angle 1 q) - q.1.2 * Real.sin (angle 1 q) = -q.1.2
    rw [ha, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · show q.1.1.1 * Real.sin (angle 1 q) + q.1.2 * Real.cos (angle 1 q) = q.1.1.1
    rw [ha, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- Where the cut-off is `1` the twist of parameter `-1` is the inverse quarter turn. -/
theorem twist_neg_one_of_cutoff_eq_one {q : ((ℝ × ℝ) × ℝ) × ℝ} (h : cutoff q = 1) :
    twist (-1) q = quarter.symm q := by
  have ha : angle (-1) q = -(Real.pi / 2) := by rw [angle, h, neg_one_mul, mul_one]
  rw [quarter_symm_apply]
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) rfl
  · show q.1.1.1 * Real.cos (angle (-1) q) - q.1.2 * Real.sin (angle (-1) q) = q.1.2
    rw [ha, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · show q.1.1.1 * Real.sin (angle (-1) q) + q.1.2 * Real.cos (angle (-1) q) = -q.1.1.1
    rw [ha, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- The cut-off vanishes outside the open cylinder over the open unit ball. -/
theorem cutoff_eq_zero {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (h : 1 ≤ q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 ∨ q.2 ≤ 0 ∨ 1 ≤ q.2) : cutoff q = 0 := by
  unfold cutoff
  rcases h with h | h | h
  · by_cases h' : 1 / 2 ≤ q.1.1.2 ^ 2
    · rw [Real.smoothTransition.zero_of_nonpos (x := 8 * (1 / 2 - q.1.1.2 ^ 2)) (by linarith),
        mul_zero, zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos
        (x := 8 * (1 / 2 - (q.1.1.1 ^ 2 + q.1.2 ^ 2))) (by linarith), zero_mul, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 8 * (q.2 * (1 - q.2))) (by nlinarith),
      mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 8 * (q.2 * (1 - q.2))) (by nlinarith),
      mul_zero]

/-- An open set around the torus and the turned torus on which the cut-off is `1`. -/
def nearTori : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.1.1 ^ 2 + q.1.2 ^ 2 < 3 / 8 ∧ q.1.1.2 ^ 2 < 3 / 8 ∧ 1 / 8 < q.2 * (1 - q.2)}

theorem isOpen_nearTori : IsOpen nearTori := by
  have h1 : IsOpen {q : ((ℝ × ℝ) × ℝ) × ℝ | q.1.1.1 ^ 2 + q.1.2 ^ 2 < 3 / 8} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {q : ((ℝ × ℝ) × ℝ) × ℝ | q.1.1.2 ^ 2 < 3 / 8} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {q : ((ℝ × ℝ) × ℝ) × ℝ | 1 / 8 < q.2 * (1 - q.2)} :=
    isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem cutoff_eq_one {q : ((ℝ × ℝ) × ℝ) × ℝ} (h : q ∈ nearTori) : cutoff q = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

theorem torus_subset_nearTori : torus ⊆ nearTori := by
  intro q hq
  obtain ⟨h1, h2⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · show q.1.1.1 ^ 2 + q.1.2 ^ 2 < 3 / 8
    nlinarith [sq_nonneg q.1.1.2, sq_nonneg (q.2 - 1 / 2)]
  · show q.1.1.2 ^ 2 < 3 / 8
    nlinarith [sq_nonneg q.1.1.1]
  · show 1 / 8 < q.2 * (1 - q.2)
    nlinarith [sq_nonneg q.1.2]

theorem rotTorus_subset_nearTori : rotTorus ⊆ nearTori := by
  intro q hq
  obtain ⟨h1, h2⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · show q.1.1.1 ^ 2 + q.1.2 ^ 2 < 3 / 8
    nlinarith [sq_nonneg q.1.1.2, sq_nonneg (q.2 - 1 / 2)]
  · show q.1.1.2 ^ 2 < 3 / 8
    nlinarith [sq_nonneg q.1.2]
  · show 1 / 8 < q.2 * (1 - q.2)
    nlinarith [sq_nonneg q.1.1.1]

/-- The twist is continuously differentiable in the parameter and the point together. -/
theorem contDiff_twist : ContDiff ℝ 1 (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => twist p.1 p.2) := by
  have hst : ContDiff ℝ 1 Real.smoothTransition := by
    exact_mod_cast Real.smoothTransition.contDiff (n := 1)
  have hc : ContDiff ℝ 1 (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => cutoff p.2) := by
    unfold cutoff
    exact ((hst.comp (by fun_prop)).mul (hst.comp (by fun_prop))).mul (hst.comp (by fun_prop))
  have ha : ContDiff ℝ 1 (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => angle p.1 p.2) := by
    unfold angle
    exact (contDiff_fst.mul contDiff_const).mul hc
  unfold twist
  exact ((((contDiff_snd.fst.fst.fst.mul ha.cos).sub (contDiff_snd.fst.snd.mul ha.sin)).prodMk
    contDiff_snd.fst.fst.snd).prodMk ((contDiff_snd.fst.fst.fst.mul ha.sin).add
      (contDiff_snd.fst.snd.mul ha.cos))).prodMk contDiff_snd.snd

theorem contDiff_twist_left (s : ℝ) : ContDiff ℝ 1 (twist s) :=
  contDiff_twist.comp (contDiff_const.prodMk contDiff_id)

theorem continuous_twist : Continuous (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => twist p.1 p.2) :=
  contDiff_twist.continuous

/-- The twist of parameter `s`, a homeomorphism of `ℝ³ × ℝ` with inverse the twist of parameter
`-s`. -/
noncomputable def twistHomeo (s : ℝ) : (((ℝ × ℝ) × ℝ) × ℝ) ≃ₜ (((ℝ × ℝ) × ℝ) × ℝ) where
  toFun := twist s
  invFun := twist (-s)
  left_inv := twist_neg_twist s
  right_inv q := by
    have h := twist_neg_twist (-s) q
    rwa [neg_neg] at h
  continuous_toFun := (contDiff_twist_left s).continuous
  continuous_invFun := (contDiff_twist_left (-s)).continuous

/-- Near the two tori the derivative of the twist of parameter `1` is the quarter turn. -/
theorem fderiv_twist_one {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ nearTori) :
    fderiv ℝ (twist 1) q = (quarter : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ)) := by
  have h : twist 1 =ᶠ[𝓝 q] quarter := by
    filter_upwards [isOpen_nearTori.mem_nhds hq] with p hp
    exact twist_one_of_cutoff_eq_one (cutoff_eq_one hp)
  rw [h.fderiv_eq]
  exact quarter.fderiv

/-- Near the two tori the derivative of the twist of parameter `-1` is the inverse quarter
turn. -/
theorem fderiv_twist_neg_one {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ nearTori) :
    fderiv ℝ (twist (-1)) q = (quarter.symm : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ)) := by
  have h : twist (-1) =ᶠ[𝓝 q] quarter.symm := by
    filter_upwards [isOpen_nearTori.mem_nhds hq] with p hp
    exact twist_neg_one_of_cutoff_eq_one (cutoff_eq_one hp)
  rw [h.fderiv_eq]
  exact quarter.symm.fderiv

/-- The derivative of the twist depends continuously on the parameter and the point. -/
theorem continuous_fderiv_twist :
    Continuous (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => fderiv ℝ (twist p.1) p.2) := by
  have h : ContDiff ℝ 0 (fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => fderiv ℝ (twist p.1) p.2) :=
    ContDiff.fderiv (f := fun p : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => twist p.1) (g := fun p => p.2)
      (m := 1) (n := 0)
      (contDiff_twist.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)
  exact h.continuous

end KhovanovRozansky.TorusTwist
