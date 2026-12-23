/-
Vector fields and frames on space that fit to finitely many moving curves.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneCurve

/-!
# Tubes around moving curves

Finitely many moving curves in space have disjoint tubes in which each curve has an equation with
values in the complex numbers.  A vector field without zeros that is nowhere opposite to the curves
can be changed in the tubes so that it is the velocity of the curves near them.

## Main definitions and results

* `TubeSystem ι κ`: curves with disjoint tubes and a vector field.
* `TubeSystem.field`, `TubeSystem.slope`: the changed field and the slope of the height.
* `TubeSystem.field_ne_zero`: the changed field has no zeros.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {ι κ : Type*}

/-- The equation of the moving curves with values in the complex numbers. -/
def PlaneCurve.zeta (C : PlaneCurve ι) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨p 2 - C.height (Diagram.vertProj p), -C.equation τ (Diagram.vertProj p)⟩

/-- Finitely many moving curves with tubes of the radius `√size`, which are disjoint and lie in the
ball of the given radius, and a vector field that is upwards outside this ball and nowhere opposite
to the velocity of a curve in its tube. -/
structure TubeSystem (ι κ : Type*) [Fintype ι] where
  /-- The curves. -/
  curve : κ → PlaneCurve ι
  /-- The vector field. -/
  side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The square of the radius of the tubes. -/
  size : ℝ
  /-- The radius of the ball. -/
  radius : ℝ
  size_pos : 0 < size
  radius_nonneg : 0 ≤ radius
  contDiff_equation : ∀ j, ContDiff ℝ ∞ (Function.uncurry (curve j).equation)
  contDiff_rate : ∀ j, ContDiff ℝ ∞ (Function.uncurry (curve j).rate)
  contDiff_height : ∀ j, ContDiff ℝ ∞ (curve j).height
  contDiff_side : ContDiff ℝ ∞ side
  eq_of_lt : ∀ τ p j k, ‖(curve j).zeta τ p‖ ^ 2 < size → ‖(curve k).zeta τ p‖ ^ 2 < size → j = k
  side_ne_zero : ∀ p, side p ≠ 0
  velocity_ne : ∀ j τ p, ‖(curve j).zeta τ p‖ ^ 2 < size → ∀ r : ℝ, 0 ≤ r →
    (curve j).velocity τ (Diagram.vertProj p) ≠ -(r • side p)
  far : ∀ p, radius ≤ ‖p‖ → side p = EuclideanSpace.single 2 1 ∧
    ∀ j τ, size ≤ ‖(curve j).zeta τ p‖ ^ 2

namespace TubeSystem

variable [Fintype ι] [Fintype κ] (T : TubeSystem ι κ)

/-- The function that is `1` in the tube of the size divided by `m` and `0` outside the tube of
twice this size. -/
def weight (m : ℝ) (j : κ) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 - m * ‖(T.curve j).zeta τ p‖ ^ 2 / T.size)

/-- The vector field, changed to the velocities of the curves near them. -/
def field (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - ∑ j, T.weight 2 j τ p) • T.side p +
    ∑ j, T.weight 2 j τ p • (T.curve j).velocity τ (Diagram.vertProj p)

/-- The differential of the height of the curves near them, and `0` far from them. -/
def slope (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ∑ j, T.weight 2 j τ p • fderiv ℝ (T.curve j).height (Diagram.vertProj p)

omit [Fintype κ] in
/-- The complex equation is smooth. -/
theorem contDiff_zeta (j : κ) : ContDiff ℝ ∞ (Function.uncurry (T.curve j).zeta) := by
  have h1 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => q.2 2 :=
    (contDiff_euclidean.1 contDiff_id 2).comp contDiff_snd
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((h2.sub ((T.contDiff_height j).comp h1)).prodMk
      ((T.contDiff_equation j).comp (contDiff_fst.prodMk h1)).neg)

omit [Fintype κ] in
/-- The weights are smooth. -/
theorem contDiff_weight (m : ℝ) (j : κ) : ContDiff ℝ ∞ (Function.uncurry (T.weight m j)) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul ((T.contDiff_zeta j).norm_sq ℝ)).div_const _))

omit [Fintype κ] in
/-- The velocity of a curve is smooth. -/
theorem contDiff_velocity (j : κ) : ContDiff ℝ ∞
    fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      (T.curve j).velocity q.1 (Diagram.vertProj q.2) := by
  have h1 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ ((T.curve j).equation q.1) (Diagram.vertProj q.2) :=
    ContDiff.fderiv (f := fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => (T.curve j).equation q.1)
      ((T.contDiff_equation j).comp (contDiff_fst.fst.prodMk contDiff_snd)) h1 (by simp)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact h2.clm_apply contDiff_const
  · exact (h2.clm_apply contDiff_const).neg
  · exact (T.contDiff_rate j).comp (contDiff_fst.prodMk h1)

/-- The changed field is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ (Function.uncurry T.field) :=
  ((contDiff_const.sub (ContDiff.sum fun j _ => T.contDiff_weight _ j)).smul
    (T.contDiff_side.comp contDiff_snd)).add
      (ContDiff.sum fun j _ => (T.contDiff_weight _ j).smul (T.contDiff_velocity j))

/-- The slope is smooth. -/
theorem contDiff_slope : ContDiff ℝ ∞ (Function.uncurry T.slope) :=
  ContDiff.sum fun j _ => (T.contDiff_weight _ j).smul
    (((T.contDiff_height j).fderiv_right (by simp)).comp
      (Diagram.vertProjL.contDiff.comp contDiff_snd))

variable {T}

omit [Fintype κ] in
/-- Near a curve its weight is `1`. -/
theorem weight_of_le {m : ℝ} {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : m * ‖(T.curve j).zeta τ p‖ ^ 2 ≤ T.size) : T.weight m j τ p = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (div_le_one T.size_pos).2 h
  linarith

omit [Fintype κ] in
/-- Far from a curve its weight is `0`. -/
theorem weight_of_ge {m : ℝ} {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 2 * T.size ≤ m * ‖(T.curve j).zeta τ p‖ ^ 2) : T.weight m j τ p = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := (le_div_iff₀ T.size_pos).2 h
  linarith

/-- In a tube only its own curve counts. -/
theorem sum_weight_smul {F : Type*} [AddCommGroup F] [Module ℝ F] {m : ℝ} (hm : 2 ≤ m)
    (f : κ → F) {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖(T.curve j).zeta τ p‖ ^ 2 < T.size) :
    ∑ k, T.weight m k τ p • f k = T.weight m j τ p • f j := by
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
  have h1 := not_lt.1 fun h' => hk (T.eq_of_lt τ p k j h' h)
  rw [weight_of_ge (mul_le_mul hm h1 T.size_pos.le (by linarith)), zero_smul]

/-- In a tube only the weight of its own curve counts. -/
theorem sum_weight {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖(T.curve j).zeta τ p‖ ^ 2 < T.size) :
    ∑ k, T.weight 2 k τ p = T.weight 2 j τ p := by
  simpa using sum_weight_smul le_rfl (fun _ => (1 : ℝ)) h

/-- Outside the tubes the field is not changed. -/
theorem field_of_ge {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ j, T.size ≤ ‖(T.curve j).zeta τ p‖ ^ 2) : T.field τ p = T.side p := by
  have h0 (j : κ) : T.weight 2 j τ p = 0 :=
    weight_of_ge (mul_le_mul_of_nonneg_left (h j) two_pos.le)
  simp [field, h0]

/-- Outside the tubes the slope is `0`. -/
theorem slope_of_ge {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ j, T.size ≤ ‖(T.curve j).zeta τ p‖ ^ 2) : T.slope τ p = 0 := by
  have h0 (j : κ) : T.weight 2 j τ p = 0 :=
    weight_of_ge (mul_le_mul_of_nonneg_left (h j) two_pos.le)
  simp [slope, h0]

/-- **The changed field has no zeros.** -/
theorem field_ne_zero (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : T.field τ p ≠ 0 := by
  by_cases h : ∃ j, ‖(T.curve j).zeta τ p‖ ^ 2 < T.size
  · obtain ⟨j, hj⟩ := h
    rw [field, sum_weight hj, sum_weight_smul le_rfl _ hj]
    set w := T.weight 2 j τ p
    have h0 : 0 ≤ w := Real.smoothTransition.nonneg _
    have h1 : w ≤ 1 := Real.smoothTransition.le_one _
    intro h2
    rcases h0.eq_or_lt with h3 | h3
    · rw [← h3] at h2
      exact T.side_ne_zero p (by simpa using h2)
    · refine T.velocity_ne j τ p hj (w⁻¹ * (1 - w)) (by
        have := sub_nonneg.2 h1
        positivity) ?_
      have h4 := congrArg (fun v => w⁻¹ • v) h2
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h3.ne', one_smul, smul_zero] at h4
      exact eq_neg_of_add_eq_zero_right h4
  · rw [field_of_ge fun j => not_lt.1 fun hj => h ⟨j, hj⟩]
    exact T.side_ne_zero p

/-- Near a curve the changed field is its velocity. -/
theorem field_of_le {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 2 * ‖(T.curve j).zeta τ p‖ ^ 2 ≤ T.size) :
    T.field τ p = (T.curve j).velocity τ (Diagram.vertProj p) := by
  have h1 : ‖(T.curve j).zeta τ p‖ ^ 2 < T.size := by linarith [T.size_pos]
  rw [field, sum_weight h1, sum_weight_smul le_rfl _ h1, weight_of_le h]
  simp

/-- Near a curve the slope is that of its height. -/
theorem slope_of_le {j : κ} {τ : ι → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : 2 * ‖(T.curve j).zeta τ p‖ ^ 2 ≤ T.size) :
    T.slope τ p = fderiv ℝ (T.curve j).height (Diagram.vertProj p) := by
  have h1 : ‖(T.curve j).zeta τ p‖ ^ 2 < T.size := by linarith [T.size_pos]
  refine (sum_weight_smul le_rfl
    (fun j => fderiv ℝ (T.curve j).height (Diagram.vertProj p)) h1).trans ?_
  rw [weight_of_le h, one_smul]

end TubeSystem

end FurtherProofs.SingularCube
