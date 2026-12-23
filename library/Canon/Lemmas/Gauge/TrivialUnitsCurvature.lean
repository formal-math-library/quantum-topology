import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The curvature of the forms `unitsForm A` on the trivial bundle of units

For a complete normed algebra `R` and a normed space `B`, the total space of the trivial principal
bundle of the units of `R` over `B` is the product `B × Rˣ`, an open subset of the normed space
`B × R` through its single chart.

* `PrincipalBundle.extChartAt_trivialUnits`, `PrincipalBundle.extChartAt_symm_trivialUnits`,
  `PrincipalBundle.mfderivWithin_extChartAt_symm_trivialUnits`: the chart is the inclusion in
  `B × R`, and its inverse has the identity as derivative.
* `PrincipalBundle.unitsFormChart A`: the expression `(u, w) ↦ y₂⁻¹ w + y₂⁻¹ (A y₁ u) y₂` of
  `unitsFormAt A` in the chart, a function on `B × R`; it is differentiable at the points over
  which `A` is (`PrincipalBundle.differentiableAt_unitsFormChart`).
* `PrincipalBundle.extDeriv_unitsFormChart_add`: the structure equation in the chart,
  `dΦ + Φ ∧ Φ = a⁻¹ (dA + A ∧ A) a` at `(b, a)`.
* `PrincipalBundle.extDeriv_unitsFormChart_sub`: the exterior derivative at `(b, a)` of the
  difference `(u, w) ↦ y₂⁻¹ (η y₁ u) y₂` of the chart expressions of `unitsFormAt η` and
  `unitsFormAt 0`, and `PrincipalBundle.extDeriv_unitsFormChart_sub_add`: its covariant exterior
  derivative `dΨ + Φ ∧ Ψ + Ψ ∧ Φ = a⁻¹ (dη + A ∧ η + η ∧ A) a`.
-/

open scoped Manifold ContDiff Topology
open Set Bundle MulOpposite

universe u

namespace PrincipalBundle

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The chart of the product `B × Rˣ` is the inclusion in `B × R`. -/
theorem extChartAt_trivialUnits (p q : B × Rˣ) :
    extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p q = (q.1, (q.2 : R)) := rfl

/-- The inverse of the chart of `B × Rˣ` takes a point of `B × Rˣ`, seen in `B × R`, back to
itself. -/
theorem extChartAt_symm_trivialUnits (p q : B × Rˣ) :
    (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p).symm (q.1, (q.2 : R)) = q := by
  have h := (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p).left_inv (x := q) (by
    rw [extChartAt_source, chartAt_prod_units_source]; trivial)
  exact h

/-- The inverse of the chart of `B × Rˣ` has the identity as derivative at every point. -/
theorem mfderivWithin_extChartAt_symm_trivialUnits (p q : B × Rˣ) :
    mfderivWithin 𝓘(ℝ, B × R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (extChartAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p).symm (range (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
      (q.1, (q.2 : R)) = ContinuousLinearMap.id ℝ (B × R) :=
  mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (x := q)

/-- The form `(u, w) ↦ y₂⁻¹ w + y₂⁻¹ (A y₁ u) y₂` at a point `y` of the normed space `B × R`, with
`Ring.inverse` for the inverse: the expression of `unitsFormAt A` in the chart of `B × Rˣ`. -/
noncomputable def unitsFormChart (A : B → B →L[ℝ] R) (y : B × R) : B × R →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R (Ring.inverse y.2)).comp (ContinuousLinearMap.snd ℝ B R) +
    ((ContinuousLinearMap.mul ℝ R (Ring.inverse y.2)).comp
      ((ContinuousLinearMap.mul ℝ R).flip y.2)).comp
        ((A y.1).comp (ContinuousLinearMap.fst ℝ B R))

omit [CompleteSpace R] in
/-- The value of `unitsFormChart A` at `y` on `(u, w)` is `y₂⁻¹ w + y₂⁻¹ (A y₁ u) y₂`. -/
theorem unitsFormChart_apply (A : B → B →L[ℝ] R) (y v : B × R) :
    unitsFormChart A y v = Ring.inverse y.2 * v.2 + Ring.inverse y.2 * (A y.1 v.1 * y.2) :=
  rfl

omit [CompleteSpace R] in
/-- At a point of `B × Rˣ`, the chart expression is `unitsFormAt A`. -/
theorem unitsFormChart_coe (A : B → B →L[ℝ] R) (q : B × Rˣ) :
    unitsFormChart A (q.1, (q.2 : R)) = unitsFormAt A q := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [unitsFormChart_apply, unitsFormAt_apply, Ring.inverse_unit]

/-- The derivative at `(b, a)` of the value of the chart expression on a fixed vector `c`, for
`A` differentiable at `b` with derivative `A'`. -/
theorem hasFDerivAt_unitsFormChart_apply {A : B → B →L[ℝ] R} {b : B} {A' : B →L[ℝ] B →L[ℝ] R}
    (hA : HasFDerivAt A A' b) (a : Rˣ) (c : B × R) :
    ∃ L : B × R →L[ℝ] R, HasFDerivAt (fun y : B × R ↦ unitsFormChart A y c) L (b, (a : R)) ∧
      ∀ v : B × R, L v = -(↑a⁻¹ * v.2 * ↑a⁻¹) * c.2 - ↑a⁻¹ * v.2 * ↑a⁻¹ * (A b c.1 * a) +
        ↑a⁻¹ * (A' v.1 c.1 * a) + ↑a⁻¹ * (A b c.1 * v.2) := by
  have h_snd : HasFDerivAt (fun y : B × R ↦ y.2) (ContinuousLinearMap.snd ℝ B R) (b, (a : R)) :=
    hasFDerivAt_snd
  have h_inv : HasFDerivAt (fun y : B × R ↦ Ring.inverse y.2)
      ((-ContinuousLinearMap.mulLeftRight ℝ R ↑a⁻¹ ↑a⁻¹).comp (ContinuousLinearMap.snd ℝ B R))
      (b, (a : R)) :=
    HasFDerivAt.comp (g := Ring.inverse) (b, (a : R)) (hasFDerivAt_ringInverse a) h_snd
  have h_fst : HasFDerivAt (fun y : B × R ↦ y.1) (ContinuousLinearMap.fst ℝ B R) (b, (a : R)) :=
    hasFDerivAt_fst
  have h_A : HasFDerivAt (fun y : B × R ↦ A y.1 c.1)
      ((ContinuousLinearMap.apply ℝ R c.1).comp (A'.comp (ContinuousLinearMap.fst ℝ B R)))
      (b, (a : R)) :=
    (ContinuousLinearMap.apply ℝ R c.1).hasFDerivAt.comp (b, (a : R))
      (HasFDerivAt.comp (g := A) (b, (a : R)) hA h_fst)
  have h_prod := h_A.mul' h_snd
  have h1 := h_inv.mul_const' c.2
  have h2 := h_inv.mul' h_prod
  refine ⟨_, h1.add h2, fun v ↦ ?_⟩
  simp
  abel

/-- The chart expression of `unitsFormAt A` is differentiable at a point over a point of
differentiability of `A`. -/
theorem differentiableAt_unitsFormChart {A : B → B →L[ℝ] R} {b : B}
    (hA : DifferentiableAt ℝ A b) (a : Rˣ) :
    DifferentiableAt ℝ (unitsFormChart A) (b, (a : R)) := by
  have h_inv : DifferentiableAt ℝ (fun y : B × R ↦ Ring.inverse y.2) (b, (a : R)) :=
    DifferentiableAt.comp (g := Ring.inverse) (b, (a : R))
      (differentiableAt_inverse a.isUnit) differentiableAt_snd
  have h_A : DifferentiableAt ℝ (fun y : B × R ↦ A y.1) (b, (a : R)) :=
    DifferentiableAt.comp (g := A) (b, (a : R)) hA differentiableAt_fst
  have h1 : DifferentiableAt ℝ
      (fun y : B × R ↦ ContinuousLinearMap.mul ℝ R (Ring.inverse y.2)) (b, (a : R)) :=
    (ContinuousLinearMap.mul ℝ R).differentiableAt.comp (b, (a : R)) h_inv
  have h2 : DifferentiableAt ℝ
      (fun y : B × R ↦ (ContinuousLinearMap.mul ℝ R).flip y.2) (b, (a : R)) :=
    (ContinuousLinearMap.mul ℝ R).flip.differentiableAt.comp (b, (a : R)) differentiableAt_snd
  exact (h1.clm_comp (differentiableAt_const _)).add
    ((h1.clm_comp h2).clm_comp (h_A.clm_comp (differentiableAt_const _)))

omit [CompleteSpace R] in
/-- The product of two values of `unitsFormChart A` at a point `(b, a)` with `a` a unit. -/
theorem unitsFormChart_mul (A : B → B →L[ℝ] R) (b : B) (a : Rˣ) (v w : B × R) :
    unitsFormChart A (b, (a : R)) v * unitsFormChart A (b, (a : R)) w =
      ↑a⁻¹ * v.2 * ↑a⁻¹ * w.2 + ↑a⁻¹ * v.2 * ↑a⁻¹ * (A b w.1 * a) + ↑a⁻¹ * (A b v.1 * w.2) +
        ↑a⁻¹ * (A b v.1 * A b w.1 * a) := by
  rw [unitsFormChart_apply, unitsFormChart_apply, Ring.inverse_unit]
  have e : (a : R) * ↑a⁻¹ = 1 := a.mul_inv
  calc (↑a⁻¹ * v.2 + ↑a⁻¹ * (A b v.1 * a)) * (↑a⁻¹ * w.2 + ↑a⁻¹ * (A b w.1 * a))
      = ↑a⁻¹ * v.2 * ↑a⁻¹ * w.2 + ↑a⁻¹ * v.2 * ↑a⁻¹ * (A b w.1 * a) +
          ↑a⁻¹ * A b v.1 * ((a : R) * ↑a⁻¹) * w.2 +
          ↑a⁻¹ * A b v.1 * ((a : R) * ↑a⁻¹) * (A b w.1 * a) := by noncomm_ring
    _ = _ := by
      rw [e]
      noncomm_ring

/-- The curvature of the chart expression of `unitsFormAt A`: at a point `(b, a)` with `a` a
unit, `dΦ + Φ ∧ Φ = a⁻¹ (dA + A ∧ A) a`, where the right-hand side only sees the components of
the vectors along `B`. -/
theorem extDeriv_unitsFormChart_add {A : B → B →L[ℝ] R} {b : B} {A' : B →L[ℝ] B →L[ℝ] R}
    (hA : HasFDerivAt A A' b) (a : Rˣ) (v w : B × R) :
    extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y)) (b, (a : R)) ![v, w] +
      (unitsFormChart A (b, (a : R)) v * unitsFormChart A (b, (a : R)) w -
        unitsFormChart A (b, (a : R)) w * unitsFormChart A (b, (a : R)) v) =
      ↑a⁻¹ * (A' v.1 w.1 - A' w.1 v.1 + (A b v.1 * A b w.1 - A b w.1 * A b v.1)) * a := by
  have hω : DifferentiableAt ℝ (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R
      (0 : Fin 1) (unitsFormChart A y)) (b, (a : R)) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B × R) (F := R)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp (b, (a : R))
        (differentiableAt_unitsFormChart hA.differentiableAt a)
  obtain ⟨Lw, hLw, eLw⟩ := hasFDerivAt_unitsFormChart_apply hA a w
  obtain ⟨Lv, hLv, eLv⟩ := hasFDerivAt_unitsFormChart_apply hA a v
  have h0 : extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R
      (0 : Fin 1) (unitsFormChart A y)) (b, (a : R)) ![v, w] = Lw v - Lv w := by
    rw [extDeriv_apply hω, Fin.sum_univ_two]
    have e0 : (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y) ((0 : Fin 2).removeNth ![v, w])) = fun y ↦ unitsFormChart A y w := by
      funext y
      rfl
    have e1 : (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart A y) ((1 : Fin 2).removeNth ![v, w])) = fun y ↦ unitsFormChart A y v := by
      funext y
      rfl
    rw [e0, e1, hLw.fderiv, hLv.fderiv]
    simp [sub_eq_add_neg]
  rw [h0, eLw, eLv, unitsFormChart_mul, unitsFormChart_mul]
  noncomm_ring

/-- The derivative at `(b, a)` of the value on a fixed vector `c` of the difference of the chart
expressions of `unitsFormAt η` and of `unitsFormAt 0`, the form `(u, w) ↦ y₂⁻¹ (η y₁ u) y₂`. -/
theorem hasFDerivAt_unitsFormChart_sub_apply {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (a : Rˣ) (c : B × R) :
    ∃ L : B × R →L[ℝ] R,
      HasFDerivAt (fun y : B × R ↦ (unitsFormChart η y - unitsFormChart 0 y) c) L (b, (a : R)) ∧
      ∀ v : B × R, L v = -(↑a⁻¹ * v.2 * ↑a⁻¹ * (η b c.1 * a)) + ↑a⁻¹ * (η' v.1 c.1 * a) +
        ↑a⁻¹ * (η b c.1 * v.2) := by
  obtain ⟨L, hL, eL⟩ := hasFDerivAt_unitsFormChart_apply hη a c
  obtain ⟨L0, hL0, eL0⟩ := hasFDerivAt_unitsFormChart_apply
    (hasFDerivAt_const (0 : B →L[ℝ] R) b) a c
  refine ⟨L - L0, hL.sub hL0, fun v ↦ ?_⟩
  rw [sub_apply, eL, eL0]
  simp
  abel

omit [CompleteSpace R] in
/-- The value at `(b, a)` of the difference of the chart expressions of `unitsFormAt η` and of
`unitsFormAt 0` is `(u, w) ↦ a⁻¹ (η b u) a`. -/
theorem unitsFormChart_sub_apply (η : B → B →L[ℝ] R) (b : B) (a : Rˣ) (v : B × R) :
    (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) v = ↑a⁻¹ * (η b v.1 * a) := by
  rw [sub_apply, unitsFormChart_apply, unitsFormChart_apply, Ring.inverse_unit]
  simp

/-- The difference of the chart expressions of `unitsFormAt η` and of `unitsFormAt 0` is
differentiable at a point over a point of differentiability of `η`. -/
theorem differentiableAt_unitsFormChart_sub {η : B → B →L[ℝ] R} {b : B}
    (hη : DifferentiableAt ℝ η b) (a : Rˣ) :
    DifferentiableAt ℝ (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R
      (0 : Fin 1) (unitsFormChart η y - unitsFormChart 0 y)) (b, (a : R)) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B × R) (F := R)
    (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp (b, (a : R))
      ((differentiableAt_unitsFormChart hη a).sub
        (differentiableAt_unitsFormChart (differentiableAt_const (0 : B →L[ℝ] R)) a))

/-- The exterior derivative at a point `(b, a)`, with `a` a unit, of the form
`Ψ = (u, w) ↦ y₂⁻¹ (η y₁ u) y₂`, the difference of the chart expressions of `unitsFormAt η` and
of `unitsFormAt 0`. -/
theorem extDeriv_unitsFormChart_sub {η : B → B →L[ℝ] R} {b : B} {η' : B →L[ℝ] B →L[ℝ] R}
    (hη : HasFDerivAt η η' b) (a : Rˣ) (v w : B × R) :
    extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart η y - unitsFormChart 0 y)) (b, (a : R)) ![v, w] =
      ↑a⁻¹ * (η' v.1 w.1 - η' w.1 v.1) * a +
        (↑a⁻¹ * (η b w.1 * v.2) - ↑a⁻¹ * v.2 * ↑a⁻¹ * (η b w.1 * a)) -
        (↑a⁻¹ * (η b v.1 * w.2) - ↑a⁻¹ * w.2 * ↑a⁻¹ * (η b v.1 * a)) := by
  obtain ⟨Lw, hLw, eLw⟩ := hasFDerivAt_unitsFormChart_sub_apply hη a w
  obtain ⟨Lv, hLv, eLv⟩ := hasFDerivAt_unitsFormChart_sub_apply hη a v
  rw [extDeriv_apply (differentiableAt_unitsFormChart_sub hη.differentiableAt a), Fin.sum_univ_two]
  have e0 : (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
      (unitsFormChart η y - unitsFormChart 0 y) ((0 : Fin 2).removeNth ![v, w])) =
      fun y ↦ (unitsFormChart η y - unitsFormChart 0 y) w := by
    funext y
    rfl
  have e1 : (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
      (unitsFormChart η y - unitsFormChart 0 y) ((1 : Fin 2).removeNth ![v, w])) =
      fun y ↦ (unitsFormChart η y - unitsFormChart 0 y) v := by
    funext y
    rfl
  rw [e0, e1, hLw.fderiv, hLv.fderiv]
  simp only [Fin.val_zero, pow_zero, Matrix.cons_val_zero, one_smul, Fin.val_one, pow_one,
    Matrix.cons_val_one, neg_smul]
  rw [eLw, eLv]
  noncomm_ring

/-- The covariant exterior derivative in the chart: for the chart expression `Φ` of
`unitsFormAt A` and the form `Ψ = (u, w) ↦ y₂⁻¹ (η y₁ u) y₂`, at a point `(b, a)` with `a` a unit,
`dΨ + Φ ∧ Ψ + Ψ ∧ Φ = a⁻¹ (dη + A ∧ η + η ∧ A) a`, where the right-hand side only sees the
components of the vectors along `B`. -/
theorem extDeriv_unitsFormChart_sub_add (A : B → B →L[ℝ] R) {η : B → B →L[ℝ] R} {b : B}
    {η' : B →L[ℝ] B →L[ℝ] R} (hη : HasFDerivAt η η' b) (a : Rˣ) (v w : B × R) :
    extDeriv (fun y : B × R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (B × R) R (0 : Fin 1)
        (unitsFormChart η y - unitsFormChart 0 y)) (b, (a : R)) ![v, w] +
      ((unitsFormChart A (b, (a : R)) v *
            (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) w -
          (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) w *
            unitsFormChart A (b, (a : R)) v) -
        (unitsFormChart A (b, (a : R)) w *
            (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) v -
          (unitsFormChart η (b, (a : R)) - unitsFormChart 0 (b, (a : R))) v *
            unitsFormChart A (b, (a : R)) w)) =
      ↑a⁻¹ * (η' v.1 w.1 - η' w.1 v.1 + (A b v.1 * η b w.1 - η b w.1 * A b v.1) -
        (A b w.1 * η b v.1 - η b v.1 * A b w.1)) * a := by
  have e : (a : R) * ↑a⁻¹ = 1 := a.mul_inv
  rw [extDeriv_unitsFormChart_sub hη, unitsFormChart_sub_apply, unitsFormChart_sub_apply,
    unitsFormChart_apply, unitsFormChart_apply, Ring.inverse_unit]
  simp only
  have k1 : ∀ x y : R, (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) * (↑a⁻¹ : R) =
      ↑a⁻¹ * x * ↑a⁻¹ + ↑a⁻¹ * y := by
    intro x y
    calc (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) * (↑a⁻¹ : R)
        = ↑a⁻¹ * x * ↑a⁻¹ + ↑a⁻¹ * y * ((a : R) * ↑a⁻¹) := by noncomm_ring
      _ = _ := by rw [e, mul_one]
  have k2 : ∀ x y z : R, (↑a⁻¹ : R) * (z * a) * (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) =
      ↑a⁻¹ * z * x + ↑a⁻¹ * z * y * a := by
    intro x y z
    calc (↑a⁻¹ : R) * (z * a) * (↑a⁻¹ * x + ↑a⁻¹ * (y * a))
        = ↑a⁻¹ * z * ((a : R) * ↑a⁻¹) * x + ↑a⁻¹ * z * ((a : R) * ↑a⁻¹) * y * a := by
          noncomm_ring
      _ = _ := by rw [e, mul_one]
  have k3 : ∀ x y z : R, (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) * ((↑a⁻¹ : R) * (z * a)) =
      ↑a⁻¹ * x * ↑a⁻¹ * z * a + ↑a⁻¹ * y * z * a := by
    intro x y z
    calc (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) * ((↑a⁻¹ : R) * (z * a))
        = (↑a⁻¹ * x + ↑a⁻¹ * (y * a)) * ↑a⁻¹ * z * a := by noncomm_ring
      _ = _ := by
        rw [k1]
        noncomm_ring
  rw [k2, k2, k3, k3]
  noncomm_ring

end PrincipalBundle
