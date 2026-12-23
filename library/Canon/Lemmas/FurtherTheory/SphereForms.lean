/-
One-forms on the Riemann sphere in its two coordinates.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StatementNotions.EynardOrantin.Chart

/-!
# Forms on the Riemann sphere

A form is given by its coefficient in the coordinate `s` of the plane, and at `∞` by that in
`1 / s`.

## Main definitions

* `FurtherTheory.SphereForms.bergman`: the Bergman kernel of the sphere.

## Main results

* `FurtherTheory.SphereForms.chartCoeff_coe`, `FurtherTheory.SphereForms.chartCoeff_infty`: the
  coefficients of a form in the coordinates.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold OnePoint

namespace FurtherTheory.SphereForms

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The coefficient of a form in the coordinate of the plane. -/
theorem chartCoeff_coe (η : OnePoint ℂ → ℂ) (a z : ℂ) : chartCoeff η (a : OnePoint ℂ) z = η z := by
  have h : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = id :=
    funext fun w => chartZero_coe w
  exact (congrArg (fun d => η z * d) ((congrArg (fun f => deriv f z) h).trans (deriv_id z))).trans
    (mul_one _)

/-- The coefficient of a form in the coordinate at infinity. -/
theorem chartCoeff_infty (η : OnePoint ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    chartCoeff η (∞ : OnePoint ℂ) z = -η (z⁻¹ : ℂ) / z ^ 2 := by
  have h : extChartAt 𝓘(ℂ) ((z⁻¹ : ℂ) : OnePoint ℂ) ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm
      =ᶠ[𝓝 z] Inv.inv := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (congrArg chartZero (sphereInv_coe_of_ne hw)).trans (chartZero_coe _)
  have h1 : (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm z = ((z⁻¹ : ℂ) : OnePoint ℂ) :=
    sphereInv_coe_of_ne hz
  rw [chartCoeff, h1, h.deriv_eq, deriv_inv]
  ring

/-- The coordinate of a point of the plane. -/
theorem extChartAt_coe (a : ℂ) : extChartAt 𝓘(ℂ) (a : OnePoint ℂ) (a : OnePoint ℂ) = a :=
  chartZero_coe a

/-- The coordinate of infinity. -/
theorem extChartAt_infty : extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 :=
  (congrArg chartZero sphereInv_infty).trans (chartZero_coe 0)

/-- The coefficient at infinity itself. -/
theorem chartCoeff_infty_zero (η : OnePoint ℂ → ℂ) : chartCoeff η (∞ : OnePoint ℂ) 0 = η ∞ := by
  simpa only [extChartAt_infty] using chartCoeff_self η (∞ : OnePoint ℂ)

/-- The Bergman kernel `ds dt / (s - t)²`. -/
def bergman (p q : OnePoint ℂ) : ℂ :=
  p.elim (q.elim 0 fun _ => -1) fun s => q.elim (-1) fun t => 1 / (s - t) ^ 2

/-- The Bergman kernel with one point in the coordinate at infinity. -/
theorem chartCoeff_bergman_infty (t z : ℂ) :
    chartCoeff (bergman t) (∞ : OnePoint ℂ) z = -1 / (1 - t * z) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [chartCoeff_infty_zero]
    simp [bergman]
  · rw [chartCoeff_infty _ hz]
    show -(1 / (t - z⁻¹) ^ 2) / z ^ 2 = _
    rw [show 1 - t * z = -(t - z⁻¹) * z by field_simp; ring, mul_pow, neg_sq, neg_div', div_div]

/-- The Bergman kernel is symmetric. -/
theorem bergman_symm (p q : OnePoint ℂ) : bergman p q = bergman q p := by
  induction p using OnePoint.rec <;> induction q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · exact congrArg (1 / ·) (sub_sq_comm _ _)

/-- It has no pole off the diagonal. -/
theorem analyticAt_bergman {p q : OnePoint ℂ} (h : p ≠ q) :
    AnalyticAt ℂ (chartCoeff (bergman q) p) (extChartAt 𝓘(ℂ) p p) := by
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      rw [funext (chartCoeff_bergman_infty b), extChartAt_infty]
      exact AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)
  | coe a =>
    rw [funext (chartCoeff_coe _ a), extChartAt_coe]
    induction q using OnePoint.rec with
    | infty => exact analyticAt_const
    | coe b =>
      refine AnalyticAt.div (f := fun _ => (1 : ℂ)) (g := fun z => (b - z) ^ 2) (by fun_prop)
        (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 ?_))
      rintro rfl
      exact h rfl

/-- It has a double pole on the diagonal. -/
theorem bergman_diagonal (q : OnePoint ℂ) : ∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q) ∧
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) q q),
      chartCoeff (bergman q) q z = 1 / (z - extChartAt 𝓘(ℂ) q q) ^ 2 + h z := by
  refine ⟨0, analyticAt_const, ?_⟩
  induction q using OnePoint.rec with
  | infty =>
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞)
    rw [extChartAt_infty] at hz ⊢
    rw [chartCoeff_infty _ hz]
    simp [bergman]
  | coe b =>
    refine Eventually.of_forall fun z => ?_
    rw [extChartAt_coe, chartCoeff_coe, Pi.zero_apply, add_zero]
    exact congrArg (1 / ·) (sub_sq_comm _ _)

/-- It is normalised on the empty basis. -/
theorem isNormalised {A B : Fin 0 → ℝ → OnePoint ℂ} (h : IsMarking A B) : IsNormalised h bergman :=
  ⟨bergman_symm, fun _ _ => analyticAt_bergman, bergman_diagonal, fun i => i.elim0⟩

end FurtherTheory.SphereForms

end
