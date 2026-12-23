/-
Smoothness of the product of a smooth one-form with a smooth form.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Gauge.CovariantSquare

/-!
# The wedge product with a smooth one-form

## Main results

* `Manifold.IsSmoothForm.wedgeOne`: the wedge of a smooth one-form and a smooth form is smooth.
-/

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

set_option maxSynthPendingDepth 3 in
/-- In each chart the product is a bounded bilinear expression in the two factors. -/
theorem IsSmoothForm.wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) :
    IsSmoothForm I (Manifold.wedgeOne I B α β) := fun x₀ =>
  (((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V₃).contDiff.comp_contDiffOn
    (((wedgeOneCurried (E := E) (k := k) B).contDiff.comp_contDiffOn (hα x₀)).clm_apply
      (hβ x₀)))).congr fun z _ => by
    rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
    rfl

end FurtherProofs.RationalSurgery.Manifold
