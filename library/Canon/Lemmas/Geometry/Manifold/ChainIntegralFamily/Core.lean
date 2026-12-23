/-
Integrals over chains of families of forms that depend smoothly on parameters.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth families of forms

* `Manifold.IsSmoothFormFamily`: a family of forms is smooth when, read in the chart at each point,
  it is smooth in the parameter and the coordinates together.
* `Manifold.IsSmoothFormFamily.isSmoothForm`: each form of a smooth family is smooth.
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A family of forms is smooth when, read in the chart at each point, it is smooth in the
parameter and the coordinates together. -/
def IsSmoothFormFamily (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞ (fun z : V × E => formInChartB I x₀ (β z.1) z.2)
    (univ ×ˢ (extChartAt I x₀).target)

namespace IsSmoothFormFamily

variable {β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- Each form of a smooth family is smooth. -/
theorem isSmoothForm (hβ : IsSmoothFormFamily I β) (v : V) : IsSmoothForm I (β v) := fun x₀ =>
  (hβ x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨mem_univ v, hz⟩

end IsSmoothFormFamily

end Manifold

end
