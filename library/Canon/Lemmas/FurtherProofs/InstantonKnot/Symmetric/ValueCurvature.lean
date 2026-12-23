/-
The curvature acts on the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature

/-!
# The curvature on the values of the deformation operator

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.values_gaugeCurvature_apply`: the curvature on the
  values of the deformation operator.
-/

open scoped InnerProductSpace Manifold ContDiff
open RCLike Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature on the values of the deformation operator. -/
theorem values_gaugeCurvature_apply (F : MetricBundle T V) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i j : Fin 4) (p : PiLp 2 fun _ : Fin 4 => V) :
    F.values.gaugeCurvature k i j x p = F.forms.gaugeCurvature k i j x p +
      ∑ m, T.riemann k i j x m 0 • valueSymbol V m p := by
  have h0 (p : PiLp 2 fun _ : Fin 4 => V) : valueSymbol V 0 p = p := by
    ext i : 1
    simp [valueSymbol_apply, symbolMatrix, Matrix.one_apply]
  simpa only [h0] using F.isParallelSymbol_valueSymbol.gaugeCurvature hk i j 0 p

end MetricBundle

end FurtherProofs.InstantonKnot
