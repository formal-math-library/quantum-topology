/-
Positive bifold atlases preserve orientation, also at the singular points.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.GaugeAnalysis.BifoldPositive

/-!
# Positive atlases are oriented

## Main results

* `GaugeAnalysis.isOriented_of_isPositiveAtlas`: a positive atlas is oriented.
* `GaugeAnalysis.not_isPositiveAtlas_of_det_neg`: one orientation reversing change of charts, at any
  point, prevents positivity.
-/

open scoped Manifold ContDiff
open InstantonWeb FarTopology.Excision

noncomputable section

namespace GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {K : Set Y}
  {o : Manifold.Orientation I Y} {A : BifoldAtlas 3 I Y K}

/-- A positive atlas preserves orientation at every point of every change of charts, singular
points included. -/
theorem isOriented_of_isPositiveAtlas (hA : IsPositiveAtlas o A) : A.IsOriented :=
  isOriented_of_frameSign hA

/-- One change of charts with negative Jacobian determinant at one point, singular or not, shows
that an atlas is positive for no orientation. -/
theorem not_isPositiveAtlas_of_det_neg {i j : A.Index} {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ) {x : Coord 3} (hx : x ∈ U)
    (hneg : (jacobian ψ x).det < 0) : ¬ IsPositiveAtlas o A := fun hA =>
  lt_asymm hneg (isOriented_of_isPositiveAtlas hA i j U ψ h x hx)

end GaugeAnalysis

end
