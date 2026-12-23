/-
Operators which are comparable with linearised monopole equations with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndHulls
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators

/-!
# Operators comparable with linearised monopole equations

Over a four-manifold with ends, each operator which is comparable with a linearised monopole
equation with given limits at the ends has these limits, too.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.hull_operators`
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} (W : S.Ends N ε)

/-- **Operators which are comparable** with linearised equations with given limits have these
limits. -/
theorem hull_operators (x : ∀ k, (N k).Label) (G : T.Metric) :
    hull (W.operators x G) = W.operators x G :=
  W.isEndSystem.hull_endClass _ _

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
