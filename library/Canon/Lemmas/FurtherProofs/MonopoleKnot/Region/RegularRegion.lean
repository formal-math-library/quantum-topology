/-
Regions of monopoles on a cobordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily

/-!
# Regular regions

Monopoles on a four-manifold with two ends may be counted in a region `b < 0` of the space of fields
only.  If the equations and the border of the region are regular, no monopole of dimension zero lies
on the border.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion V P b`: the equations and the
  border of the region are regular.
-/

open scoped Manifold ContDiff
open Manifold Set

namespace FurtherProofs.MonopoleKnot.SpincBundle.Continuation

open InstantonKnot

/-- The monopoles on a cobordism are regular up to the dimension one, and those on the border
`b = 0` of a region are so up to the dimension zero.  The function `b` is bounded below. -/
structure IsRegion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
    (V : S.Continuation N N') (P : S.Family Unit) (b : (M → PairSpace) → ℝ) : Prop where
  isRegularOver : P.IsRegularOver V (fun _ _ => ()) univ 1
  isCondition : S.theory.IsCondition fun _ : Unit => b
  exists_lt : ∃ r, ∀ v, r < b v
  isRegularTo_border x : (P.problem fun _ => b).IsRegularTo {z | z.2 ∈ withLimits (Ends.toEnd V) x} 0

end FurtherProofs.MonopoleKnot.SpincBundle.Continuation
