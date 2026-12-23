/-
Families of metrics and perturbations which are those of cylinders far out, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line

/-!
# Cylindrical families over orbifolds

The numbers of solutions on a four-orbifold with ends do not depend on the metrics and perturbations
in a compact part.  Far out the perturbation at a point depends only on the slice through this
point, and it is the perturbation of the end.

## Main definition

* `FurtherProofs.Orbifold.Family.IsCylindrical P W`
-/

open scoped Manifold ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The metrics of the family are joined to the given one by straight lines.  Far out on the ends
`W` the perturbations are those of the slices, also in their estimates. -/
structure Family.IsCylindrical (P : Family F Λ) (W : F.Ends N ε) : Prop where
  isStraight (l : Λ) (x : M) : IsStraight ((P.metric l).toFun x)
  isAdapted : P.IsAdapted W
  exists_isLocalOver : ∃ R, P.fixedTerm.IsLocalOver (fun x => max R (W.time x)) ∧
    ∀ m, (P.localTerm m).IsLocalOver fun x => max R (W.time x)

end FurtherProofs.Orbifold
