/-
Families of metrics and perturbations which are those of cylinders far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation
import Mathlib.Analysis.Matrix.PosDef

/-!
# Cylindrical families

The numbers of solutions on a four-manifold with ends do not depend on the metrics and perturbations
in a compact part.  Far out the perturbation at a point depends only on the slice through this
point, and it is the perturbation of the end.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsCylindrical P W`
-/

open scoped Manifold ContDiff Quaternion
open Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The metrics of the family are given by positive symmetric matrices.  Far out on the ends `W` the
perturbations are those of the slices, also in their estimates. -/
structure Family.IsCylindrical (P : Family F Λ) (W : F.Ends N ε) : Prop where
  posDef (l : Λ) (x : M) : ((P.metric l).toFun x).PosDef
  isAdapted : P.IsAdapted W
  exists_isLocalOver : ∃ R, P.fixedTerm.IsLocalOver (fun x => max R (W.time x)) ∧
    ∀ m, (P.localTerm m).IsLocalOver fun x => max R (W.time x)

end FurtherProofs.InstantonKnot
