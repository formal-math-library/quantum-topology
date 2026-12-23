/-
Distances of pairs which do not depend on a base point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# Distances of pairs

Two pairs on a four-manifold are near if their difference is small in the norm of `L²_2`.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.IsWithin d v w`: the distance of `v` and `w` is at most
  `d`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {d d' : ℝ} {v w : M → PairSpace}

variable (S) in
/-- The difference of the pairs `v` and `w` is of class `L²_2`, with a norm of at most `d`. -/
def SpincBundle.IsWithin (d : ℝ) (v w : M → PairSpace) : Prop :=
  ∃ J : S.pairs.secondJets, S.pairs.IsSecondJet J.1 (fun x => v x - w x) ∧ ‖J‖ ≤ d

theorem SpincBundle.IsWithin.mono (h : S.IsWithin d v w) (hd : d ≤ d') : S.IsWithin d' v w :=
  h.imp fun _ hJ => ⟨hJ.1, hJ.2.trans hd⟩

end FurtherProofs.MonopoleKnot
