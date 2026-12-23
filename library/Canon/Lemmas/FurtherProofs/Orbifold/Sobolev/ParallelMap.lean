/-
Parallel maps act on sections of class `L²_1` over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.ParallelMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap

/-!
# Parallel maps on sections of class `L²_1` over orbifolds

## Main result

* `FurtherProofs.Orbifold.IsParallel.isJetField`: parallel linear maps between metric bundles
  act on the sections of class `L²_1`.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {L : V →L[ℝ] W}

/-- **Parallel maps act on sections of class `L²_1`.** -/
theorem IsParallel.isJetField [I.Boundaryless] (hL : IsParallel F F' L) :
    MetricBundle.IsJetField F F' (fun _ => L) (max 1 ‖L‖₊) :=
  MetricBundle.isJetField_iff_cover.2 (InstantonKnot.IsParallel.isJetField hL)

end FurtherProofs.Orbifold
