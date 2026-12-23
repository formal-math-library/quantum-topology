/-
Frames which are given on one set of a cover.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge

/-!
# One set of a cover comes first

Among the smooth frames on the sets of a cover one is preferred: the frame of the manifold is this
one wherever it is defined.

## Main definition

* `FurtherProofs.InstantonKnot.FrameCover.preferred`: the frame.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.FrameCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (C : FrameCover I M n) {k : C.Index} {x : M}

/-- The frame at every point: on the set `k` the given one. -/
def preferred (k : C.Index) : MetricFrame I M n :=
  C.toMetricFrame.regauge (C.turn k) (C.turn_mem k) (C.toMetricFrame.measurable_turn k)

theorem preferred_frame (hx : x ∈ C.source k) (i : Fin n) :
    (C.preferred k).frame i x = C.frame k i x := (C.frame_eq_sum hx i).symm

theorem preferred_turn (k : C.Index) (x : M) : (C.preferred k).turn k x = 1 :=
  mul_eq_one_comm.1 (transpose_mul_of_mem (C.turn_mem k x))

end FurtherProofs.InstantonKnot.FrameCover
