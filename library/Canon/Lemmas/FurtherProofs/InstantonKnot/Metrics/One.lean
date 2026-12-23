/-
The metric which belongs to the frames themselves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LeviCivita
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# The first metric

Among the metrics which are given by matrices in the frames is the one of the frames themselves.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.instOne`: the unit matrices.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

instance instOne : One T.Stretch where
  one :=
    { toFun _ := 1
      det_pos _ := by rw [Matrix.det_one]; exact one_pos
      contMDiffOn k i j := by
        simp_rw [mul_one, T.turn_mul_transpose]
        exact contMDiffOn_const }

end FurtherProofs.InstantonKnot.MetricFrame.Stretch
