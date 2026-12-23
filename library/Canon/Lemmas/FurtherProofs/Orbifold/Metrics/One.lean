/-
The metric of an orbifold which belongs to the frames themselves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# The first metric of an orbifold

Among the metrics which are given by matrices in the frames is the one of the frames themselves.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.Stretch.instOne`: the unit matrices.
-/

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame.Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

instance instOne : One T.Stretch where
  one :=
    { toFun _ := 1
      det_pos _ := by rw [Matrix.det_one]; exact one_pos
      contMDiffOn := (1 : T.cover.Stretch).contMDiffOn }

end FurtherProofs.Orbifold.MetricFrame.Stretch
