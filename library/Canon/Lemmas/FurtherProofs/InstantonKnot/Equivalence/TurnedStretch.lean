/-
The frames of two metrics along a map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Frames of two metrics along a map

A map of manifolds carries the frame of one metric to that of another one by matrices.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.turnAlong`: the matrices.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}

/-- The matrices by which the frames of the metrics `G'` and `G` correspond along the map `j`. -/
def MetricFrame.Stretch.turnAlong (G' : T'.Stretch) (G : T.Stretch) (j : N → M) (x : N) :
    Matrix (Fin n) (Fin n) ℝ := G'.toFun x * T'.derivMatrix T j x * (G.toFun (j x))⁻¹

theorem MetricFrame.Stretch.turnAlong_mul (G' : T'.Stretch) (G : T.Stretch) (j : N → M) (x : N) :
    G'.turnAlong G j x * G.toFun (j x) = G'.toFun x * T'.derivMatrix T j x := by
  rw [turnAlong, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.det_pos _).ne'.isUnit, mul_one]

end Turn

end FurtherProofs.InstantonKnot
