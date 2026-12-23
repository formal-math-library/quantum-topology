/-
Conformal metrics on orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch

/-!
# Conformal metrics

A positive smooth function on an orbifold with a metric gives another metric of the same conformal
class.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.conformal`: the metric.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **A conformal metric**: the lengths are divided by the function `l`. -/
def MetricFrame.conformal (T : MetricFrame I X n) {l : X → ℝ} (hl : IsSmoothFunction I l)
    (h0 : ∀ x, 0 < l x) : T.Stretch where
  toFun x := l x • 1
  det_pos x := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (h0 x) _
  contMDiffOn k i j := by
    refine (hl.mul (contMDiff_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j))).contMDiffOn.congr
      fun y _ => ?_
    rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, (Matrix.mem_orthogonalGroup_iff _ _).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.cover.turn_mem k y)).1]
    rfl

end FurtherProofs.Orbifold
