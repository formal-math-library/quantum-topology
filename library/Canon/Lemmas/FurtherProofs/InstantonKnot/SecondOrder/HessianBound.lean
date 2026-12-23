/-
Functions whose second covariant derivative is bounded.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# Bounded second derivatives

A bound of the second covariant derivative of a function on a Riemannian manifold.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasHessianBound T f c`: the second covariant derivative
  of `f` is at most `c`.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot.MetricFrame

open MetricBundle (trivial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The second covariant derivative of the function `f` is at most `c`. -/
structure HasHessianBound (T : MetricFrame I M n) (f : M → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  norm_le (x : M) : ‖(trivial T ℝ).forms.gradient ((trivial T ℝ).gradient f) x‖ ≤ c

end FurtherProofs.InstantonKnot.MetricFrame
