/-
The gradient of the square of the length of a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient

/-!
# The gradient of the square of the length

## Main results

* `FurtherProofs.InstantonKnot.norm_gradient_norm_sq_le`: the gradient of the square of the
  length.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

/-- The gradient of the square of the length. -/
theorem norm_gradient_norm_sq_le {n : ℕ} {T : MetricFrame I M n} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W} {w : M → W} {x : M}
    (hw : G.IsDiffAt w x) : ‖(MetricBundle.trivial T ℝ).gradient (fun y => ‖w y‖ ^ 2) x‖ ≤
      2 * ‖w x‖ * ‖G.gradient w x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (MetricBundle.trivial T ℝ).gradient (fun y => ‖w y‖ ^ 2) x i =
      2 * ⟪w x, G.deriv i w x⟫ := by
    simp only [← real_inner_self_eq_norm_sq, MetricBundle.gradient_apply,
      MetricBundle.deriv_trivial, MetricBundle.frameDeriv_inner hw hw, real_inner_comm (w x)]
    ring
  rw [h1, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul, mul_assoc, Real.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two

end FurtherProofs.InstantonKnot
