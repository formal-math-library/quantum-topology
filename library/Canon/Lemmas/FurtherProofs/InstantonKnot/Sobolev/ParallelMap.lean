/-
Parallel maps act on sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap

/-!
# Parallel maps on sections of class `L²_1`

## Main result

* `FurtherProofs.InstantonKnot.IsParallel.isJetField`: parallel linear maps between metric bundles
  act on the sections of class `L²_1`.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {L : V →L[ℝ] W}

/-- **Parallel maps act on sections of class `L²_1`.** -/
theorem IsParallel.isJetField (hL : IsParallel F F' L) :
    MetricBundle.IsJetField F F' (fun _ => L) (max 1 ‖L‖₊) where
  volume_le := by
    refine Measure.le_iff.2 fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_max_left 1 ‖L‖₊)
  one_le := le_max_left _ _
  isSmooth hu := hL.isSmooth hu
  norm_le _ := by exact_mod_cast le_max_right 1 ‖L‖₊
  norm_gradient_le {u} x hu := by
    have h1 : ‖F'.gradient (fun y => L (u y)) x‖ ≤ ‖L‖ * ‖F.gradient u x‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow, MetricBundle.gradient_apply, MetricBundle.gradient_apply]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact (congrArg norm (hL.deriv (hu.isDiffAt x) i)).trans_le (L.le_opNorm _)
    refine h1.trans (mul_le_mul ?_ (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      (by positivity))
    exact_mod_cast le_max_right 1 ‖L‖₊

end FurtherProofs.InstantonKnot
