/-
Thin sets do not depend on the chosen frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic

/-!
# Thin sets and the chosen frames

The frames at the points of a Riemannian manifold are chosen without continuity.  A closed set which
is thin for one choice is thin for any other one.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.regauge`
-/

open scoped Manifold ContDiff MeasureTheory
open Manifold MeasureTheory

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {K : Set M}

/-- **Thin sets** do not depend on the frames. -/
theorem IsThin.regauge (hK : IsThin T K) {S : M → Matrix (Fin n) (Fin n) ℝ}
    {hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {hm : ∀ i j, Measurable[borel M] fun x => S x i j} : IsThin (T.regauge S hS hm) K := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  refine ⟨hK.isClosed, n * C, fun ε hε => ?_⟩
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := hC ε hε
  rw [MetricFrame.volume_regauge]
  refine ⟨η, h1, h2, h3, h4, fun i => ?_⟩
  have h6 (x : M) : ‖frameDeriv (T.regauge S hS hm).frame i η x‖ₑ ^ 2 ≤
      ∑ j, ‖frameDeriv T.frame j η x‖ₑ ^ 2 := by
    have h7 : ∑ j, S x i j ^ 2 = 1 := by
      have h8 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).1) i) i
      simpa [Matrix.mul_apply, sq] using h8
    have h8 (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
      rw [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg a)]
    rw [frameDeriv_regauge]
    simp only [h8, smul_eq_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_)
    rw [h7, one_mul]
  have h7 (j : Fin n) : Measurable (frameDeriv T.frame j η) := by
    have h8 := (MetricBundle.isSmooth_trivial (T := T).2 h1).stronglyMeasurable_deriv j
    rw [funext (MetricBundle.deriv_trivial j η)] at h8
    exact h8.measurable
  refine (lintegral_mono h6).trans ?_
  rw [lintegral_finsetSum _ fun j _ => (h7 j).enorm.pow_const 2]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h5 j).trans (le_of_eq ?_)
  simp

end FurtherProofs.InstantonKnot
