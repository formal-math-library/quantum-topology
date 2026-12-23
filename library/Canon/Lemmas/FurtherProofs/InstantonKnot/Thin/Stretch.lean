/-
Thin sets for other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Thin sets for other metrics

A set which is thin for one metric is thin for each other one which is bounded by it on both sides.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.stretch`.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {S : Set M}

/-- **Thin sets** are thin for other metrics which are bounded on both sides. -/
theorem IsThin.stretch (hS : IsThin T S) {G : T.Stretch} {C : ℝ≥0}
    (hC : ∀ x i j, |G.toFun x i j| ≤ C) (hd : ∀ x, (G.toFun x).det⁻¹ ≤ C) :
    IsThin (T.stretch G) S := by
  obtain ⟨hS, B, hB⟩ := hS
  have hv : (T.stretch G).volume ≤ C • T.volume :=
    (G.volume_stretch.trans_le (withDensity_mono (g := fun _ => (C : ℝ≥0∞))
      (.of_forall fun x => ENNReal.ofReal_le_of_le_toReal (hd x)))).trans_eq (withDensity_const _)
  refine ⟨hS, C * (n * C ^ 2 * (n * B)), fun ε hε => ?_⟩
  obtain ⟨η, hη, h01, h0, h1, h2⟩ := hB (ε / C) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
  refine ⟨η, hη, h01, h0, (hv _).trans ((mul_le_mul_right h1 _).trans ENNReal.mul_div_le),
    fun i => (lintegral_mono' hv le_rfl).trans ?_⟩
  have h3 (x) : ‖frameDeriv (T.stretch G).frame i η x‖ₑ ^ 2 ≤
      ↑(n * C ^ 2) * ∑ j, ‖frameDeriv T.frame j η x‖ₑ ^ 2 := by
    rw [frameDeriv_stretch]
    simp only [enorm_eq_nnnorm]
    norm_cast
    have h4 (j : Fin n) : ‖G.toFun x i j • frameDeriv T.frame j η x‖₊ ≤
        C * ‖frameDeriv T.frame j η x‖₊ :=
      (nnnorm_smul _ _).trans_le (mul_le_mul_left (a := ‖frameDeriv T.frame j η x‖₊)
        (show ‖G.toFun x i j‖₊ ≤ C from hC x i j))
    refine (pow_le_pow_left' ((nnnorm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => h4 j)) 2).trans ?_
    rw [← Finset.mul_sum, mul_pow, mul_comm (n : ℝ≥0), mul_assoc]
    exact mul_le_mul_right (by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun j => ‖frameDeriv T.frame j η x‖₊)) _
  have h4 (j : Fin n) : Measurable fun x => ‖frameDeriv T.frame j η x‖ₑ ^ 2 := by
    have h := (MetricBundle.isSmooth_trivial (T := T).2 hη).stronglyMeasurable_deriv j
    rw [funext (MetricBundle.deriv_trivial (T := T) j η)] at h
    exact h.measurable.enorm.pow_const 2
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
  refine mul_le_mul_right ((lintegral_mono h3).trans ?_) _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => h4 j),
    lintegral_finsetSum _ fun j _ => h4 j, ENNReal.coe_mul]
  have h5 : ∑ _j : Fin n, (B : ℝ≥0∞) = ↑(n * B) := by simp
  exact mul_le_mul_right ((Finset.sum_le_sum fun j _ => h2 j).trans_eq h5) _

end FurtherProofs.InstantonKnot
