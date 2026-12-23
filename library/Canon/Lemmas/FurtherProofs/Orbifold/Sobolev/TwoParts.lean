/-
The inequality of Sobolev on a Riemannian orbifold made of two parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.LongNeck

/-!
# The inequality of Sobolev on orbifolds of two parts

An orbifold with a long neck is covered by two parts, each identified with a part of an orbifold
which does not depend on the length of the neck.  So one constant in the inequality of Sobolev
serves all lengths.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsSobolevPiece.of_two_parts`: the inequality for two parts.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open PropertyP (abs_stepCutoff_le_one contDiff_stepCutoff exists_bound_deriv_stepCutoff stepCutoff
  stepCutoff_eq_one stepCutoff_eq_zero twoPartsConst)

/-- A bound of the slopes of the steps. -/
private def stepSlope : ℝ≥0 := exists_bound_deriv_stepCutoff.choose.toNNReal

private theorem abs_deriv_stepCutoff_le (r t : ℝ) : |deriv (stepCutoff r) t| ≤ stepSlope :=
  (exists_bound_deriv_stepCutoff.choose_spec.2 r t).trans (Real.le_coe_toNNReal _)

private theorem twoPartsConst_eq (n : ℕ) (D C : ℝ≥0) :
    twoPartsConst n D C = C * (2 * (2 * (1 + n * (stepSlope * D) ^ 2))) ^ 2 := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {σ : X → ℝ}

/-- The squares of a cut-off which is a function of `σ`. -/
private theorem sq_comp_le (hσ : IsSmoothFunction I σ) {D : ℝ≥0} {x : X}
    (hD : ∀ i, |T.frameDeriv i σ x| ≤ D) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t, |ψ t| ≤ 1) (h1 : ∀ t, |deriv ψ t| ≤ stepSlope) :
    ‖ψ (σ x)‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i (fun y => ψ (σ y)) x‖ₑ ^ 2 ≤
      (1 + n * (stepSlope * D) ^ 2 : ℝ≥0) := by
  have hle {a : ℝ} {b : ℝ≥0} (hab : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow]
    gcongr
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hab).trans_eq ENNReal.ofReal_coe_nnreal
  rw [ENNReal.coe_add]
  refine add_le_add ((hle (b := 1) (h0 _)).trans_eq (by simp))
    ((Finset.sum_le_sum fun i _ => hle (b := stepSlope * D) ?_).trans (le_of_eq (by simp)))
  rw [T.frameDeriv_comp_real i (hψ.differentiable (by simp) _) (hσ.isDiffFunctionAt x), abs_mul,
    NNReal.coe_mul]
  exact mul_le_mul (h1 _) (hD i) (abs_nonneg _) (NNReal.coe_nonneg _)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

/-- **The inequality of Sobolev on an orbifold of two parts.** -/
theorem MetricFrame.IsSobolevPiece.of_two_parts (hσ : IsSmoothFunction I σ) {D C : ℝ≥0}
    (hD : ∀ x i, |T.frameDeriv i σ x| ≤ D) (h1 : T.IsSobolevPiece {x | σ x ≤ 1} C)
    (h2 : T.IsSobolevPiece {x | -1 ≤ σ x} C) : T.IsSobolevPiece univ (twoPartsConst n D C) := by
  set ψ : Bool → ℝ → ℝ := fun b t => stepCutoff 0 (if b then t else -t)
  have hψ (b : Bool) : ContDiff ℝ ∞ (ψ b) := by
    cases b
    · exact (contDiff_stepCutoff 0).comp contDiff_neg
    · exact contDiff_stepCutoff 0
  have hψ' (b : Bool) (t : ℝ) : |deriv (ψ b) t| ≤ stepSlope := by
    cases b
    · show |deriv (fun t => stepCutoff 0 (-t)) t| ≤ _
      rw [deriv_comp_neg, abs_neg]
      exact abs_deriv_stepCutoff_le 0 (-t)
    · exact abs_deriv_stepCutoff_le 0 t
  rw [twoPartsConst_eq]
  refine of_cutoffs (κ := Bool) (χ := fun b x => ψ b (σ x))
    (P := fun b => if b then {x | σ x ≤ 1} else {x | -1 ≤ σ x})
    (fun b => (hψ b).contMDiff.comp hσ) (fun x _ => ?_) (fun x => ?_) (fun b => ?_) fun b => ?_
  · rcases le_total (σ x) 0 with h | h
    · exact ⟨true, stepCutoff_eq_one h⟩
    · exact ⟨false, stepCutoff_eq_one (neg_nonpos.2 h)⟩
  · rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => sq_comp_le hσ (hD x) (hψ b)
      (fun t => abs_stepCutoff_le_one _ _) (hψ' b)).trans (le_of_eq ?_)
    simp [mul_add]
  · cases b
    · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
        (isClosed_le continuous_const hσ.continuous))
      by_contra h
      exact hx (stepCutoff_eq_zero (by
        have h3 : σ x < -1 := not_le.1 h
        simp only [Bool.false_eq_true, if_false]
        linarith))
    · refine inter_subset_right.trans (closure_minimal (fun x hx => ?_)
        (isClosed_le hσ.continuous continuous_const))
      by_contra h
      exact hx (stepCutoff_eq_zero (by
        have h3 : 1 < σ x := not_le.1 h
        simp only [if_true]
        linarith))
  · cases b
    · exact h2
    · exact h1

end FurtherProofs.Orbifold
