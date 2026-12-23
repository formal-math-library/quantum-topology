/-
Products of three functions in `L⁶`.
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Products of three functions

## Main result

* `FurtherProofs.PropertyP.eLpNorm_mul_mul_le_two`: products of three functions in `L⁶` lie in
  `L²`.
-/

open scoped ENNReal
open MeasureTheory

namespace FurtherProofs.PropertyP

/-- Products of three functions in `L⁶`. -/
theorem eLpNorm_mul_mul_le_two {M : Type*} [MeasurableSpace M] {μ : Measure M} {f g h : M → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) :
    eLpNorm (fun x => f x * g x * h x) 2 μ ≤ eLpNorm f 6 μ * eLpNorm g 6 μ * eLpNorm h 6 μ := by
  have h6 : (6 : ℝ≥0∞).toReal = 6 := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h60 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h60 ENNReal.ofNat_ne_top, enorm_eq_self, h2, h6,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ
    (f := ![fun x => f x ^ (6 : ℝ), fun x => g x ^ (6 : ℝ), fun x => h x ^ (6 : ℝ)])
    (p := fun _ => 1 / 3) (fun i _ => by
      fin_cases i
      exacts [hf.pow_const _, hg.pow_const _, hh.pow_const _]) (by simp) (by simp)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, ← ENNReal.rpow_mul,
    show (6 : ℝ) * (1 / 3) = 2 by norm_num] at h
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

end FurtherProofs.PropertyP
