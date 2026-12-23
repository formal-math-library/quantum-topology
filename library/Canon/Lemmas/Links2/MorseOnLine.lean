/-
Critical points and indices of functions on the line.
-/
import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Morse functions on the line

On the line critical points, their non-degeneracy and their indices are read off from the first two
derivatives.  The polynomial `3t⁴ - 4t³ - 12t²` serves as an example with critical points of both indices
and two different minimal values.

## Main statements

* `Published2.Morse.Line.isCriticalPoint_iff`, `isNondegenerateCriticalPointB_iff`,
  `morseIndexB_eq_zero`, `morseIndexB_eq_one`: functions on the line;
* `Published2.Morse.Line.isCriticalPoint_quartic_iff`, `isNondegenerateCriticalPointB_quartic`,
  `morseIndexB_quartic`: the example.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse.Line

/-- On the line the critical points of a differentiable function are the zeros of its derivative. -/
theorem isCriticalPoint_iff {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    IsCriticalPoint 𝓘(ℝ, ℝ) f t ↔ deriv f t = 0 := by
  rw [isCriticalPoint_iff_fderiv, and_iff_right (hf t)]
  exact ⟨fun h => by rw [← fderiv_apply_one_eq_deriv, h]; rfl, fun h =>
    ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl)⟩

/-- On the line the non-degenerate critical points are those where the second derivative does not
vanish. -/
theorem isNondegenerateCriticalPointB_iff {f : ℝ → ℝ} {t : ℝ} (ht : IsCriticalPoint 𝓘(ℝ, ℝ) f t) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) f t ↔ deriv (deriv f) t ≠ 0 := by
  rw [isNondegenerateCriticalPoint_iff_fderiv, ← isCriticalPoint_iff_fderiv, and_iff_right ht]
  simp only [SecondDerivative.fderiv_fderiv_real]
  refine ⟨fun h => ?_, fun h u hu => ⟨1, by simpa [hu] using h⟩⟩
  obtain ⟨v, hv⟩ := h 1 one_ne_zero
  exact right_ne_zero_of_mul hv

/-- On the line the index of a function is zero where the second derivative is positive. -/
theorem morseIndexB_eq_zero {f : ℝ → ℝ} {t : ℝ} (h : 0 < deriv (deriv f) t) :
    morseIndexB 𝓘(ℝ, ℝ) f t = 0 := by
  refine morseIndex_eq_zero_of_nonneg fun u => ?_
  rw [chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_real]
  exact mul_nonneg (mul_self_nonneg u) h.le

/-- On the line the index of a function is one where the second derivative is negative. -/
theorem morseIndexB_eq_one {f : ℝ → ℝ} {t : ℝ} (h : deriv (deriv f) t < 0) :
    morseIndexB 𝓘(ℝ, ℝ) f t = 1 := by
  rw [morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_,
    Module.finrank_self]
  rw [chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_real]
  exact mul_neg_of_pos_of_neg (mul_self_pos.2 hu) h

private theorem differentiable_quartic :
    Differentiable ℝ fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2 := by
  fun_prop

private theorem deriv_quartic : deriv (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) =
    fun t => 12 * t ^ 3 - 12 * t ^ 2 - 24 * t := funext fun t => by
  refine ((((hasDerivAt_pow 4 t).const_mul 3).fun_sub ((hasDerivAt_pow 3 t).const_mul 4)).fun_sub
    ((hasDerivAt_pow 2 t).const_mul 12)).deriv.trans ?_
  norm_num
  ring

private theorem deriv_deriv_quartic (t : ℝ) :
    deriv (deriv fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) t = 36 * t ^ 2 - 24 * t - 24 := by
  rw [deriv_quartic]
  refine ((((hasDerivAt_pow 3 t).const_mul 12).fun_sub ((hasDerivAt_pow 2 t).const_mul 12)).fun_sub
    ((hasDerivAt_id' t).const_mul 24)).deriv.trans ?_
  norm_num
  ring

/-- The function `3t⁴ - 4t³ - 12t²` has the critical points `-1`, `0` and `2`. -/
theorem isCriticalPoint_quartic_iff {t : ℝ} :
    IsCriticalPoint 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) t ↔
      t = -1 ∨ t = 0 ∨ t = 2 := by
  rw [isCriticalPoint_iff differentiable_quartic, deriv_quartic]
  constructor
  · intro h
    rcases mul_eq_zero.1 (show (t + 1) * (t * (t - 2)) = 0 by linarith) with h | h
    · exact .inl (by linarith)
    · rcases mul_eq_zero.1 h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- The critical points of `3t⁴ - 4t³ - 12t²` are non-degenerate. -/
theorem isNondegenerateCriticalPointB_quartic {t : ℝ}
    (ht : IsCriticalPoint 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) t) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) t := by
  rw [isNondegenerateCriticalPointB_iff ht, deriv_deriv_quartic]
  rcases isCriticalPoint_quartic_iff.1 ht with rfl | rfl | rfl <;> norm_num

/-- The function `3t⁴ - 4t³ - 12t²` has minima at `-1` and `2` and a maximum at `0`. -/
theorem morseIndexB_quartic :
    morseIndexB 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) (-1) = 0 ∧
      morseIndexB 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) 0 = 1 ∧
        morseIndexB 𝓘(ℝ, ℝ) (fun t : ℝ => 3 * t ^ 4 - 4 * t ^ 3 - 12 * t ^ 2) 2 = 0 :=
  ⟨morseIndexB_eq_zero (by rw [deriv_deriv_quartic]; norm_num),
    morseIndexB_eq_one (by rw [deriv_deriv_quartic]; norm_num),
    morseIndexB_eq_zero (by rw [deriv_deriv_quartic]; norm_num)⟩

end Published2.Morse.Line
