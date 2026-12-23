import Canon.Lemmas.FurtherNotions.VacuumVerlinde.RankOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Verlinde numbers of rank one in genus two

On a surface of genus two the moduli space of flat `SU(2)`-connections is the projective space of
dimension three.  The Verlinde number of `sl(2)` at level `k` is therefore the number of monomials
of degree `k` in four variables.

## Main results

* `Supplements.sum_inv_sin_sq`: the sum of the numbers `1 / sin² (π j / n)` over `0 < j < n` is
  `(n² - 1) / 3`, from the derivative at `1` of the Chebyshev polynomial with the roots
  `cos (π j / n)`.
* `Supplements.number_typeA_one_genus_two`: the Verlinde number.
-/

open Finset Polynomial Polynomial.Chebyshev QuantumGroup Real

namespace Supplements

/-- The sum of the inverse squares of the sines of the multiples of `π / (m + 1)` in `(0, π)`. -/
theorem sum_inv_sin_sq (m : ℕ) :
    ∑ j ∈ range m, (sin (π * (j + 1) / (m + 1)) ^ 2)⁻¹ = m * (m + 2) / 3 := by
  have hinj := (range m).nodup_map_iff_injOn.1 (roots_U_real_nodup m)
  have hroots := roots_U_real m
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hsplits : (U ℝ m).Splits := splits_iff_card_roots.2 <| by
    rw [hroots, card_val, card_image_of_injOn hinj, card_range, natDegree_U_natCast]
  have hsum : ∑ j ∈ range m, (1 - cos ((j + 1) * π / (m + 1)))⁻¹ = m * (m + 2) / 3 := by
    have h := hsplits.eval_derivative_eq_eval_mul_sum (x := 1) (by rw [U_eval_one]; positivity)
    rw [hroots, sum_map_val, sum_image hinj, derivative_U_eval_one_eq_div, U_eval_one] at h
    simp only [one_div] at h
    push_cast at h
    apply mul_left_cancel₀ hm
    rw [← h]
    ring
  have hrefl : ∑ j ∈ range m, (1 + cos ((j + 1) * π / (m + 1)))⁻¹ = m * (m + 2) / 3 := by
    rw [← hsum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [sub_eq_add_neg, ← cos_pi_sub]
    congr 3
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  have hterm (j : ℕ) (hj : j ∈ range m) : (sin (π * (j + 1) / (m + 1)) ^ 2)⁻¹ =
      ((1 - cos ((j + 1) * π / (m + 1)))⁻¹ + (1 + cos ((j + 1) * π / (m + 1)))⁻¹) / 2 := by
    have hj : (j : ℝ) + 1 < m + 1 := by exact_mod_cast Nat.succ_lt_succ (mem_range.1 hj)
    have hs : sin ((j + 1) * π / (m + 1)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by positivity) (by
      rw [div_lt_iff₀ (by positivity), mul_comm π]; gcongr)).ne'
    have h := sin_sq_add_cos_sq ((j + 1) * π / (m + 1))
    rw [mul_comm π]
    generalize sin ((j + 1) * π / (m + 1)) = s at hs h ⊢
    generalize cos ((j + 1) * π / (m + 1)) = c at h ⊢
    have hc : s ^ 2 = (1 - c) * (1 + c) := by linear_combination h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (hc ▸ pow_ne_zero 2 hs)
    rw [hc]
    field_simp
    ring
  rw [sum_congr rfl hterm, ← sum_div, sum_add_distrib, hsum, hrefl]
  ring

/-- In genus two the Verlinde number of `sl(2)` at level `k` is the number of monomials of degree
`k` in four variables. -/
theorem number_typeA_one_genus_two (k : ℕ) :
    Verlinde.number (CartanDatum.typeA 1) k 2 = (k + 3).choose 3 := by
  have h := sum_inv_sin_sq (k + 1)
  push_cast at h
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring] at h
  have hterm (n : ℕ) : ((2 / (k + 2) * sin (π * (n + 1) / (k + 2)) ^ 2 : ℝ) : ℂ) *
      ((2 / (k + 2) * sin (π * (n + 1) / (k + 2)) ^ 2 : ℝ) : ℂ)⁻¹ ^ 2 =
      (((k + 2) / 2 * (sin (π * (n + 1) / (k + 2)) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rcases eq_or_ne (sin (π * (n + 1) / (k + 2))) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hchoose : ((k + 3).choose 3 : ℝ) = (k + 3) * (k + 2) * (k + 1) / 6 := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    simp [descPochhammer_succ_eval, Nat.factorial]
    ring
  rw [FurtherNotions.number_typeA_one, sum_congr rfl fun n _ => hterm n, ← Complex.ofReal_sum,
    ← mul_sum, h, ← Complex.ofReal_natCast, hchoose]
  congr 1
  ring

end Supplements
