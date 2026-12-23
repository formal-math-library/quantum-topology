import Canon.Lemmas.VolumeConjecture.FigureEightValue.Sum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FigureEightValue
import Canon.Published3.ColouredJones.FigureEightSum

/-!
# The forms of Habiro's sum for the figure-eight knot

The sum of Habiro and Lê with the coloured Jones polynomials of the figure-eight knot occurs in two
forms: as a Laurent polynomial in the variable `A` of the Kauffman bracket, with `q = A⁴`, and as a
real number, for `q = exp (2πi a / N)`. Both are the official sum, for `q^{1/2} = A²` and for
`q^{1/2} = exp (πi a / N)`.
-/

open Finset LaurentPolynomial

namespace Published3.Links.FigureEightSum

/-- The product over `1 ≤ k ≤ j` as a product over `i < j`. -/
theorem figureEightSum_eq {R : Type*} [CommRing R] (s : Rˣ) (N : ℕ) :
    figureEightSum s N = ∑ j ∈ range N, ∏ i ∈ range j,
      balancedNum s (N - (i + 1)) * balancedNum s (N + (i + 1)) := by
  refine sum_congr rfl fun j _ => ?_
  clear * -
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_Icc_succ_top (Nat.le_add_left 1 j), prod_range_succ, ih, Nat.cast_succ]

/-- The sum as a Laurent polynomial in `A` is the official sum for `q^{1/2} = A²`. -/
theorem reducedSum_eq {s : ℤ[T;T⁻¹]ˣ} (hs : (s : ℤ[T;T⁻¹]) = T 2) (n : ℕ) :
    Canon.FigureEight.reducedSum n = figureEightSum s n := by
  have hinv : ((s⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hs, ← T_add]; exact T_zero)
  have hpow (m : ℤ) : ((s ^ m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * m) := by
    obtain ⟨l, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, hs, T_pow, mul_comm]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv, T_pow]
      congr 1
      ring
  have h (m : ℤ) : balancedNum s m = Canon.Trefoil.qSub m := by
    rw [balancedNum, hpow, hpow, Canon.Trefoil.qSub, mul_neg, neg_mul]
  rw [figureEightSum_eq]
  simp only [h]
  rfl

/-- The sum at `q = exp (2πi a / N)`, which is a real number, is the official sum for
`q^{1/2} = exp (πi a / N)`. -/
theorem ofReal_figureEightSum {a : ℝ} {N : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I * a / N)) :
    (VolumeConjecture.figureEightSum a N : ℂ) = figureEightSum s N := by
  have hpow (m : ℤ) : ((s ^ m : ℂˣ) : ℂ) = Complex.exp (m * (Real.pi * Complex.I * a / N)) := by
    rw [Units.val_zpow_eq_zpow_val, hs, Complex.exp_int_mul]
  rw [figureEightSum_eq, VolumeConjecture.figureEightSum, Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [VolumeConjecture.figureEightProd, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := mem_range.1 hj; omega)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (a : ℂ) = c * N := ⟨a / N, by field_simp⟩
  simp only [balancedNum, hpow, VolumeConjecture.figureEightFactor, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  rw [mul_sub, sub_mul, sub_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
  push_cast
  have h : 2 * (Real.pi : ℂ) * (c * N) * (i + 1) / N = 2 * Real.pi * c * (i + 1) := by field_simp
  rw [hc, h, ← mul_assoc (Real.pi * Complex.I : ℂ), mul_div_cancel_right₀ _ hN]
  ring_nf

end Published3.Links.FigureEightSum
