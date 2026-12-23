/-
The operators that add boxes to a Young diagram, by its rows.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagChains

/-!
# Adding boxes at the ends of rows

The coefficient of the addition of a box to a Young diagram, as a product over its rows: for the row
`i` of the new box it is `t / ((1 - q) (s_i - t^n)) ∏ (s_i - t s_l) / (s_i - s_l)`, where
`s_l = t^l q^(ν_l)` and `l ≠ i` runs through the first `n` rows.

## Main results

* `FurtherNotions.HilbertAction.coverFactor_eq_prod`: the coefficient.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset FurtherTheory

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The coordinate `t^l q^(c_l)` of the row `l` of the length `c_l`. -/
def rowCoordinate (q t : K) (c : ℕ → ℕ) (l : ℕ) : K :=
  t ^ l * q ^ c l

/-- No monomial in the parameters but the trivial one is `1`. -/
theorem pow_mul_inv_pow_ne_one (hqt : AlgebraicIndependent ℚ ![q, t]) (a k : ℕ)
    (h : a ≠ 0 ∨ k ≠ 0) : q ^ a * t⁻¹ ^ k ≠ 1 := fun e => by
  have := eq_zero_of_zpow_mul_zpow_eq_one (algebraicIndependent_inv_right hqt) (a := a) (b := k)
    (by rw [zpow_natCast, zpow_natCast]; exact e)
  omega

/-- The factor of an earlier row. -/
private theorem factor_of_lt (hq : q ≠ 0) (ht : t ≠ 0) (a d l k : ℕ) :
    (1 - q⁻¹ ^ d * t⁻¹⁻¹ ^ k) / (1 - q⁻¹ ^ d * t⁻¹⁻¹ ^ (k + 1)) =
      t⁻¹ * ((t ^ (l + k + 1) * q ^ a - t * (t ^ l * q ^ (a + d))) /
        (t ^ (l + k + 1) * q ^ a - t ^ l * q ^ (a + d))) := by
  have h1 : q⁻¹ ^ d * q ^ (a + d) = q ^ a := by
    rw [pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hq, one_pow, mul_one]
  rw [inv_inv, ← mul_div_assoc, ← mul_div_mul_left (1 - q⁻¹ ^ d * t ^ k) _
    (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero l ht) (pow_ne_zero (a + d) hq)))]
  congr 1
  · have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    linear_combination t ^ l * t ^ k * h1 + (t ^ l * q ^ (a + d) - t ^ (l + k) * q ^ a) * h2
  · linear_combination t ^ l * t ^ (k + 1) * h1

/-- The factor of a later row. -/
private theorem factor_of_gt (hq : q ≠ 0) (ht : t ≠ 0) (a d i k : ℕ) :
    (1 - q ^ d * t⁻¹ ^ (k + 1 + 1)) / (1 - q ^ d * t⁻¹ ^ (k + 1)) =
      t⁻¹ * ((t ^ i * q ^ (a + d) - t * (t ^ (i + k + 1) * q ^ a)) /
        (t ^ i * q ^ (a + d) - t ^ (i + k + 1) * q ^ a)) := by
  have h1 : ∀ k : ℕ, t⁻¹ ^ k * t ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
  rw [← mul_div_assoc, ← mul_div_mul_left (1 - q ^ d * t⁻¹ ^ (k + 1 + 1)) _
    (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero (i + k + 1) ht) (pow_ne_zero a hq)))]
  congr 1
  · have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    linear_combination t ^ i * q ^ (a + d) * t⁻¹ * h1 (k + 1) + t ^ (i + k + 1) * q ^ a * h2
  · linear_combination t ^ i * q ^ (a + d) * h1 (k + 1)

/-- **The coefficient of the addition of a box** as a product over the rows. -/
theorem coverFactor_eq_prod (hqt : AlgebraicIndependent ℚ ![q, t]) {ν μ : YoungDiagram} {i n : ℕ}
    (hi : i < n) (hn : ν.colLen 0 ≤ n) (hcol : ν.colLen (ν.rowLen i) = i)
    (hμrow : μ.rowLen = Function.update ν.rowLen i (ν.rowLen i + 1))
    (hμcol : μ.colLen = Function.update ν.colLen (ν.rowLen i) (i + 1)) :
    coverFactor q t ν μ = t / ((1 - q) * (rowCoordinate q t ν.rowLen i - t ^ n)) *
      ∏ l ∈ (range n).erase i,
        (rowCoordinate q t ν.rowLen i - t * rowCoordinate q t ν.rowLen l) /
          (rowCoordinate q t ν.rowLen i - rowCoordinate q t ν.rowLen l) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := prod_cells_div_mul (pow_mul_inv_pow_ne_one hqt) (Nat.lt_succ_iff.1 hi) hn hcol hμrow
    hμcol
  change pieriRatio q t⁻¹ ν μ * _ = _ at h1
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  have h2 : ∀ l ∈ range i, (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * t⁻¹⁻¹ ^ (i - l - 1)) /
      (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * t⁻¹⁻¹ ^ (i - l)) =
      t⁻¹ * ((rowCoordinate q t ν.rowLen i - t * rowCoordinate q t ν.rowLen l) /
          (rowCoordinate q t ν.rowLen i - rowCoordinate q t ν.rowLen l)) := fun l hl => by
    have hl := mem_range.1 hl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ν.rowLen_anti l i hl.le)
    rw [rowCoordinate, rowCoordinate, hd, Nat.add_sub_cancel_left,
      show i - l - 1 = k by omega, show i - l = k + 1 by omega, factor_of_lt hq ht _ d l k, ← hk]
  have h3 : ∀ l ∈ Ico (i + 1) (n + 1), (1 - q ^ (ν.rowLen i - ν.rowLen l) * t⁻¹ ^ (l + 1 - i)) /
      (1 - q ^ (ν.rowLen i - ν.rowLen l) * t⁻¹ ^ (l - i)) =
      t⁻¹ * ((rowCoordinate q t ν.rowLen i - t * rowCoordinate q t ν.rowLen l) /
          (rowCoordinate q t ν.rowLen i - rowCoordinate q t ν.rowLen l)) := fun l hl => by
    have hl := (mem_Ico.1 hl).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hl)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ν.rowLen_anti i l (Nat.le_of_succ_le hl))
    rw [rowCoordinate, rowCoordinate, hd, Nat.add_sub_cancel_left,
      show l + 1 - i = k + 1 + 1 by omega, show l - i = k + 1 by omega, factor_of_gt hq ht _ d i k,
      ← hk]
  have h4 : (range (n + 1)).erase i = range i ∪ Ico (i + 1) (n + 1) := by
    ext l
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have h5 : Disjoint (range i) (Ico (i + 1) (n + 1)) := disjoint_left.2 fun l h1 h2 => by
    have := mem_range.1 h1
    have := (mem_Ico.1 h2).1
    omega
  rw [prod_congr rfl h2, prod_congr rfl h3, ← prod_union h5, ← h4, prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_range.2 hi), card_range, Nat.add_sub_cancel] at h1
  have h6 : 1 - q ^ ν.rowLen i * t⁻¹ ^ (n + 1 - i) ≠ 0 :=
    sub_ne_zero.2 (pow_mul_inv_pow_ne_one hqt _ _ (Or.inr (by omega))).symm
  have h7 : rowCoordinate q t ν.rowLen i - t ^ (n + 1) =
      -(t ^ (n + 1) * (1 - q ^ ν.rowLen i * t⁻¹ ^ (n + 1 - i))) := by
    have : t ^ (n + 1) * t⁻¹ ^ (n + 1 - i) = t ^ i := by
      rw [inv_pow, ← pow_sub₀ _ ht (by omega), Nat.sub_sub_self (by omega)]
    rw [rowCoordinate]
    linear_combination -(q ^ ν.rowLen i) * this
  have h8 : q - 1 ≠ 0 := sub_ne_zero.2 (by
    simpa using pow_mul_inv_pow_ne_one hqt 1 0 (Or.inl one_ne_zero))
  have h9 : t - 1 ≠ 0 := sub_ne_zero.2 fun h =>
    pow_mul_inv_pow_ne_one hqt 0 1 (Or.inr one_ne_zero) (by simp [h])
  rw [coverFactor, h7, eq_div_of_mul_eq h6 h1]
  generalize ∏ l ∈ (range (n + 1)).erase i, (rowCoordinate q t ν.rowLen i -
    t * rowCoordinate q t ν.rowLen l) / (rowCoordinate q t ν.rowLen i -
      rowCoordinate q t ν.rowLen l) = P
  generalize 1 - q ^ ν.rowLen i * t⁻¹ ^ (n + 1 - i) = B at *
  have h10 : 1 - q⁻¹ = (q - 1) / q := by field_simp
  have h11 : 1 - t⁻¹ = (t - 1) / t := by field_simp
  have h12 : 1 - q ≠ 0 := fun h => h8 (by linear_combination -h)
  rw [h10, h11, inv_pow]
  field_simp
  ring

end FurtherNotions.HilbertAction

end
