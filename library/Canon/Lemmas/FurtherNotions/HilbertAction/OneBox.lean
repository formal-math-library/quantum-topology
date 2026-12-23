/-
The coefficient of the addition of one box through the weights of the boxes.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ArmsAndLegs
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagChains
import Canon.Lemmas.FurtherNotions.HilbertAction.TangentClass

/-!
# The addition of one box

The coefficient of the addition of a box to a diagram is a quotient of the classes of the two
tangent spaces times a product of factors of the shuffle algebra, one for each box of the smaller
diagram.  Along the rows before the new box and the columns to its left these factors telescope.

## Main results

* `FurtherNotions.HilbertAction.prod_inv_shuffleFactor`: the product over the boxes of a diagram.
* `FurtherNotions.HilbertAction.tangentClass_of_covBy`: the class of the larger diagram.
* `FurtherNotions.HilbertAction.coverFactor_eq`: the coefficient.
-/

namespace FurtherNotions.HilbertAction

open Finset YoungDiagram

variable {K : Type*} [Field K] {q t : K}

/-- The inverse factor of a monomial is a quotient of differences of monomials and `1`. -/
theorem inv_shuffleFactor_zpow (hq : q ≠ 0) (ht : t ≠ 0) (a b : ℤ) :
    (shuffleFactor q t (q ^ a * t ^ b))⁻¹ =
      (q ^ (a - 1) * t ^ b - 1) * (q ^ a * t ^ (b - 1) - 1) /
        ((q ^ a * t ^ b - 1) * (q ^ (a - 1) * t ^ (b - 1) - 1)) := by
  rw [shuffleFactor, inv_div, ← mul_div_mul_left (_ * (q ^ a * t ^ (b - 1) - 1)) _
    (mul_ne_zero hq ht), zpow_sub_one₀ hq, zpow_sub_one₀ ht]
  congr 1 <;> field_simp

variable [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])

include hqt

/-- **The product of the factors of a box at a corner of a diagram**: the factors telescope along
the rows before the corner and along the columns to its left. -/
theorem prod_inv_shuffleFactor {ν : YoungDiagram} {r c : ℕ} (hr : ν.rowLen r = c)
    (hc : ν.colLen c = r) :
    ∏ b ∈ ν.cells, (shuffleFactor q t (q ^ ((b.2 : ℤ) - c) * t ^ ((b.1 : ℤ) - r)))⁻¹ =
      (∏ i ∈ range r, (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - 1 - r) - 1) /
        (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - r) - 1)) *
      (∏ j ∈ range c, (q ^ ((j : ℤ) - 1 - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1) /
        (q ^ ((j : ℤ) - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1)) *
      ((q ^ ((c : ℤ) - 1 - c) * t ^ ((r : ℤ) - 1 - r) - 1) /
        (q ^ (-1 - c : ℤ) * t ^ (-1 - r : ℤ) - 1)) := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  let u : ℤ → ℤ → K := fun a b => q ^ (a - c) * t ^ (b - r) - 1
  have hne : ∀ {a b : ℤ}, a ≠ c ∨ b ≠ r → u a b ≠ 0 := fun h e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 e)
    omega
  have hu : ∀ a b : ℤ, (shuffleFactor q t (q ^ (a - c) * t ^ (b - r)))⁻¹ =
      u (a - 1) b * u a (b - 1) / (u a b * u (a - 1) (b - 1)) := fun a b => by
    simp only [inv_shuffleFactor_zpow hq ht, u, sub_right_comm _ (1 : ℤ)]
  have hrow : ∀ i ∈ range r, ∏ j ∈ range (ν.rowLen i),
      (shuffleFactor q t (q ^ ((j : ℤ) - c) * t ^ ((i : ℤ) - r)))⁻¹ =
      u (ν.rowLen i - 1) (i - 1) / u (ν.rowLen i - 1) i *
        (u (-1) ((i + 1 : ℕ) - 1) / u (-1) (i - 1)) := fun i hi => by
    have := mem_range.1 hi
    rw [range_eq_Ico]
    convert prod_Ico_succ_div (f := fun j : ℕ => u (j - 1) (i - 1) / u (j - 1) i)
      (fun j => div_ne_zero (hne (by omega)) (hne (by omega))) (Nat.zero_le (ν.rowLen i)) using 1
    · refine prod_congr rfl fun j _ => ?_
      rw [hu, Nat.cast_succ, add_sub_cancel_right, div_div_div_eq, mul_comm (u j (i - 1))]
    · rw [Nat.cast_succ, add_sub_cancel_right, Nat.cast_zero, zero_sub, eq_comm, div_eq_mul_inv,
        inv_div]
  have hcol : ∀ j ∈ range c, ∏ i ∈ Ico r (ν.colLen j),
      (shuffleFactor q t (q ^ ((j : ℤ) - c) * t ^ ((i : ℤ) - r)))⁻¹ =
      u (j - 1) (ν.colLen j - 1) / u j (ν.colLen j - 1) *
        (u ((j + 1 : ℕ) - 1) (r - 1) / u (j - 1) (r - 1)) := fun j hj => by
    have := mem_range.1 hj
    convert prod_Ico_succ_div (f := fun i : ℕ => u (j - 1) (i - 1) / u j (i - 1))
      (fun i => div_ne_zero (hne (by omega)) (hne (by omega)))
      (hc.symm.trans_le (ν.colLen_anti j c this.le)) using 1
    · refine prod_congr rfl fun i _ => ?_
      rw [hu, Nat.cast_succ, add_sub_cancel_right, div_div_div_eq]
    · rw [Nat.cast_succ, add_sub_cancel_right, eq_comm, div_eq_mul_inv, inv_div]
  rw [← prod_filter_mul_prod_filter_not ν.cells (fun b => b.1 < r),
    prod_finset_product _ (range r) (fun i => range (ν.rowLen i)) fun p => by
      rw [mem_filter, mem_cells, mem_range, mem_range, ← mem_iff_lt_rowLen, and_comm],
    prod_finset_product_right _ (range c) (fun j => Ico r (ν.colLen j)) fun p => by
      rw [mem_filter, mem_cells, mem_range, mem_Ico, not_lt, ← mem_iff_lt_colLen, ← hr]
      exact ⟨fun h => ⟨(mem_iff_lt_rowLen.1 h.1).trans_le (ν.rowLen_anti _ _ h.2), h.2, h.1⟩,
        fun h => ⟨h.2.2, h.2.1⟩⟩,
    prod_congr rfl hrow, prod_congr rfl hcol, prod_mul_distrib, prod_mul_distrib,
    mul_mul_mul_comm]
  congr 1
  have h1 := prod_Ico_succ_div (f := fun i : ℕ => u (-1) (i - 1)) (fun j => hne (by omega))
    (Nat.zero_le r)
  have h2 := prod_Ico_succ_div (f := fun j : ℕ => u (j - 1) (r - 1)) (fun j => hne (by omega))
    (Nat.zero_le c)
  rw [range_eq_Ico, range_eq_Ico, h1, h2, Nat.cast_zero, zero_sub, div_mul_div_comm,
    mul_comm, mul_div_mul_right _ _ (hne (by omega))]

/-- **The class of the tangent space when a box is added** to a diagram. -/
theorem tangentClass_of_covBy {ν μ : YoungDiagram} {r c : ℕ} (hr : ν.rowLen r = c)
    (hc : ν.colLen c = r) (hμ : μ.cells = insert (r, c) ν.cells) (hrc : (r, c) ∉ ν.cells)
    (hμrow : μ.rowLen = Function.update ν.rowLen r (c + 1))
    (hμcol : μ.colLen = Function.update ν.colLen c (r + 1)) :
    tangentClass q t μ = (1 - t⁻¹) * (1 - q⁻¹) * (cotangentFactor q t ν μ *
      ((∏ i ∈ range r, (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - 1 - r) - 1) /
        (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - r) - 1)) *
      ∏ j ∈ range c, (q ^ ((j : ℤ) - 1 - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1) /
        (q ^ ((j : ℤ) - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1))) := by
  have e1 : ∀ (m n : ℕ) (a b : ℤ), a = m → b = -n → 1 - q ^ m * t⁻¹ ^ n = -(q ^ a * t ^ b - 1) := by
    rintro m n _ _ rfl rfl
    rw [zpow_neg, zpow_natCast, zpow_natCast, inv_pow, neg_sub]
  have e2 : ∀ (m n : ℕ) (a b : ℤ), a = -m → b = n → 1 - q⁻¹ ^ m * t ^ n = -(q ^ a * t ^ b - 1) := by
    rintro m n _ _ rfl rfl
    rw [zpow_neg, zpow_natCast, zpow_natCast, inv_pow, neg_sub]
  have hne : ∀ {a b : ℤ}, a ≠ 0 ∨ b ≠ 0 → -(q ^ a * t ^ b - 1) ≠ 0 := fun h e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (sub_eq_zero.1 (neg_eq_zero.1 e))
    omega
  have hmem : ∀ b ∈ ν.cells, b.2 < ν.rowLen b.1 ∧ b.1 < ν.colLen b.2 := fun b hb =>
    ⟨mem_iff_lt_rowLen.1 ((mem_cells _).1 hb), mem_iff_lt_colLen.1 ((mem_cells _).1 hb)⟩
  have hne1 : ∀ b ∈ ν.cells,
      1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (ν.colLen b.2 - b.1) ≠ 0 := fun b hb => by
    rw [e1 _ _ _ _ rfl rfl]
    have := hmem b hb
    exact hne (by omega)
  have hne2 : ∀ b ∈ ν.cells,
      1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1) ≠ 0 := fun b hb => by
    rw [e2 _ _ _ _ rfl rfl]
    have := hmem b hb
    exact hne (by omega)
  -- the boxes of the column of the new box
  have h1 : ∏ b ∈ ν.cells, (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1)) /
      (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (ν.colLen b.2 - b.1)) =
      ∏ i ∈ range r, (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - 1 - r) - 1) /
        (q ^ ((ν.rowLen i : ℤ) - 1 - c) * t ^ ((i : ℤ) - r) - 1) := by
    rw [← prod_subset (filter_subset (fun b : ℕ × ℕ => b.2 = c) ν.cells) fun b hb hbi => by
        rw [hμcol, Function.update_of_ne fun e => hbi (mem_filter.2 ⟨hb, e⟩), div_self (hne1 b hb)],
      show ν.cells.filter (fun b : ℕ × ℕ => b.2 = c) = _ from col_eq_prod,
      prod_product_right, prod_singleton, hc]
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    have h2 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (hi.trans_eq hc.symm))
    rw [hμcol, hμrow, Function.update_self, Function.update_of_ne hi.ne, hc,
      e1 _ _ (ν.rowLen i - 1 - c) (i - 1 - r) (by omega) (by omega),
      e1 _ _ (ν.rowLen i - 1 - c) (i - r) (by omega) (by omega), neg_div_neg_eq]
  -- the boxes of the row of the new box
  have h2 : ∏ b ∈ ν.cells, (1 - q⁻¹ ^ (μ.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1)) /
      (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1)) =
      ∏ j ∈ range c, (q ^ ((j : ℤ) - 1 - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1) /
        (q ^ ((j : ℤ) - c) * t ^ ((ν.colLen j : ℤ) - 1 - r) - 1) := by
    rw [← prod_subset (filter_subset (fun b : ℕ × ℕ => b.1 = r) ν.cells) fun b hb hbi => by
        rw [hμrow, Function.update_of_ne fun e => hbi (mem_filter.2 ⟨hb, e⟩), div_self (hne2 b hb)],
      show ν.cells.filter (fun b : ℕ × ℕ => b.1 = r) = _ from row_eq_prod,
      prod_product, prod_singleton, hr]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have h2 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (hj.trans_eq hr.symm))
    rw [hμcol, hμrow, Function.update_self, Function.update_of_ne hj.ne, hr,
      e2 _ _ (j - 1 - c) (ν.colLen j - 1 - r) (by omega) (by omega),
      e2 _ _ (j - c) (ν.colLen j - 1 - r) (by omega) (by omega), neg_div_neg_eq]
  rw [← h1, ← h2, ← prod_mul_distrib, tangentClass, cotangentFactor,
    ← prod_mul_distrib, hμ, prod_insert hrc]
  congr 1
  · simp [hμrow, hμcol]
  · refine prod_congr rfl fun b hb => ?_
    rw [div_mul_div_comm, mul_div_cancel₀ _ (mul_ne_zero (hne1 b hb) (hne2 b hb))]

/-- **The coefficient of the addition of a box** through the factors of the boxes. -/
theorem coverFactor_eq {ν μ : YoungDiagram} (h : ν ⋖ μ) :
    coverFactor q t ν μ = (q * (q * t - 1))⁻¹ * (tangentClass q t ν / tangentClass q t μ) *
      ((addedWeight q t ν μ)⁻¹ * (q * t * addedWeight q t ν μ - 1)) *
      ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / addedWeight q t ν μ))⁻¹ := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  obtain ⟨r, hrc, hμ, hc, hrow, hcol⟩ := exists_row_of_covBy h
  have hw : addedWeight q t ν μ = q ^ ν.rowLen r * t ^ r := by
    rw [addedWeight, hμ, insert_sdiff_cancel hrc, prod_singleton]
  obtain ⟨P, h1, h2⟩ : ∃ P : K,
      tangentClass q t μ = (1 - t⁻¹) * (1 - q⁻¹) * (cotangentFactor q t ν μ * P) ∧
      ∏ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / addedWeight q t ν μ))⁻¹ =
        P * ((q⁻¹ * t⁻¹ - 1) / (q⁻¹ * t⁻¹ * (addedWeight q t ν μ)⁻¹ - 1)) := by
    refine ⟨_, tangentClass_of_covBy hqt rfl hc hμ hrc hrow hcol, ?_⟩
    have h3 : ∀ b ∈ ν.cells, (shuffleFactor q t (boxWeight q t b / addedWeight q t ν μ))⁻¹ =
        (shuffleFactor q t (q ^ ((b.2 : ℤ) - ν.rowLen r) * t ^ ((b.1 : ℤ) - r)))⁻¹ := fun b _ => by
      rw [hw, boxWeight, zpow_sub₀ hq, zpow_sub₀ ht, div_mul_div_comm]
      simp only [zpow_natCast]
    rw [prod_congr rfl h3, prod_inv_shuffleFactor hqt rfl hc]
    simp only [zpow_sub₀ hq, zpow_sub₀ ht, hw, zpow_neg_one, zpow_natCast, zpow_one]
    field_simp
  have hg := cotangentFactor_ne_zero hqt μ μ
  have hqt1 : q * t - 1 ≠ 0 := fun e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 1) (b := 1)
      (by simpa using sub_eq_zero.1 e)
    omega
  have hqt2 : q * t * addedWeight q t ν μ - 1 ≠ 0 := fun e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := ν.rowLen r + 1) (b := r + 1)
      (by
        rw [← sub_eq_zero.1 e, hw, zpow_add₀ hq, zpow_add₀ ht]
        simp only [zpow_natCast, zpow_one]
        ring)
    omega
  have hw0 : addedWeight q t ν μ ≠ 0 := hw ▸ mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)
  have hκ := cotangentFactor_ne_zero hqt ν μ
  rw [← tangentClass_eq, h1] at hg
  have hP : P ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hg)
  have hqt1' : 1 - q * t ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hqt1).symm
  have hqt2' : 1 - q * t * addedWeight q t ν μ ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hqt2).symm
  rw [h2, h1, coverFactor, pieriRatio_eq, ← tangentClass_eq]
  field_simp
  ring

end FurtherNotions.HilbertAction
