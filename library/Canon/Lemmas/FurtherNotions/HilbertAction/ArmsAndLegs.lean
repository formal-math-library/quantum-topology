/-
Products over the arms and legs of a Young diagram as products over its rows.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.CoverRows
import Mathlib.Tactic.FieldSimp

/-!
# Arms, legs and rows

When a box is added to a Young diagram at the end of row `i`, the arms of the boxes in this row and
the legs of the boxes above the new box grow by `1`.  The change of a product over arms and legs is
a product over the rows.

## Main results

* `FurtherNotions.HilbertAction.prod_row_mul`: the product over the boxes to the left of the new box.
* `FurtherNotions.HilbertAction.prod_cells_div_mul`: the product over all boxes.
-/

namespace FurtherNotions.HilbertAction

open Finset YoungDiagram

variable {K : Type*} [Field K]

/-- A telescoping product of quotients. -/
theorem prod_Ico_succ_div {f : ℕ → K} (hf : ∀ c, f c ≠ 0) {a b : ℕ} (h : a ≤ b) :
    ∏ c ∈ Ico a b, f (c + 1) / f c = f b / f a := by
  induction b, h using Nat.le_induction with
  | base => rw [Ico_self, prod_empty, div_self (hf a)]
  | succ b hb ih => rw [prod_Ico_succ_top hb, ih, div_mul_div_cancel₀' (hf b)]

variable {q T : K} (h : ∀ a k : ℕ, 0 < k → q ^ a * T ^ k ≠ 1)

include h

/-- The boxes of row `i` that are at the foot of their column in the rows before `m`. -/
theorem prod_row_mul (ν : YoungDiagram) {i m : ℕ} (hm : i < m) :
    (∏ c ∈ Ico (ν.rowLen m) (ν.rowLen i), (1 - q ^ (ν.rowLen i - c - 1) * T ^ (ν.colLen c - i)) /
        (1 - q ^ (ν.rowLen i - c) * T ^ (ν.colLen c - i))) *
        (1 - q ^ (ν.rowLen i - ν.rowLen m) * T ^ (m - i)) =
      (1 - T) * ∏ l ∈ Ico (i + 1) m, (1 - q ^ (ν.rowLen i - ν.rowLen l) * T ^ (l + 1 - i)) /
        (1 - q ^ (ν.rowLen i - ν.rowLen l) * T ^ (l - i)) := by
  have hne : ∀ a k : ℕ, 0 < k → 1 - q ^ a * T ^ k ≠ 0 := fun a k hk =>
    sub_ne_zero.2 (h a k hk).symm
  -- the boxes whose columns end in row `m`
  have hstep : ∀ m, i ≤ m → ∏ c ∈ Ico (ν.rowLen (m + 1)) (ν.rowLen m),
      (1 - q ^ (ν.rowLen i - c - 1) * T ^ (ν.colLen c - i)) /
        (1 - q ^ (ν.rowLen i - c) * T ^ (ν.colLen c - i)) =
      (1 - q ^ (ν.rowLen i - ν.rowLen m) * T ^ (m + 1 - i)) /
        (1 - q ^ (ν.rowLen i - ν.rowLen (m + 1)) * T ^ (m + 1 - i)) := fun m him => by
    rw [← prod_Ico_succ_div (f := fun c => 1 - q ^ (ν.rowLen i - c) * T ^ (m + 1 - i))
      (fun c => hne _ _ (by omega)) (ν.rowLen_anti m (m + 1) (Nat.le_succ m))]
    refine prod_congr rfl fun c hc => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hc
    have h3 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h2)
    have h4 : ¬ m + 1 < ν.colLen c := fun h4 =>
      absurd (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h4)) (by omega)
    rw [show ν.colLen c = m + 1 by omega, Nat.sub_sub]
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, hstep i le_rfl, Ico_self, prod_empty, Nat.add_sub_cancel_left,
      Nat.sub_self, pow_zero, one_mul, pow_one, mul_one,
      div_mul_cancel₀ _ (by simpa using hne (ν.rowLen i - ν.rowLen (i + 1)) 1 one_pos)]
  | succ m hm ih =>
    rw [← prod_Ico_consecutive _ (ν.rowLen_anti m (m + 1) (Nat.le_succ m))
      (ν.rowLen_anti i m (by omega)), hstep m (by omega), prod_Ico_succ_top hm, ← mul_assoc, ← ih]
    have h1 := hne (ν.rowLen i - ν.rowLen m) (m - i) (by omega)
    have h2 := hne (ν.rowLen i - ν.rowLen (m + 1)) (m + 1 - i) (by omega)
    rw [mul_right_comm, div_mul_cancel₀ _ h2, mul_assoc, mul_div_cancel₀ _ h1, mul_comm]

omit h in
/-- A product over all places but one. -/
theorem prod_erase_fin {n : ℕ} (g : ℕ → K) (j : Fin (n + 1)) :
    ∏ l ∈ univ.erase j, g l = (∏ l ∈ range j, g l) * ∏ l ∈ Ico ((j : ℕ) + 1) (n + 1), g l := by
  rw [← prod_union (disjoint_left.2 fun a h1 h2 => by
    have := mem_range.1 h1
    have := (mem_Ico.1 h2).1
    omega)]
  refine prod_nbij (fun l => (l : ℕ)) (fun l hl => ?_) (fun a _ b _ e => Fin.ext e)
    (fun a ha => ?_) fun _ _ => rfl
  · have hne : (l : ℕ) ≠ j := fun e => ne_of_mem_erase hl (Fin.ext e)
    have := l.2
    simp only [mem_union, mem_range, mem_Ico]
    omega
  · simp only [coe_union, coe_range, coe_Ico, Set.mem_union, Set.mem_Iio, Set.mem_Ico] at ha
    have := j.2
    refine ⟨⟨a, by omega⟩, ?_, rfl⟩
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
      Fin.ext_iff]
    omega

variable (h' : ∀ a k : ℕ, a ≠ 0 ∨ k ≠ 0 → q ^ a * T ^ k ≠ 1)

omit h in
include h' in
/-- **The product over the boxes** by which the tangent characters at two fixed points differ. -/
theorem prod_cells_div_mul {ν μ : YoungDiagram} {i n : ℕ} (hi : i ≤ n)
    (hn : ν.colLen 0 ≤ n + 1) (hcol : ν.colLen (ν.rowLen i) = i)
    (hμrow : μ.rowLen = Function.update ν.rowLen i (ν.rowLen i + 1))
    (hμcol : μ.colLen = Function.update ν.colLen (ν.rowLen i) (i + 1)) :
    (∏ b ∈ ν.cells, ((1 - q ^ (ν.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) *
          (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (ν.colLen b.2 - b.1 - 1))) /
        ((1 - q ^ (μ.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) *
          (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (μ.colLen b.2 - b.1 - 1)))) *
        (1 - q ^ ν.rowLen i * T ^ (n + 1 - i)) =
      (1 - T) * ((∏ l ∈ range i, (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * T⁻¹ ^ (i - l - 1)) /
          (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * T⁻¹ ^ (i - l))) *
        ∏ l ∈ Ico (i + 1) (n + 1), (1 - q ^ (ν.rowLen i - ν.rowLen l) * T ^ (l + 1 - i)) /
          (1 - q ^ (ν.rowLen i - ν.rowLen l) * T ^ (l - i))) := by
  have hne : ∀ a k : ℕ, a ≠ 0 ∨ k ≠ 0 → 1 - q ^ a * T ^ k ≠ 0 := fun a k hk =>
    sub_ne_zero.2 (h' a k hk).symm
  have hne' : ∀ a k : ℕ, a ≠ 0 ∨ k ≠ 0 → 1 - q⁻¹ ^ a * T⁻¹ ^ k ≠ 0 := fun a k hk e =>
    h' a k hk (by
      rw [inv_pow, inv_pow, ← mul_inv] at e
      exact inv_eq_one.1 (sub_eq_zero.1 e).symm)
  have hmem : ∀ b ∈ ν.cells, b.2 < ν.rowLen b.1 ∧ b.1 < ν.colLen b.2 := fun b hb =>
    ⟨mem_iff_lt_rowLen.1 ((mem_cells _).1 hb), mem_iff_lt_colLen.1 ((mem_cells _).1 hb)⟩
  -- the boxes of the row of the new box
  have h1 : ∏ b ∈ ν.cells, (1 - q ^ (ν.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) /
      (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) =
      ∏ c ∈ Ico (ν.rowLen (n + 1)) (ν.rowLen i),
        (1 - q ^ (ν.rowLen i - c - 1) * T ^ (ν.colLen c - i)) /
          (1 - q ^ (ν.rowLen i - c) * T ^ (ν.colLen c - i)) := by
    rw [← prod_subset (filter_subset (fun b : ℕ × ℕ => b.1 = i) ν.cells) fun b hb hbi => ?_,
      show ν.cells.filter (fun b : ℕ × ℕ => b.1 = i) = _ from row_eq_prod, prod_product,
      prod_singleton, rowLen_eq_zero_of_colLen_zero_le hn, ← range_eq_Ico]
    · refine prod_congr rfl fun c hc => ?_
      rw [hμrow, Function.update_self, show ν.rowLen i + 1 - c - 1 = ν.rowLen i - c by omega]
    · have hbi' : b.1 ≠ i := fun e => hbi (mem_filter.2 ⟨hb, e⟩)
      have := hmem b hb
      rw [hμrow, Function.update_of_ne hbi', div_self (hne _ _ (by omega))]
  -- the boxes of the column of the new box
  have h2 : ∏ b ∈ ν.cells, (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (ν.colLen b.2 - b.1 - 1)) /
      (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (μ.colLen b.2 - b.1 - 1)) =
      ∏ l ∈ range i, (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * T⁻¹ ^ (i - l - 1)) /
          (1 - q⁻¹ ^ (ν.rowLen l - ν.rowLen i) * T⁻¹ ^ (i - l)) := by
    rw [← prod_subset (filter_subset (fun b : ℕ × ℕ => b.2 = ν.rowLen i) ν.cells)
        fun b hb hbi => ?_,
      show ν.cells.filter (fun b : ℕ × ℕ => b.2 = ν.rowLen i) = _ from col_eq_prod,
      prod_product_right, prod_singleton, hcol]
    · refine prod_congr rfl fun l hl => ?_
      rw [hμcol, Function.update_self, hcol, show i + 1 - l - 1 = i - l by omega]
    · have hbi' : b.2 ≠ ν.rowLen i := fun e => hbi (mem_filter.2 ⟨hb, e⟩)
      have := hmem b hb
      rw [hμcol, Function.update_of_ne hbi', div_self (hne' _ _ (by omega))]
  have h3 := prod_row_mul (fun a k hk => h' a k (Or.inr hk.ne')) ν (Nat.lt_succ_of_le hi)
  rw [Nat.succ_eq_add_one, rowLen_eq_zero_of_colLen_zero_le hn, Nat.sub_zero] at h3
  rw [rowLen_eq_zero_of_colLen_zero_le hn] at h1
  simp only [mul_div_mul_comm, prod_mul_distrib]
  rw [h1, h2, mul_right_comm, h3]
  ring

end FurtherNotions.HilbertAction
