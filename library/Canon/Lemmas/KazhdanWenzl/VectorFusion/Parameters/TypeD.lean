/-
The column and the row in the graph of the weights of type D.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Weights

/-!
# Columns and rows of weights of type D

* `TubaWenzl.colWeight`, `TubaWenzl.rowWeight`: the weights `ε 0 + … + ε (j - 1)` and `j ε 0`.
* `TubaWenzl.eq_of_step_colWeight`, `TubaWenzl.eq_of_step_rowWeight`: their neighbours.
-/

namespace TubaWenzl

variable {m M : ℕ}

/-- A step changes only one coordinate. -/
theorem VectorStep.index_eq {n : ℕ} {x y : Fin n → ℤ} (h : VectorStep x y) {a b : Fin n}
    (ha : x a ≠ y a) (hb : x b ≠ y b) : a = b := by
  obtain ⟨i, rfl | rfl⟩ := h <;>
  · have key (l : Fin n) (hl : l ≠ i) : (Pi.single i 1 : Fin n → ℤ) l = 0 := Pi.single_eq_of_ne hl 1
    rw [show a = i from by_contra fun h => ha (by simp [key a h]),
      show b = i from by_contra fun h => hb (by simp [key b h])]

/-- The weight `ε 0 + … + ε (j - 1)`. -/
def colWeight (n j : ℕ) (i : Fin n) : ℤ := if i.val < j then 1 else 0

/-- The weight `j ε 0`. -/
def rowWeight (n j : ℕ) (i : Fin n) : ℤ := if i.val = 0 then j else 0

/-- The values of a weight after a step. -/
theorem add_single_apply {n : ℕ} (x : Fin n → ℤ) (i l : Fin n) (a : ℤ) :
    (x + Pi.single i a : Fin n → ℤ) l = x l + if l.val = i.val then a else 0 := by
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]

/-- The values of a weight after a step back. -/
theorem sub_single_apply {n : ℕ} (x : Fin n → ℤ) (i l : Fin n) (a : ℤ) :
    (x - Pi.single i a : Fin n → ℤ) l = x l - if l.val = i.val then a else 0 := by
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]

/-- The column without boxes. -/
theorem colWeight_zero (n : ℕ) : colWeight n 0 = 0 := by
  funext l
  simp [colWeight]

/-- The row without boxes. -/
theorem rowWeight_zero (n : ℕ) : rowWeight n 0 = 0 := by
  funext l
  simp [rowWeight]

/-- The row of one box is the column of one box. -/
theorem rowWeight_one (n : ℕ) : rowWeight n 1 = colWeight n 1 := by
  funext l
  simp [rowWeight, colWeight]

/-- A column with one more box. -/
theorem colWeight_succ {n j : ℕ} (hj : j < n) :
    colWeight n (j + 1) = colWeight n j + Pi.single ⟨j, hj⟩ 1 := by
  funext l
  simp only [add_single_apply, colWeight]
  split_ifs <;> omega

/-- One box more in a column is a step. -/
theorem vectorStep_colWeight {n j : ℕ} (hj : j < n) :
    VectorStep (colWeight n j) (colWeight n (j + 1)) :=
  ⟨⟨j, hj⟩, Or.inl (colWeight_succ hj)⟩

/-- A row with one more box. -/
theorem rowWeight_succ (j : ℕ) :
    rowWeight (m + 3) (j + 1) = rowWeight (m + 3) j + Pi.single 0 1 := by
  funext l
  simp only [add_single_apply, rowWeight, Fin.val_zero]
  split_ifs <;> omega

/-- The column of one box with one more box in the first row. -/
theorem colWeight_one_add : colWeight (m + 3) 1 + Pi.single 0 1 = rowWeight (m + 3) 2 := by
  rw [← rowWeight_one, ← rowWeight_succ]

/-- The row of one box with one more box in the second row. -/
theorem rowWeight_one_add : rowWeight (m + 3) 1 + Pi.single 1 1 = colWeight (m + 3) 2 := by
  rw [rowWeight_one, colWeight_succ (show 1 < m + 3 by omega)]
  rfl

/-- One box more in a row is a step. -/
theorem vectorStep_rowWeight (j : ℕ) :
    VectorStep (rowWeight (m + 3) j) (rowWeight (m + 3) (j + 1)) :=
  ⟨0, Or.inl (rowWeight_succ j)⟩

/-- The coordinates of a weight decrease. -/
theorem weightsD_le {n : ℕ} {x : Fin n → ℤ} (hx : x ∈ weightsD n M) {i j : ℕ} (hj : j < n)
    (h : i < j) : -x ⟨i, h.trans hj⟩ ≤ x ⟨j, hj⟩ ∧ x ⟨j, hj⟩ ≤ x ⟨i, h.trans hj⟩ :=
  abs_le.1 (hx.1 _ _ (Fin.lt_def.2 h))

/-- A weight is in the alcove if its coordinates decrease and the first two are small. -/
theorem mem_weightsD {n : ℕ} {x : Fin n → ℤ}
    (h : ∀ i j (hj : j < n) (hi : i < n), i < j → -x ⟨i, hi⟩ ≤ x ⟨j, hj⟩ ∧ x ⟨j, hj⟩ ≤ x ⟨i, hi⟩)
    (hM : ∀ (h0 : 0 < n) (h1 : 1 < n), x ⟨0, h0⟩ + x ⟨1, h1⟩ ≤ M) : x ∈ weightsD n M :=
  ⟨fun i j hij => abs_le.2 (h i j j.2 i.2 hij), fun i j hi hj => by
    obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    obtain rfl : i = 0 := hi
    obtain rfl : j = 1 := hj
    exact hM _ _⟩

/-- Columns are in the alcove. -/
theorem colWeight_mem (hM : 2 ≤ M) (n j : ℕ) : colWeight n j ∈ weightsD n M :=
  mem_weightsD (fun a b _ _ hab => by simp only [colWeight]; split_ifs <;> omega)
    fun _ _ => by simp only [colWeight]; split_ifs <;> omega

/-- Columns with one more box in the first row are in the alcove. -/
theorem colWeight_add_mem (hM : 3 ≤ M) {j : ℕ} (hj : 1 ≤ j) :
    colWeight (m + 3) j + Pi.single 0 1 ∈ weightsD (m + 3) M :=
  mem_weightsD
    (fun a b _ _ hab => by
      simp only [add_single_apply, colWeight, Fin.val_zero]; split_ifs <;> omega)
    fun _ _ => by
      simp only [add_single_apply, colWeight, Fin.val_zero, one_ne_zero, if_false]
      split_ifs <;> omega

/-- The second half of the longest column is in the alcove. -/
theorem colWeight_sub_mem (hM : 2 ≤ M) :
    colWeight (m + 3) (m + 2) - Pi.single (Fin.last _) 1 ∈ weightsD (m + 3) M :=
  mem_weightsD
    (fun a b _ _ hab => by
      simp only [sub_single_apply, colWeight, Fin.val_last]; split_ifs <;> omega)
    fun _ _ => by simp only [sub_single_apply, colWeight, Fin.val_last]; split_ifs <;> omega

/-- Rows are in the alcove up to the length `M`. -/
theorem rowWeight_mem_iff {j : ℕ} : rowWeight (m + 3) j ∈ weightsD (m + 3) M ↔ j ≤ M := by
  refine ⟨fun h => ?_, fun h => mem_weightsD (fun a b _ _ hab => by
    simp only [rowWeight]; split_ifs <;> omega) fun _ _ => by
      simp only [rowWeight, if_true, one_ne_zero, if_false]; omega⟩
  have := h.2 0 1 rfl rfl
  simp only [rowWeight, Fin.val_zero, if_true, Fin.val_one, one_ne_zero, if_false] at this
  omega

/-- Rows with one box in the second row are in the alcove up to the length `M - 1`. -/
theorem rowWeight_add_mem_iff {j : ℕ} (h1 : 1 ≤ j) :
    rowWeight (m + 3) j + Pi.single 1 1 ∈ weightsD (m + 3) M ↔ j + 1 ≤ M := by
  refine ⟨fun h => ?_, fun h => mem_weightsD (fun a b _ _ hab => by
    simp only [add_single_apply, rowWeight, Fin.val_one]; split_ifs <;> omega) fun _ _ => by
      simp only [add_single_apply, rowWeight, Fin.val_one, if_true, one_ne_zero, if_false,
        zero_ne_one]
      omega⟩
  have := h.2 0 1 rfl rfl
  simp only [add_single_apply, rowWeight, Fin.val_zero, if_true, Fin.val_one, one_ne_zero,
    if_false, zero_ne_one] at this
  omega

/-- The neighbours of a column. -/
theorem eq_of_step_colWeight {j : ℕ} (hj : j ≤ m + 2) {y : Fin (m + 3) → ℤ}
    (hy : y ∈ weightsD (m + 3) M) (h : VectorStep (colWeight (m + 3) j) y) :
    (0 < j ∧ y = colWeight (m + 3) (j - 1)) ∨ y = colWeight (m + 3) (j + 1) ∨
      y = colWeight (m + 3) j + Pi.single 0 1 ∨
        (j = m + 2 ∧ y = colWeight (m + 3) j - Pi.single (Fin.last _) 1) := by
  obtain ⟨⟨i, hi⟩, rfl | rfl⟩ := h
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact Or.inr (Or.inr (Or.inl rfl))
    have := (weightsD_le hy hi (Nat.sub_one_lt_of_lt h0)).2
    simp only [add_single_apply, colWeight] at this
    obtain rfl : i = j := by split_ifs at this <;> omega
    refine Or.inr (Or.inl (funext fun l => ?_))
    simp only [add_single_apply, colWeight]
    split_ifs <;> omega
  · rcases (show i = m + 2 ∨ i + 1 < m + 3 by omega) with rfl | hi'
    · have := (weightsD_le hy hi (Nat.lt_succ_self (m + 1))).1
      simp only [sub_single_apply, colWeight] at this
      exact Or.inr (Or.inr (Or.inr ⟨by split_ifs at this <;> omega, rfl⟩))
    have := (weightsD_le hy hi' i.lt_succ_self).2
    simp only [sub_single_apply, colWeight] at this
    obtain rfl : i + 1 = j := by split_ifs at this <;> omega
    refine Or.inl ⟨i.succ_pos, funext fun l => ?_⟩
    simp only [sub_single_apply, colWeight]
    split_ifs <;> omega

/-- The neighbours of a row. -/
theorem eq_of_step_rowWeight {j : ℕ} {y : Fin (m + 3) → ℤ} (hy : y ∈ weightsD (m + 3) M)
    (h : VectorStep (rowWeight (m + 3) j) y) :
    (0 < j ∧ y = rowWeight (m + 3) (j - 1)) ∨ y = rowWeight (m + 3) (j + 1) ∨
      y = rowWeight (m + 3) j + Pi.single 1 1 := by
  obtain ⟨⟨i, hi⟩, rfl | rfl⟩ := h
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · refine Or.inr (Or.inl (funext fun l => ?_))
      simp only [add_single_apply, rowWeight]
      split_ifs <;> omega
    have := (weightsD_le hy hi (Nat.sub_one_lt_of_lt h0)).2
    simp only [add_single_apply, rowWeight] at this
    obtain rfl : i = 1 := by split_ifs at this <;> omega
    exact Or.inr (Or.inr rfl)
  · rcases (show i = m + 2 ∨ i + 1 < m + 3 by omega) with rfl | hi'
    · have := (weightsD_le hy hi (Nat.lt_succ_self (m + 1))).1
      simp only [sub_single_apply, rowWeight] at this
      exfalso
      split_ifs at this <;> omega
    have := (weightsD_le hy hi' i.lt_succ_self).2
    simp only [sub_single_apply, rowWeight] at this
    obtain ⟨rfl, hj⟩ : i = 0 ∧ 0 < j := by split_ifs at this <;> omega
    refine Or.inl ⟨hj, funext fun l => ?_⟩
    simp only [sub_single_apply, rowWeight]
    split_ifs <;> omega

/-- The neighbours of the sum of all `ε i`. -/
theorem eq_of_step_colWeight_self {y : Fin (m + 3) → ℤ} (hy : y ∈ weightsD (m + 3) M)
    (h : VectorStep (colWeight (m + 3) (m + 3)) y) :
    y = colWeight (m + 3) (m + 2) ∨ y = colWeight (m + 3) (m + 3) + Pi.single 0 1 := by
  obtain ⟨⟨i, hi⟩, rfl | rfl⟩ := h
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact Or.inr rfl
    have := (weightsD_le hy hi (Nat.sub_one_lt_of_lt h0)).2
    simp only [add_single_apply, colWeight] at this
    split_ifs at this <;> omega
  · rcases (show i = m + 2 ∨ i + 1 < m + 3 by omega) with rfl | hi'
    · refine Or.inl (funext fun l => ?_)
      simp only [sub_single_apply, colWeight]
      split_ifs <;> omega
    have := (weightsD_le hy hi' i.lt_succ_self).2
    simp only [sub_single_apply, colWeight] at this
    split_ifs at this <;> omega

end TubaWenzl
