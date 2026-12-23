/-
The addable and removable corners of a Young diagram and their contents.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Tactic.Abel

/-!
# Corners of Young diagrams and their contents

A box is added or removed at the end of a row. The content of a box is its column minus its row.
For every function `e` on the contents the sum over the addable boxes minus the sum over the
removable ones telescopes along the rows; so it changes by `e (c + 1) + e (c - 1) - 2 e c` when
a box of content `c` is added.

## Main definitions

* `TubaWenzl.addRows`, `TubaWenzl.remRows`: the rows in which a box can be added or removed.
* `TubaWenzl.addRow`, `TubaWenzl.removeRow`: the diagrams with this box added or removed.
* `TubaWenzl.addContent`, `TubaWenzl.remContent`: the contents of these boxes;
  `TubaWenzl.contentSum`: the sum of the contents of all boxes.

## Main results

* `TubaWenzl.corner_sum`, `TubaWenzl.corner_sum_addRow`: the telescoping sum and the step rule.
* `TubaWenzl.addContents_addRow`: the step rule for the multisets of contents.
-/

namespace TubaWenzl

open Finset

/-- The content of a cell. -/
def cellContent (x : ℕ × ℕ) : ℤ := x.2 - x.1

/-- The sum of the contents of the boxes. -/
def contentSum (μ : YoungDiagram) : ℤ := ∑ x ∈ μ.cells, cellContent x

/-- The content of a box added at the end of the row `i`. -/
def addContent (μ : YoungDiagram) (i : ℕ) : ℤ := μ.rowLen i - i

/-- The content of the box at the end of the row `i`. -/
def remContent (μ : YoungDiagram) (i : ℕ) : ℤ := μ.rowLen i - i - 1

/-- The rows in which a box can be added. -/
def addRows (μ : YoungDiagram) : Finset ℕ :=
  (range (μ.colLen 0 + 1)).filter fun i => i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1)

/-- The rows in which a box can be removed. -/
def remRows (μ : YoungDiagram) : Finset ℕ :=
  (range (μ.colLen 0)).filter fun i => μ.rowLen (i + 1) < μ.rowLen i

variable {μ ν : YoungDiagram} {i j : ℕ}

/-- A row is nonempty exactly when its index is below the height of the diagram. -/
theorem rowLen_pos_iff : 0 < μ.rowLen i ↔ i < μ.colLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

/-- A row is empty exactly when its index is at least the height of the diagram. -/
theorem rowLen_eq_zero_iff : μ.rowLen i = 0 ↔ μ.colLen 0 ≤ i := by
  rw [← not_lt, ← rowLen_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- A box can be added to the first row, and to any row shorter than the one above it. -/
theorem mem_addRows : i ∈ addRows μ ↔ i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1) := by
  refine mem_filter.trans ⟨And.right, fun h => ⟨mem_range.2 ?_, h⟩⟩
  rcases h with rfl | h
  · exact Nat.succ_pos _
  · have := rowLen_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) h)
    omega

/-- A box can be removed from a row exactly when the row below it is shorter. -/
theorem mem_remRows : i ∈ remRows μ ↔ μ.rowLen (i + 1) < μ.rowLen i :=
  mem_filter.trans ⟨And.right, fun h =>
    ⟨mem_range.2 (rowLen_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) h)), h⟩⟩

/-- No box can be removed from the empty diagram. -/
theorem remRows_bot : remRows ⊥ = ∅ :=
  eq_empty_of_forall_notMem fun _ h => absurd
    (YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_le_of_lt (Nat.zero_le _) (mem_remRows.1 h)))
    (YoungDiagram.notMem_bot _)

/-- A box can be added to the empty diagram in the first row only. -/
theorem addRows_bot : addRows ⊥ = {0} := by
  ext i
  rw [mem_addRows, mem_singleton]
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  exact YoungDiagram.notMem_bot _
    (YoungDiagram.mem_iff_lt_rowLen.2 (lt_of_le_of_lt (Nat.zero_le _) h'))

/-- A diagram other than the empty one has a box that can be removed in its last row. -/
theorem last_mem_remRows (h : μ ≠ ⊥) : μ.colLen 0 - 1 ∈ remRows μ := by
  have hne : 0 < μ.colLen 0 := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    refine h (YoungDiagram.ext (eq_empty_of_forall_notMem fun c hc => ?_))
    obtain ⟨a, b⟩ := c
    have := rowLen_pos_iff.1
      (lt_of_le_of_lt (Nat.zero_le _) (YoungDiagram.mem_iff_lt_rowLen.1 ((μ.mem_cells _).1 hc)))
    omega
  rw [mem_remRows, rowLen_eq_zero_iff.2 (by omega), rowLen_pos_iff]
  omega

/-- The contents of the ends of the rows decrease strictly. -/
theorem addContent_strictAnti (μ : YoungDiagram) : StrictAnti (addContent μ) := fun i j h => by
  have := μ.rowLen_anti i j h.le
  simp only [addContent]
  omega

/-- Boxes addable in different rows have different contents. -/
theorem addContent_injective (μ : YoungDiagram) : Function.Injective (addContent μ) :=
  (addContent_strictAnti μ).injective

/-- The content of the last box of a row is one less than that of the box after it. -/
theorem remContent_eq (μ : YoungDiagram) (i : ℕ) : remContent μ i = addContent μ i - 1 := rfl

/-- Last boxes of different rows have different contents. -/
theorem remContent_injective (μ : YoungDiagram) : Function.Injective (remContent μ) :=
  fun i j h => addContent_injective μ (by simpa [remContent_eq] using h)

/-- Two boxes that can be removed have contents at distance at least two. -/
theorem remContent_add_two_le (hi : i ∈ remRows μ) (h : i < j) :
    remContent μ j + 2 ≤ remContent μ i := by
  have := mem_remRows.1 hi
  have := μ.rowLen_anti (i + 1) j h
  simp only [remContent]
  omega

/-- A box that can be added and a box that can be removed have different contents. -/
theorem addContent_ne_remContent (hi : i ∈ addRows μ) (hj : j ∈ remRows μ) :
    addContent μ i ≠ remContent μ j := by
  have h1 := mem_addRows.1 hi
  have h2 := mem_remRows.1 hj
  simp only [addContent, remContent]
  rcases lt_trichotomy i j with h | rfl | h
  · have := μ.rowLen_anti i j h.le; omega
  · omega
  · have h3 := μ.rowLen_anti (j + 1) i h
    rcases h1 with h1 | h1
    · omega
    · omega

/-- The removable box of a row as a cell. -/
theorem exists_cell_remContent (hi : i ∈ remRows μ) :
    ∃ x ∈ μ, cellContent x = remContent μ i := by
  have := mem_remRows.1 hi
  refine ⟨(i, μ.rowLen i - 1), YoungDiagram.mem_iff_lt_rowLen.2 (by omega), ?_⟩
  simp only [cellContent, remContent]
  omega

/-! ### The sum over the corners -/

/-- The sum over the addable boxes minus the sum over the removable ones telescopes. -/
theorem corner_sum {G : Type*} [AddCommGroup G] (e : ℤ → G) (μ : YoungDiagram) {n : ℕ}
    (hn : μ.colLen 0 ≤ n) :
    (∑ i ∈ addRows μ, e (addContent μ i)) - ∑ i ∈ remRows μ, e (remContent μ i) =
      (∑ i ∈ range n, (e (μ.rowLen i - i) - e (μ.rowLen i - i - 1))) + e (-n) := by
  have hA : addRows μ = (range (n + 1)).filter fun i => i = 0 ∨ μ.rowLen i < μ.rowLen (i - 1) := by
    ext i
    rw [mem_addRows, mem_filter, mem_range]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    have := mem_range.1 (mem_filter.1 (mem_addRows.2 h)).1
    omega
  have hR : remRows μ = (range n).filter fun i => μ.rowLen (i + 1) < μ.rowLen i := by
    ext i
    rw [mem_remRows, mem_filter, mem_range]
    exact ⟨fun h => ⟨(mem_range.1 (mem_filter.1 (mem_remRows.2 h)).1).trans_le hn, h⟩, And.right⟩
  have hlast : e (μ.rowLen n - n) = e (-n) := by simp [rowLen_eq_zero_iff.2 hn]
  have key : ∀ f g : ℕ → G, (∑ i ∈ range n, (f i - g i)) + f n =
      (∑ i ∈ range n, (f (i + 1) - g i)) + f 0 := fun f g => by
    rw [sum_sub_distrib, sum_sub_distrib, sub_add_eq_add_sub, ← sum_range_succ, sum_range_succ',
      add_sub_right_comm]
  rw [hA, hR, sum_filter, sum_filter, sum_range_succ' _ n, if_pos (Or.inl rfl), add_sub_right_comm,
    ← sum_sub_distrib, ← hlast,
    key (fun i => e (μ.rowLen i - i)) fun i => e (μ.rowLen i - i - 1)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) rfl
  simp only [addContent, remContent, Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
  by_cases h : μ.rowLen (i + 1) < μ.rowLen i
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, sub_zero, eq_comm, sub_eq_zero]
    have := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
    congr 1
    omega

/-- The numbers of addable and removable boxes differ by one. -/
theorem card_addRows (μ : YoungDiagram) : (addRows μ).card = (remRows μ).card + 1 := by
  have h := corner_sum (fun _ => (1 : ℤ)) μ le_rfl
  simp at h
  omega

/-- The contents of the addable boxes add up to those of the removable ones. -/
theorem sum_addContent (μ : YoungDiagram) :
    ∑ i ∈ addRows μ, addContent μ i = ∑ i ∈ remRows μ, remContent μ i := by
  have h := corner_sum (fun c => c) μ le_rfl
  simp only [sub_sub_cancel, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  omega

/-! ### Adding and removing a box -/

/-- The diagram with one more box in the row `i`, if one can be added there. -/
def addRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : i ∈ addRows μ then
    { cells := insert (i, μ.rowLen i) μ.cells
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨c, d⟩ hle hab
        obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hle
        simp only [mem_coe, mem_insert, YoungDiagram.mem_cells, Prod.mk.injEq] at hab ⊢
        rw [YoungDiagram.mem_iff_lt_rowLen] at hab ⊢
        rcases hab with ⟨rfl, rfl⟩ | hab
        · rcases h1.eq_or_lt with rfl | h1
          · omega
          · have := μ.rowLen_anti c (a - 1) (by omega)
            have := mem_addRows.1 h
            omega
        · have := μ.rowLen_anti c a h1
          omega }
  else μ

/-- The diagram with one box less in the row `i`, if one can be removed there. -/
def removeRow (μ : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : i ∈ remRows μ then
    { cells := μ.cells.erase (i, μ.rowLen i - 1)
      isLowerSet := by
        rintro ⟨a, b⟩ ⟨c, d⟩ hle hab
        obtain ⟨h1, h2⟩ : c ≤ a ∧ d ≤ b := hle
        simp only [mem_coe, mem_erase, YoungDiagram.mem_cells, ne_eq, Prod.mk.injEq] at hab ⊢
        rw [YoungDiagram.mem_iff_lt_rowLen] at hab ⊢
        have hlt := mem_remRows.1 h
        have := μ.rowLen_anti c a h1
        refine ⟨fun e => ?_, by omega⟩
        obtain ⟨rfl, rfl⟩ := e
        rcases h1.eq_or_lt with rfl | h1
        · exact hab.1 ⟨rfl, by omega⟩
        · have := μ.rowLen_anti (c + 1) a h1
          omega }
  else μ

/-- A diagram is given by the lengths of its rows. -/
theorem ext_rowLen (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν := by
  refine YoungDiagram.ext (Finset.ext fun ⟨a, b⟩ => ?_)
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h a]

/-- A smaller diagram has shorter rows. -/
theorem rowLen_mono (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  by_contra hlt
  have hm : (i, ν.rowLen i) ∈ ν := h (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hlt))
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 hm)

/-- A smaller diagram has shorter columns. -/
theorem colLen_mono (h : μ ≤ ν) (j : ℕ) : μ.colLen j ≤ ν.colLen j := by
  by_contra hlt
  have hm : (ν.colLen j, j) ∈ ν := h (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1 hm)

/-- Adding a box in a row inserts the cell after the end of the row. -/
theorem cells_addRow (h : i ∈ addRows μ) :
    (addRow μ i).cells = insert (i, μ.rowLen i) μ.cells := by
  rw [addRow, dif_pos h]

/-- Removing a box from a row erases the last cell of the row. -/
theorem cells_removeRow (h : i ∈ remRows μ) :
    (removeRow μ i).cells = μ.cells.erase (i, μ.rowLen i - 1) := by
  rw [removeRow, dif_pos h]

/-- A diagram is contained in the diagram with a box added. -/
theorem le_addRow (h : i ∈ addRows μ) : μ ≤ addRow μ i :=
  YoungDiagram.cells_subset_iff.1 (by rw [cells_addRow h]; exact subset_insert _ _)

/-- The diagram with a box removed is contained in the diagram. -/
theorem removeRow_le (h : i ∈ remRows μ) : removeRow μ i ≤ μ :=
  YoungDiagram.cells_subset_iff.1 (by rw [cells_removeRow h]; exact erase_subset _ _)

/-- Adding a box increases the number of boxes by one. -/
theorem card_addRow (h : i ∈ addRows μ) : (addRow μ i).card = μ.card + 1 := by
  rw [YoungDiagram.card, cells_addRow h, card_insert_of_notMem]
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  exact lt_irrefl _

/-- Removing a box decreases the number of boxes by one. -/
theorem card_removeRow (h : i ∈ remRows μ) : (removeRow μ i).card + 1 = μ.card := by
  have hm : (i, μ.rowLen i - 1) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    have := mem_remRows.1 h
    omega
  rw [YoungDiagram.card, cells_removeRow h, card_erase_add_one hm]

/-- Adding a box lengthens the chosen row by one and keeps the others. -/
theorem rowLen_addRow (h : i ∈ addRows μ) (j : ℕ) :
    (addRow μ i).rowLen j = if j = i then μ.rowLen i + 1 else μ.rowLen j := by
  refine eq_of_forall_lt_iff fun b => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells, cells_addRow h, mem_insert,
    YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Prod.mk.injEq]
  split_ifs with e
  · subst e; omega
  · simp [e]

/-- Removing a box shortens the chosen row by one and keeps the others. -/
theorem rowLen_removeRow (h : i ∈ remRows μ) (j : ℕ) :
    (removeRow μ i).rowLen j = if j = i then μ.rowLen i - 1 else μ.rowLen j := by
  have := mem_remRows.1 h
  refine eq_of_forall_lt_iff fun b => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells, cells_removeRow h, mem_erase,
    YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, ne_eq, Prod.mk.injEq]
  split_ifs with e
  · subst e; omega
  · simp [e]

/-- An added box can be removed again. -/
theorem mem_remRows_addRow (h : i ∈ addRows μ) : i ∈ remRows (addRow μ i) := by
  rw [mem_remRows, rowLen_addRow h, rowLen_addRow h, if_pos rfl, if_neg (Nat.succ_ne_self i)]
  have := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
  omega

/-- A removed box can be added again. -/
theorem mem_addRows_removeRow (h : i ∈ remRows μ) : i ∈ addRows (removeRow μ i) := by
  rw [mem_addRows, rowLen_removeRow h, rowLen_removeRow h, if_pos rfl]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact Or.inl h0
  · rw [if_neg (by omega)]
    have := μ.rowLen_anti (i - 1) i (by omega)
    have := mem_remRows.1 h
    omega

/-- Adding back a removed box gives the diagram. -/
theorem addRow_removeRow (h : i ∈ remRows μ) : addRow (removeRow μ i) i = μ := by
  refine ext_rowLen fun j => ?_
  rw [rowLen_addRow (mem_addRows_removeRow h), rowLen_removeRow h, rowLen_removeRow h, if_pos rfl]
  have := mem_remRows.1 h
  rcases eq_or_ne j i with rfl | e
  · rw [if_pos rfl]; omega
  · rw [if_neg e, if_neg e]

/-- Removing an added box gives the diagram. -/
theorem removeRow_addRow (h : i ∈ addRows μ) : removeRow (addRow μ i) i = μ := by
  refine ext_rowLen fun j => ?_
  rw [rowLen_removeRow (mem_remRows_addRow h), rowLen_addRow h, rowLen_addRow h, if_pos rfl]
  rcases eq_or_ne j i with rfl | e
  · rw [if_pos rfl]; omega
  · rw [if_neg e, if_neg e]

/-- The added box has the content it was added with. -/
theorem remContent_addRow (h : i ∈ addRows μ) : remContent (addRow μ i) i = addContent μ i := by
  simp only [remContent, addContent, rowLen_addRow h, if_pos]
  omega

/-- The removed box has the content it was removed with. -/
theorem addContent_removeRow (h : i ∈ remRows μ) :
    addContent (removeRow μ i) i = remContent μ i := by
  rw [← remContent_addRow (mem_addRows_removeRow h), addRow_removeRow h]

/-- Adding a box adds its content to the sum of the contents. -/
theorem contentSum_addRow (h : i ∈ addRows μ) :
    contentSum (addRow μ i) = contentSum μ + addContent μ i := by
  rw [contentSum, cells_addRow h, sum_insert, add_comm]
  · rfl
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _

/-- Removing a box subtracts its content from the sum of the contents. -/
theorem contentSum_removeRow (h : i ∈ remRows μ) :
    contentSum (removeRow μ i) = contentSum μ - remContent μ i := by
  have e := contentSum_addRow (mem_addRows_removeRow h)
  rw [addRow_removeRow h, addContent_removeRow h] at e
  omega

/-- Adding a box in one row does not move the next box of another row. -/
theorem addContent_addRow_of_ne (h : i ∈ addRows μ) (hij : j ≠ i) :
    addContent (addRow μ i) j = addContent μ j := by
  simp only [addContent, rowLen_addRow h, if_neg hij]

/-- Removing a box from one row does not move the last box of another row. -/
theorem remContent_removeRow_of_ne (h : i ∈ remRows μ) (hij : j ≠ i) :
    remContent (removeRow μ i) j = remContent μ j := by
  simp only [remContent, rowLen_removeRow h, if_neg hij]

/-- Two successive boxes have different contents. -/
theorem addContent_addRow_ne (h : i ∈ addRows μ) (j : ℕ) :
    addContent (addRow μ i) j ≠ addContent μ i := by
  rcases eq_or_ne j i with rfl | hij
  · simp only [addContent, rowLen_addRow h, if_pos]
    omega
  · rw [addContent_addRow_of_ne h hij]
    exact fun e => hij (addContent_injective μ e)

/-- Different addable rows give different diagrams. -/
theorem addRow_injOn (μ : YoungDiagram) : Set.InjOn (addRow μ) (addRows μ) :=
  fun i hi j hj e => by
    have := congrArg (fun ν => ν.rowLen i) e
    simp only [rowLen_addRow (mem_coe.1 hi), rowLen_addRow (mem_coe.1 hj)] at this
    rw [if_pos trivial] at this
    split_ifs at this with h1
    · exact h1
    · omega

/-- Different removable rows give different diagrams. -/
theorem removeRow_injOn (μ : YoungDiagram) : Set.InjOn (removeRow μ) (remRows μ) :=
  fun i hi j hj e => by
    have := congrArg (fun ν => ν.rowLen i) e
    simp only [rowLen_removeRow (mem_coe.1 hi), rowLen_removeRow (mem_coe.1 hj)] at this
    have := mem_remRows.1 (mem_coe.1 hi)
    simp only [if_true] at *
    split_ifs at * with h1
    · exact h1
    · omega

/-- A diagram with one box more has it at the end of a row that takes a box. -/
theorem exists_eq_addRow (hle : μ ≤ ν) (hc : ν.card = μ.card + 1) :
    ∃ i ∈ addRows μ, ν = addRow μ i := by
  have hsub := YoungDiagram.cells_subset_iff.2 hle
  obtain ⟨⟨a, b⟩, hab⟩ : (ν.cells \ μ.cells).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub]
    simp only [YoungDiagram.card] at hc
    omega
  rw [mem_sdiff] at hab
  have heq : ν.cells = insert (a, b) μ.cells := by
    refine (eq_of_subset_of_card_le (insert_subset hab.1 hsub) ?_).symm
    rw [card_insert_of_notMem hab.2]
    simp only [YoungDiagram.card] at hc
    omega
  have hmem : ∀ x y, (x, y) ∈ ν ↔ (x = a ∧ y = b) ∨ y < μ.rowLen x := fun x y => by
    rw [← YoungDiagram.mem_cells, heq, mem_insert, Prod.mk.injEq, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen]
  have hb : b = μ.rowLen a := by
    have h1 : ¬b < μ.rowLen a := fun h =>
      hab.2 ((μ.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 h))
    have h2 := (hmem a (μ.rowLen a)).1
      (ν.up_left_mem le_rfl (not_lt.1 h1) ((hmem a b).2 (Or.inl ⟨rfl, rfl⟩)))
    omega
  have ha : a ∈ addRows μ := by
    rw [mem_addRows]
    have h2 := (hmem (a - 1) b).1
      (ν.up_left_mem (Nat.sub_le a 1) le_rfl ((hmem a b).2 (Or.inl ⟨rfl, rfl⟩)))
    omega
  exact ⟨a, ha, YoungDiagram.ext (by rw [cells_addRow ha, heq, hb])⟩

/-- Two successive boxes can be exchanged unless they are neighbours in a row or a column. -/
theorem mem_addRows_of_addRow (hi : i ∈ addRows μ) (hj : j ∈ addRows (addRow μ i))
    (hne : addContent (addRow μ i) j ≠ addContent μ i + 1)
    (hne' : addContent (addRow μ i) j ≠ addContent μ i - 1) :
    j ≠ i ∧ j ∈ addRows μ ∧ i ∈ addRows (addRow μ j) := by
  have hij : j ≠ i := by
    rintro rfl
    apply hne
    simp only [addContent, rowLen_addRow hi, if_pos]
    omega
  simp only [addContent, rowLen_addRow hi, if_neg hij] at hne'
  have hi' := mem_addRows.1 hi
  have hj' := mem_addRows.1 hj
  rw [rowLen_addRow hi, rowLen_addRow hi, if_neg hij] at hj'
  have hjμ : j ∈ addRows μ := by
    rw [mem_addRows]
    rcases hj' with hj' | hj'
    · exact Or.inl hj'
    · split_ifs at hj' with e
      · subst e
        have := μ.rowLen_anti (j - 1) j (Nat.sub_le j 1)
        omega
      · exact Or.inr hj'
  refine ⟨hij, hjμ, ?_⟩
  rw [mem_addRows, rowLen_addRow hjμ, rowLen_addRow hjμ, if_neg hij.symm]
  rcases hi' with hi' | hi'
  · exact Or.inl hi'
  · refine Or.inr ?_
    split_ifs with e
    · subst e; omega
    · exact hi'

/-- Two boxes added in different rows may be added in either order. -/
theorem addRow_comm (hi : i ∈ addRows μ) (hj : j ∈ addRows (addRow μ i)) (hjμ : j ∈ addRows μ)
    (hiμ : i ∈ addRows (addRow μ j)) (hij : j ≠ i) :
    addRow (addRow μ j) i = addRow (addRow μ i) j := by
  refine ext_rowLen fun x => ?_
  rw [rowLen_addRow hiμ, rowLen_addRow hj, rowLen_addRow hjμ, rowLen_addRow hjμ,
    rowLen_addRow hi, rowLen_addRow hi]
  split_ifs <;> omega

/-- Of two boxes that can be removed the second can still be removed after the first. -/
theorem mem_remRows_removeRow (hi : i ∈ remRows μ) (hj : j ∈ remRows μ) (hij : i ≠ j) :
    j ∈ remRows (removeRow μ i) := by
  have := mem_remRows.1 hj
  rw [mem_remRows, rowLen_removeRow hi, rowLen_removeRow hi, if_neg hij.symm]
  split_ifs with e
  · subst e; omega
  · exact this

/-- Two boxes removed from different rows may be removed in either order. -/
theorem removeRow_comm (hi : i ∈ remRows μ) (hj : j ∈ remRows μ) (hij : i ≠ j) :
    removeRow (removeRow μ i) j = removeRow (removeRow μ j) i := by
  refine ext_rowLen fun x => ?_
  rw [rowLen_removeRow (mem_remRows_removeRow hi hj hij),
    rowLen_removeRow (mem_remRows_removeRow hj hi hij.symm), rowLen_removeRow hi,
    rowLen_removeRow hi, rowLen_removeRow hj, rowLen_removeRow hj]
  split_ifs <;> omega

/-- The step rule for the sums over the corners. -/
theorem corner_sum_addRow {G : Type*} [AddCommGroup G] (e : ℤ → G) (hi : i ∈ addRows μ) :
    (∑ j ∈ addRows (addRow μ i), e (addContent (addRow μ i) j)) -
        ∑ j ∈ remRows (addRow μ i), e (remContent (addRow μ i) j) =
      ((∑ j ∈ addRows μ, e (addContent μ j)) - ∑ j ∈ remRows μ, e (remContent μ j)) +
        (e (addContent μ i + 1) + e (addContent μ i - 1) -
          (e (addContent μ i) + e (addContent μ i))) := by
  obtain ⟨n, h1, h2, h3⟩ :
      ∃ n, μ.colLen 0 ≤ n ∧ (addRow μ i).colLen 0 ≤ n ∧ i ∈ range n :=
    ⟨μ.colLen 0 + (addRow μ i).colLen 0 + i + 1, by omega, by omega, mem_range.2 (by omega)⟩
  rw [corner_sum e _ h2, corner_sum e _ h1, ← add_sum_erase _ _ h3, ← add_sum_erase _ _ h3]
  rw [sum_congr rfl fun j hj => by rw [rowLen_addRow hi, if_neg (ne_of_mem_erase hj)]]
  rw [rowLen_addRow hi, if_pos rfl, Nat.cast_succ, add_sub_right_comm (μ.rowLen i : ℤ),
    add_sub_cancel_right]
  simp only [addContent]
  abel

/-- The contents of the addable boxes, with multiplicities. -/
def addContents (μ : YoungDiagram) : Multiset ℤ := (addRows μ).val.map (addContent μ)

/-- The contents of the removable boxes, with multiplicities. -/
def remContents (μ : YoungDiagram) : Multiset ℤ := (remRows μ).val.map (remContent μ)

/-- The multiplicity of a value among the images of a finite set is a sum of indicators. -/
theorem count_map_val (s : Finset ℕ) (f : ℕ → ℤ) (a : ℤ) :
    ((s.val.map f).count a : ℤ) = ∑ x ∈ s, if a = f x then 1 else 0 := by
  rw [Multiset.count_map, sum_boole]
  rfl

/-- The step rule for the multisets of contents. -/
theorem addContents_addRow (hi : i ∈ addRows μ) :
    addContents (addRow μ i) + remContents μ + {addContent μ i, addContent μ i} =
      addContents μ + remContents (addRow μ i) +
        {addContent μ i + 1, addContent μ i - 1} := by
  ext a
  have h := corner_sum_addRow (fun z => if a = z then (1 : ℤ) else 0) hi
  simp only [← count_map_val] at h
  simp only [addContents, remContents, Multiset.count_add, Multiset.insert_eq_cons,
    Multiset.count_cons, Multiset.count_singleton]
  split_ifs at h ⊢ <;> omega

/-- The step rule for products over the contents of the corners. -/
theorem prod_addRow {M : Type*} [CommMonoid M] (f : ℤ → M) (hi : i ∈ addRows μ) :
    (∏ j ∈ addRows (addRow μ i), f (addContent (addRow μ i) j)) *
        (∏ j ∈ remRows μ, f (remContent μ j)) * (f (addContent μ i) * f (addContent μ i)) =
      (∏ j ∈ addRows μ, f (addContent μ j)) *
        (∏ j ∈ remRows (addRow μ i), f (remContent (addRow μ i) j)) *
        (f (addContent μ i + 1) * f (addContent μ i - 1)) := by
  have h := congrArg (fun s => (s.map f).prod) (addContents_addRow hi)
  simp only [addContents, remContents, Multiset.map_add, Multiset.prod_add, Multiset.map_map,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton] at h
  exact h

end TubaWenzl
