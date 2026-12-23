/-
The positions of the strands of the braid of a grid diagram.
-/
import Canon.Lemmas.Grid.JumpMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# The positions of the strands of the braid of a grid diagram

The strand of the braid of a grid diagram `G` in the row `j`, on a vertical line between two
columns, has the position `Grid.Diagram.rankBefore`: the number of the rows below `j` met by
the line.  This file shows that the position is a bijection from the rows met by a line to the
positions `0, …, G.braidStrands - 1`, and describes how the positions change across a column.

## Main statements

* `Grid.Diagram.rankBefore_succ_add`: the positions before and after a column.
* `Grid.Diagram.rankBefore_lt_rankBefore`, `Grid.Diagram.eq_of_rankBefore_eq`: the position is
  strictly monotone on the rows met by a line.
* `Grid.Diagram.existsUnique_rankBefore_eq`: every position is taken by exactly one row.
-/

namespace Grid

namespace Diagram

open Finset

variable {n : ℕ} (G : Diagram n)

/-- A row that carries neither the `X` nor the `O` of a column is met after the column if and
only if it is met before it. -/
theorem mem_rowsBefore_succ_iff (i : Fin n) {j : Fin n} (hX : j ≠ G.X i) (hO : j ≠ G.O i) :
    j ∈ G.rowsBefore (i + 1) ↔ j ∈ G.rowsBefore i := by
  rw [rowsBefore_succ, Finset.mem_insert, Finset.mem_erase]
  simp [hO, hX]

/-- A row met before a column at or before the column of its `O` is met before the first
column. -/
theorem mem_rowsBefore_zero_of_le {c : ℕ} {j : Fin n} (hj : j ∈ G.rowsBefore c)
    (hc : c ≤ (G.O.symm j : ℕ)) : j ∈ G.rowsBefore 0 := by
  rw [mem_rowsBefore] at hj ⊢
  omega

/-- The position as a sum of indicators. -/
theorem rankBefore_eq_sum (c : ℕ) (j : Fin n) :
    G.rankBefore c j = ∑ j' ∈ G.rowsBefore c, if j' < j then 1 else 0 := by
  rw [rankBefore, Finset.card_filter]

/-- The position is monotone in the row. -/
theorem rankBefore_mono (c : ℕ) {j j' : Fin n} (h : j ≤ j') :
    G.rankBefore c j ≤ G.rankBefore c j' := by
  refine Finset.card_le_card fun s hs => ?_
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

/-- The position is strictly monotone from a row met by the line. -/
theorem rankBefore_lt_rankBefore {c : ℕ} {j j' : Fin n} (hj : j ∈ G.rowsBefore c)
    (h : j < j') : G.rankBefore c j < G.rankBefore c j' := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩, fun h' => lt_irrefl j (Finset.mem_filter.1 h').2⟩
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans h⟩

/-- The position of any row is at most the number of strands. -/
theorem rankBefore_le {c : ℕ} (hc : c ≤ n) (j : Fin n) : G.rankBefore c j ≤ G.braidStrands := by
  rw [← G.card_rowsBefore hc]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Two rows met by the line with the same position are equal. -/
theorem eq_of_rankBefore_eq {c : ℕ} {j j' : Fin n} (hj : j ∈ G.rowsBefore c)
    (hj' : j' ∈ G.rowsBefore c) (h : G.rankBefore c j = G.rankBefore c j') : j = j' := by
  rcases lt_trichotomy j j' with h1 | h1 | h1
  · exact absurd h (G.rankBefore_lt_rankBefore hj h1).ne
  · exact h1
  · exact absurd h (G.rankBefore_lt_rankBefore hj' h1).ne'

/-- Every position is the position of exactly one of the rows met by the line. -/
theorem existsUnique_rankBefore_eq {c : ℕ} (hc : c ≤ n) {a : ℕ} (ha : a < G.braidStrands) :
    ∃! j, j ∈ G.rowsBefore c ∧ G.rankBefore c j = a := by
  have himg : (G.rowsBefore c).image (G.rankBefore c) = Finset.range G.braidStrands := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_range.2 (G.rankBefore_lt hc hj)
    · rw [Finset.card_range, Finset.card_image_of_injOn, G.card_rowsBefore hc]
      intro j hj j' hj' h
      exact G.eq_of_rankBefore_eq hj hj' h
  have ha' : a ∈ (G.rowsBefore c).image (G.rankBefore c) := by
    rw [himg]
    exact Finset.mem_range.2 ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha'
  exact ⟨j, ⟨hj, rfl⟩, fun j' hj' => G.eq_of_rankBefore_eq hj'.1 hj hj'.2⟩

/-- The positions of a row before and after the column `i`: the position drops by one if the
`X` of the column lies below the row and grows by one if its `O` lies below the row. -/
theorem rankBefore_succ_add (i : Fin n) (j : Fin n) :
    G.rankBefore (i + 1) j + (if G.X i < j then 1 else 0) =
      G.rankBefore i j + (if G.O i < j then 1 else 0) := by
  rw [rankBefore_eq_sum, rankBefore_eq_sum, G.rowsBefore_succ i, Finset.sum_insert]
  · have h := Finset.add_sum_erase (G.rowsBefore i) (fun j' => if j' < j then 1 else 0)
      (G.X_mem_rowsBefore i)
    omega
  · intro h
    exact G.O_notMem_rowsBefore i (Finset.mem_of_mem_erase h)

end Diagram

end Grid
