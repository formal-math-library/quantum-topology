/-
The strands of the braid of a grid diagram and the matrix of their jumps.
-/
import Canon.Lemmas.Grid.BraidWord
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The jump matrix of a grid diagram

The braid of a grid diagram (`Canon.Lemmas.Grid.BraidWord`) has one strand in every row met by a
vertical line between two columns.  Across the column `i` the strand in the row of the `X` of
the column jumps to the row of its `O`.

## Main definitions

* `Grid.Diagram.rankBefore G c j`: the number of rows below the row `j` met before the
  column `c`.
* `Grid.Diagram.strandVec G u c`: the vector with the entry `u ^ rankBefore G c j` in the rows
  `j` met before the column `c`, and `0` in the other rows.
* `Grid.Diagram.jumpMatrix G u`: the matrix whose row `i` is the change of `strandVec` across
  the column `i`.

## Main statements

* `Grid.Diagram.rowsBefore_succ`: across the column `i` the row of the `X` is replaced by the
  row of the `O`.
* `Grid.Diagram.card_rowsBefore`: the number of rows met does not depend on the column.
* `Grid.Diagram.braidStrands_pos`: the braid has at least one strand.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The rows met before the column `c`, spelled out. -/
theorem mem_rowsBefore (G : Diagram n) (c : ℕ) (j : Fin n) :
    j ∈ G.rowsBefore c ↔ ((G.O.symm j : ℕ) < c ∧ c ≤ (G.X.symm j : ℕ)) ∨
      ((G.X.symm j : ℕ) < (G.O.symm j : ℕ) ∧
        ((G.O.symm j : ℕ) < c ∨ c ≤ (G.X.symm j : ℕ))) := by
  simp [rowsBefore]

/-- The row of the `X` of a column is met before the column. -/
theorem X_mem_rowsBefore (G : Diagram n) (i : Fin n) : G.X i ∈ G.rowsBefore i := by
  rw [mem_rowsBefore, Equiv.symm_apply_apply]
  have h : G.O.symm (G.X i) ≠ i := fun h => G.O_ne_X i (by
    have := congrArg G.O h
    rwa [Equiv.apply_symm_apply, eq_comm] at this)
  have h' : (G.O.symm (G.X i) : ℕ) ≠ i := fun e => h (Fin.ext e)
  omega

/-- The row of the `O` of a column is not met before the column. -/
theorem O_notMem_rowsBefore (G : Diagram n) (i : Fin n) : G.O i ∉ G.rowsBefore i := by
  rw [mem_rowsBefore, Equiv.symm_apply_apply]
  omega

/-- Across the column `i` the strand in the row of the `X` of the column jumps to the row of
its `O`: the rows met after the column are the rows met before it, without the row of the `X`
and with the row of the `O`. -/
theorem rowsBefore_succ (G : Diagram n) (i : Fin n) :
    G.rowsBefore (i + 1) = insert (G.O i) ((G.rowsBefore i).erase (G.X i)) := by
  ext j
  rw [Finset.mem_insert, Finset.mem_erase, mem_rowsBefore, mem_rowsBefore]
  by_cases hO : j = G.O i
  · subst hO
    rw [Equiv.symm_apply_apply]
    have h : G.X.symm (G.O i) ≠ i := fun h => G.O_ne_X i (by
      have := congrArg G.X h
      rwa [Equiv.apply_symm_apply] at this)
    have h' : (G.X.symm (G.O i) : ℕ) ≠ i := fun e => h (Fin.ext e)
    simp only [true_or, iff_true]
    omega
  · by_cases hX : j = G.X i
    · subst hX
      rw [Equiv.symm_apply_apply]
      simp only [hO, ne_eq, not_true_eq_false, false_and, or_false, iff_false]
      omega
    · have h1 : (G.O.symm j : ℕ) ≠ i := fun e => hO (by
        rw [← Fin.ext e, Equiv.apply_symm_apply])
      have h2 : (G.X.symm j : ℕ) ≠ i := fun e => hX (by
        rw [← Fin.ext e, Equiv.apply_symm_apply])
      simp only [hO, hX, false_or, ne_eq, not_false_eq_true, true_and]
      omega

/-- The row of the `O` of a column is met after the column. -/
theorem O_mem_rowsBefore_succ (G : Diagram n) (i : Fin n) : G.O i ∈ G.rowsBefore (i + 1) := by
  rw [rowsBefore_succ]
  exact Finset.mem_insert_self _ _

/-- The row of the `X` of a column is not met after the column. -/
theorem X_notMem_rowsBefore_succ (G : Diagram n) (i : Fin n) :
    G.X i ∉ G.rowsBefore (i + 1) := by
  rw [rowsBefore_succ, Finset.mem_insert, Finset.mem_erase]
  rintro (h | h)
  · exact G.O_ne_X i h.symm
  · exact h.1 rfl

/-- The rows met after the last column are the rows met before the first column. -/
theorem rowsBefore_grid (G : Diagram n) : G.rowsBefore n = G.rowsBefore 0 := by
  ext j
  rw [mem_rowsBefore, mem_rowsBefore]
  have h1 := (G.O.symm j).isLt
  have h2 := (G.X.symm j).isLt
  omega

/-- The number of rows met before a column is the number of strands. -/
theorem card_rowsBefore (G : Diagram n) {c : ℕ} (hc : c ≤ n) :
    (G.rowsBefore c).card = G.braidStrands := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have h := G.rowsBefore_succ ⟨c, hc⟩
    simp only at h
    rw [h, Finset.card_insert_of_notMem, Finset.card_erase_of_mem (G.X_mem_rowsBefore ⟨c, hc⟩),
      ih (by omega)]
    · have := Finset.card_pos.mpr ⟨_, G.X_mem_rowsBefore ⟨c, hc⟩⟩
      simp only at this
      rw [ih (by omega)] at this
      omega
    · exact fun hm => G.O_notMem_rowsBefore ⟨c, hc⟩ (Finset.mem_of_mem_erase hm)

/-- The braid of a grid diagram of positive grid number has at least one strand. -/
theorem braidStrands_pos (G : Diagram n) (hn : 0 < n) : 0 < G.braidStrands :=
  Finset.card_pos.mpr ⟨_, G.X_mem_rowsBefore ⟨0, hn⟩⟩

/-- The number of rows below the row `j` that are met before the column `c`: the position,
counted from the bottom, of a strand in the row `j` before the column `c`. -/
def rankBefore (G : Diagram n) (c : ℕ) (j : Fin n) : ℕ :=
  ((G.rowsBefore c).filter fun j' => j' < j).card

/-- The vector of the strands met before the column `c`: its entry in a row that is met is the
power of `u` with exponent the position of the strand in that row, and its entry in a row that
is not met is `0`. -/
def strandVec (G : Diagram n) (u : R) (c : ℕ) (j : Fin n) : R :=
  if j ∈ G.rowsBefore c then u ^ G.rankBefore c j else 0

/-- The jump matrix of a grid diagram: its row `i` is the change of the vector of the strands
across the column `i`. -/
def jumpMatrix (G : Diagram n) (u : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => G.strandVec u (i + 1) j - G.strandVec u i j

/-- The position of a strand is smaller than the number of strands. -/
theorem rankBefore_lt (G : Diagram n) {c : ℕ} (hc : c ≤ n) {j : Fin n}
    (hj : j ∈ G.rowsBefore c) : G.rankBefore c j < G.braidStrands := by
  rw [← G.card_rowsBefore hc]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
  exact lt_irrefl j (Finset.mem_filter.mp (h hj)).2

/-- The position of a row in the next line is its position among the rows met plus one if the
row is met. -/
theorem rankBefore_succ_row (G : Diagram n) (c : ℕ) (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    G.rankBefore c ⟨j + 1, hj⟩ = G.rankBefore c j + if j ∈ G.rowsBefore c then 1 else 0 := by
  unfold rankBefore
  have h : (G.rowsBefore c).filter (fun j' => j' < (⟨j + 1, hj⟩ : Fin n)) =
      (G.rowsBefore c).filter (fun j' => j' < j) ∪ (G.rowsBefore c).filter (fun j' => j' = j) := by
    ext j'
    simp only [Finset.mem_union, Finset.mem_filter, Fin.lt_def, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  rw [h, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hm
    · rw [Finset.card_eq_one]
      refine ⟨j, ?_⟩
      ext j'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j' h1 h2
      exact hm (h2 ▸ h1)
  · rw [Finset.disjoint_left]
    intro j' h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact absurd h2.2 (ne_of_lt h1.2)

end Diagram

end Grid
