/-
The designed grid of a braid word with a rectangle for the axis of its first positions.
-/
import Canon.Lemmas.Dowlin.DesignedGrid
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Bool

/-!
# The designed grid with an axis

Add two columns and two rows to the designed grid of a braid word: a column before all others and
one just right of the left end of position `n - 1`, a row just below the closing arc of position
`n - 1` and one above all others.  Their four crossings carry the marks of a rectangle whose
inside holds exactly the corners at the left ends of the closing arcs of the positions below `n`.
The diagram (`Grid.BraidGrid.axisDiagram`) is that of the closed word with an unknot round these
arcs; the flag `e` is the direction of the unknot.

## Main declarations

* `Grid.BraidGrid.axisColEquiv`, `Grid.BraidGrid.axisRowEquiv`: the new columns and rows.
* `Grid.BraidGrid.axisDiagram`.
* `Grid.BraidGrid.colIdx_left_val`, `Grid.BraidGrid.rowIdx_top_val`: the left ends are the first
  columns and the closing arcs the last rows.
-/

open Function

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The positions are not more than the columns. -/
theorem le_size : m ≤ size w := by unfold size; omega

/-- The left ends of the closing arcs are the first columns, in their order. -/
theorem colIdx_left_val (k : Fin m) : (colIdx w (.left k) : ℕ) = k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    by_contra h0
    have hpos : 0 < size w := lt_of_lt_of_le hk (le_size w)
    have hlt : colIdx w ((colIdx w).symm ⟨0, hpos⟩) < colIdx w (.left ⟨0, hk⟩) := by
      rw [OrderIso.apply_symm_apply, Fin.lt_def]
      exact Nat.pos_of_ne_zero h0
    rw [(colIdx w).lt_iff_lt, col_lt_iff] at hlt
    generalize (colIdx w).symm ⟨0, hpos⟩ = c at hlt
    rcases c with k' | ⟨t, k'⟩ | ⟨t, e⟩ | k' <;>
      simp [colKey, Prod.Lex.toLex_lt_toLex] at hlt
  | succ k ih =>
    rw [val_succ_of_no_between (colIdx w) (x := .left ⟨k, by omega⟩) ?_ fun z => ?_, ih (by omega)]
    · rw [col_lt_iff, colKey, colKey, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, by simp⟩
    · rcases z with k' | ⟨t, k'⟩ | ⟨t, e⟩ | k' <;>
        simp only [col_lt_iff, colKey, Prod.Lex.toLex_lt_toLex] <;>
        omega

/-- The closing arcs are the last rows, position `0` on top. -/
theorem rowIdx_top_val (k : Fin m) : (rowIdx w (.top k) : ℕ) = size w - 1 - k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    by_contra h0
    have hpos : size w - 1 < size w := by have := le_size w; omega
    have hlt : rowIdx w (.top ⟨0, hk⟩) < rowIdx w ((rowIdx w).symm ⟨size w - 1, hpos⟩) := by
      rw [OrderIso.apply_symm_apply, Fin.lt_def]
      have := (rowIdx w (.top ⟨0, hk⟩)).isLt
      simp only [Nat.sub_zero] at h0 ⊢
      omega
    rw [(rowIdx w).lt_iff_lt, row_lt_iff] at hlt
    generalize (rowIdx w).symm ⟨size w - 1, hpos⟩ = x at hlt
    rcases x with k' | ⟨k', t⟩ | ⟨t, u⟩ <;>
      simp only [rowKey, Prod.Lex.toLex_lt_toLex] at hlt
    · omega
    · have := k'.isLt; omega
    · have := (hi w t).isLt; simp only [hi] at this; omega
  | succ k ih =>
    have h := val_succ_of_no_between (rowIdx w) (x := .top ⟨k + 1, hk⟩)
      (y := .top ⟨k, by omega⟩) ?_ fun z => ?_
    · rw [ih (by omega)] at h
      have := le_size w
      simp only at h ⊢
      omega
    · rw [row_lt_iff, rowKey, rowKey, Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, by simp only; omega⟩
    · rcases z with k' | ⟨k', t⟩ | ⟨t, u⟩ <;>
        simp only [row_lt_iff, rowKey, Prod.Lex.toLex_lt_toLex] <;>
        omega

variable {n : ℕ} (hnm : n ≤ m)

include hnm in
/-- The cut positions are not more than the columns. -/
theorem cut_le_size : n ≤ size w := hnm.trans (le_size w)

/-- The place of an old column, after the two new ones are put in at `0` and `n + 1`. -/
def axisCol (j : Fin (size w)) : Fin (size w + 2) :=
  ⟨if (j : ℕ) < n then j + 1 else j + 2, by split_ifs <;> omega⟩

/-- The place of an old row, after the two new ones are put in at `size w - n` and on top. -/
def axisRow (i : Fin (size w)) : Fin (size w + 2) :=
  ⟨if (i : ℕ) < size w - n then i else i + 1, by split_ifs <;> omega⟩

/-- The new column on the left (`false`) or on the right (`true`). -/
def axisSideCol (b : Bool) : Fin (size w + 2) :=
  ⟨if b then n + 1 else 0, by have := cut_le_size w hnm; split_ifs <;> omega⟩

/-- The new row below (`false`) or above (`true`). -/
def axisSideRow (b : Bool) : Fin (size w + 2) :=
  ⟨if b then size w + 1 else size w - n, by split_ifs <;> omega⟩

/-- The old columns and the two new ones are all columns. -/
theorem bijective_axisCol :
    Bijective (Sum.elim (axisCol w (n := n)) (axisSideCol w hnm)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  have := cut_le_size w hnm
  rintro (i | b) (j | b') h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, axisCol, axisSideCol, Fin.ext_iff] at h
  · exact congrArg _ (Fin.ext (by split_ifs at h <;> omega))
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · cases b <;> cases b' <;> simp at h ⊢

/-- The old rows and the two new ones are all rows. -/
theorem bijective_axisRow :
    Bijective (Sum.elim (axisRow w (n := n)) (axisSideRow w (n := n))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
  rintro (i | b) (j | b') h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, axisRow, axisSideRow, Fin.ext_iff] at h
  · exact congrArg _ (Fin.ext (by split_ifs at h <;> omega))
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · have : size w - n ≠ size w + 1 := by omega
    cases b <;> cases b' <;> simp [this, this.symm] at h ⊢

/-- The columns of the grid with the axis. -/
noncomputable def axisColEquiv : Fin (size w) ⊕ Bool ≃ Fin (size w + 2) :=
  Equiv.ofBijective _ (bijective_axisCol w hnm)

/-- The rows of the grid with the axis. -/
noncomputable def axisRowEquiv : Fin (size w) ⊕ Bool ≃ Fin (size w + 2) :=
  Equiv.ofBijective _ (bijective_axisRow w (n := n))

/-- A permutation of the old columns to the old rows with the marks of the rectangle, on the
rising diagonal for `false` and on the falling one for `true`. -/
noncomputable def axisPerm (σ : Equiv.Perm (Fin (size w))) (b : Bool) :
    Equiv.Perm (Fin (size w + 2)) :=
  (axisColEquiv w hnm).symm.trans
    ((σ.sumCongr (if b then Equiv.boolNot else Equiv.refl Bool)).trans (axisRowEquiv w (n := n)))

/-- The value at an old column. -/
theorem axisPerm_axisCol (σ : Equiv.Perm (Fin (size w))) (b : Bool) (j : Fin (size w)) :
    axisPerm w hnm σ b (axisCol w (n := n) j) = axisRow w (n := n) (σ j) := by
  rw [axisPerm, Equiv.trans_apply, Equiv.trans_apply,
    show (axisColEquiv w hnm).symm (axisCol w (n := n) j) = Sum.inl j from
      (Equiv.symm_apply_eq _).2 rfl]
  rfl

/-- The value at a new column. -/
theorem axisPerm_axisSideCol (σ : Equiv.Perm (Fin (size w))) (b u : Bool) :
    axisPerm w hnm σ b (axisSideCol w hnm u) = axisSideRow w (n := n) (b ^^ u) := by
  rw [axisPerm, Equiv.trans_apply, Equiv.trans_apply,
    show (axisColEquiv w hnm).symm (axisSideCol w hnm u) = Sum.inr u from
      (Equiv.symm_apply_eq _).2 rfl]
  cases b <;> cases u <;> rfl

/-- **The designed grid with the axis**: the rectangle has its `X`s on the rising diagonal for
`e = false` and on the falling one for `e = true`. -/
noncomputable def axisDiagram (r : Fin w.length → Bool) (e : Bool) : Diagram (size w + 2) where
  O := axisPerm w hnm (diagram w r).O (!e)
  X := axisPerm w hnm (diagram w r).X e
  O_ne_X i := by
    obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective i
    · show axisPerm w hnm _ _ (axisCol w j) ≠ axisPerm w hnm _ _ (axisCol w j)
      rw [axisPerm_axisCol, axisPerm_axisCol]
      exact fun h => (diagram w r).O_ne_X j
        (Sum.inl.inj ((bijective_axisRow w (n := n)).1
          (a₁ := Sum.inl _) (a₂ := Sum.inl _) h))
    · show axisPerm w hnm _ _ (axisSideCol w hnm u) ≠ axisPerm w hnm _ _ (axisSideCol w hnm u)
      rw [axisPerm_axisSideCol, axisPerm_axisSideCol]
      intro h
      have := Sum.inr.inj ((bijective_axisRow w (n := n)).1
        (a₁ := Sum.inr _) (a₂ := Sum.inr _) h)
      cases e <;> cases u <;> simp at this

variable (r : Fin w.length → Bool) (e : Bool)

/-- The row of the `O` of an old column. -/
theorem axisDiagram_O (j : Fin (size w)) :
    (axisDiagram w hnm r e).O (axisCol w (n := n) j) = axisRow w (n := n) ((diagram w r).O j) :=
  axisPerm_axisCol w hnm _ _ j

/-- The row of the `X` of an old column. -/
theorem axisDiagram_X (j : Fin (size w)) :
    (axisDiagram w hnm r e).X (axisCol w (n := n) j) = axisRow w (n := n) ((diagram w r).X j) :=
  axisPerm_axisCol w hnm _ _ j

/-- The row of the `O` of a column of the axis. -/
theorem axisDiagram_O_side (u : Bool) :
    (axisDiagram w hnm r e).O (axisSideCol w hnm u) = axisSideRow w (n := n) (!e ^^ u) :=
  axisPerm_axisSideCol w hnm _ _ u

/-- The row of the `X` of a column of the axis. -/
theorem axisDiagram_X_side (u : Bool) :
    (axisDiagram w hnm r e).X (axisSideCol w hnm u) = axisSideRow w (n := n) (e ^^ u) :=
  axisPerm_axisSideCol w hnm _ _ u

/-- The link runs through the two columns of the axis by turns. -/
theorem axisDiagram_next_side (u : Bool) :
    (axisDiagram w hnm r e).next (axisSideCol w hnm u) = axisSideCol w hnm (!u) := by
  rw [Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
    axisDiagram_O_side, axisDiagram_X_side]
  cases e <;> cases u <;> rfl

/-- On the old columns the link runs as in the designed grid. -/
theorem axisDiagram_next (j : Fin (size w)) :
    (axisDiagram w hnm r e).next (axisCol w (n := n) j) =
      axisCol w (n := n) ((diagram w r).next j) := by
  rw [Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
    axisDiagram_O, axisDiagram_X, Diagram.next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]

end Grid.BraidGrid
