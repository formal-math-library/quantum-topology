/-
The column tableau.
-/
import Canon.Lemmas.Hecke.Seminormal.ColumnShape

/-!
# The column tableau

The column tableau is the only standard tableau of its shape.
-/

namespace YoungDiagram

namespace Std

variable {n : ℕ}

/-- A standard tableau with all cells in the first column is the column tableau. -/
theorem eq_column_of_forall_snd_eq_zero (U : Std n) (h : ∀ j, (U.box j).2 = 0) :
    U = column n := by
  have key : ∀ (N : ℕ) (j : Fin n), j.val = N → (U.box j).1 = N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro j hj
      have hle : (U.box j).1 ≤ N := hj ▸ U.isStdSeq.fst_le j
      by_contra hne
      have hlt : (U.box j).1 < N := lt_of_le_of_ne hle hne
      have hjn : (U.box j).1 < n := by
        have := j.isLt
        omega
      have hi := ih (U.box j).1 hlt ⟨(U.box j).1, hjn⟩ rfl
      have hbox : U.box ⟨(U.box j).1, hjn⟩ = U.box j := Prod.ext hi ((h _).trans (h j).symm)
      have hval := congrArg Fin.val (U.isStdSeq.1 hbox)
      simp only at hval
      omega
  exact Std.ext fun j => Prod.ext (key _ j rfl) (h j)

/-- The column tableau is the only standard tableau of its shape. -/
theorem eq_column_of_shape_eq {U : Std n} (h : U.shape = (column n).shape) : U = column n :=
  U.eq_column_of_forall_snd_eq_zero fun j =>
    (mem_shape_column.1 (h ▸ mem_shape.2 ⟨j, rfl⟩)).1

end Std

end YoungDiagram
