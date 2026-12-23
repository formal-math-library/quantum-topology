/-
The tableau of a path of alcove labels to a row.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# Paths of alcove labels to a row

A standard tableau all of whose cells lie in the first row has the entry `j + 1` in the column
of index `j`, so that its contents are `0, 1, 2, …`: consecutive cells are neighbours in a row.
This applies to the tableau of every path of alcove labels to a row, the labels of the
symmetric powers of the vector object.

* `YoungDiagram.fst_eq_zero_of_rowLen_one`: a Young diagram whose second row is empty lies in the
  first row.
* `YoungDiagram.Std.box_eq_of_forall_fst`: the cells of a standard tableau in the first row.
* `KazhdanWenzl.Alc.pathStd_box_of_forall_fst`:
  the cells and the contents of the tableau of a path to a row.
-/

namespace YoungDiagram

/-- The cells of a Young diagram whose second row is empty lie in the first row. -/
theorem fst_eq_zero_of_rowLen_one {μ : YoungDiagram} (h : μ.rowLen 1 = 0) {x : ℕ × ℕ}
    (hx : x ∈ μ) : x.1 = 0 := by
  by_contra h0
  have h1 : x.2 < μ.rowLen x.1 := mem_iff_lt_rowLen.1 hx
  have h2 := μ.rowLen_anti 1 x.1 (by omega)
  omega

namespace Std

/-- A standard tableau all of whose cells lie in the first row has the entry `j + 1` in the
column of index `j`. -/
theorem box_eq_of_forall_fst {m : ℕ} (T : Std m) (h : ∀ j, (T.box j).1 = 0) (j : Fin m) :
    T.box j = (0, j.val) := by
  have key : ∀ (k : ℕ) (j : Fin m), j.val = k → T.box j = (0, j.val) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hk
      have h1 := T.isStdSeq.snd_le j
      rcases h1.lt_or_eq with h2 | h2
      · have h3 := ih (T.box j).2 (by omega) ⟨(T.box j).2, by have := j.isLt; omega⟩ rfl
        have h4 : T.box ⟨(T.box j).2, by have := j.isLt; omega⟩ = T.box j :=
          h3.trans (Prod.ext (h j).symm rfl)
        have h5 := congrArg Fin.val (T.isStdSeq.1 h4)
        simp only at h5
        omega
      · exact Prod.ext (h j) h2
  exact key _ j rfl

end Std

end YoungDiagram

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable {n l : ℕ}

/-- The tableau of a path to a label whose cells lie in the first row has the entry `j + 1` in
the column of index `j`. -/
theorem pathStd_box_of_forall_fst {m : ℕ} {μ : Alc n l m} (hμ : ∀ x ∈ μ.1.1, x.1 = 0)
    (s : PieriPath (edge n l) m μ) (j : Fin m) : (pathStd n l s).box j = (0, j.val) :=
  (pathStd n l s).box_eq_of_forall_fst
    (fun i => hμ _ (shape_pathStd n l s ▸ Std.mem_shape.2 ⟨i, rfl⟩)) j

end Alc

end KazhdanWenzl
