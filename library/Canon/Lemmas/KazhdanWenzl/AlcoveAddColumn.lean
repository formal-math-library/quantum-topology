/-
Paths of alcove labels with a column of `n` cells added.
-/
import Canon.Lemmas.Hecke.Seminormal.SignIdem
import Canon.Lemmas.Hecke.Seminormal.TableauShift
import Canon.Lemmas.KazhdanWenzl.AlcoveColumn
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# Paths of alcove labels with a column added

A path of alcove labels to `μ` gives a path to the label `μ` with a column of `n` cells added
(`KazhdanWenzl.Alc.addCol`): first the path of the columns `(1^j)`, `j ≤ n`, then the steps of
the path, each label with a column added. Its tableau starts with the column tableau, and the
contents of its other cells, and of the cells that can be added along the way, are those for
the tableau of the path, plus one.

* `KazhdanWenzl.Alc.addedContent_addCol`: the content of the cell added along an edge of labels
  with a column added is the content of the cell added along the edge, plus one.
* `KazhdanWenzl.Alc.colPath`: the path of the columns.
* `KazhdanWenzl.Alc.addColPath`: the path with a column added;
  `KazhdanWenzl.Alc.pathStd_addColPath_zero`, `KazhdanWenzl.Alc.trunc_pathStd_addColPath`,
  `KazhdanWenzl.Alc.content_pathStd_addColPath_last`,
  `KazhdanWenzl.Alc.shape_pathStd_addColPath`: its tableau.
* `KazhdanWenzl.Alc.isColumnShift_pathStd`: the tableau of the path with a column added is the
  column tableau followed by the tableau of the path moved one column to the right, in the sense
  of `HeckeAlgebraB.ContentRep.IsColumnShift`.
-/

namespace KazhdanWenzl

open YoungDiagram HeckeAlgebraB.ContentRep

namespace Alc

variable {n l : ℕ}

/-- The content of the cell added along an edge of labels with a column added is the content
of the cell added along the edge, plus one. -/
theorem addedContent_addCol {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (h : edge n l m μ ν) :
    VerlindeSL.addedContent n (addCol μ) (addCol ν) = VerlindeSL.addedContent n μ ν + 1 := by
  rw [VerlindeSL.addedContent_eq h, VerlindeSL.addedContent_eq (addCol_edge h),
    content_newCell_addCol h]

/-- The column with `j` cells is contained in the column with `j + 1` cells. -/
theorem edge_colLabel (hnl : n < l) {j : ℕ} (hj : j + 1 ≤ n) :
    edge n l j (colLabel n l hnl (Nat.le_of_succ_le hj)) (colLabel n l hnl hj) :=
  colDiagram_le_succ j

/-- The path of the columns `(1^j)`, `j ≤ n`. -/
def colPath (hnl : n < l) :
    ∀ (j : ℕ) (hj : j ≤ n), PieriPath (edge n l) j (colLabel n l hnl hj)
  | 0, _ => ()
  | j + 1, hj =>
    ⟨⟨colLabel n l hnl (Nat.le_of_succ_le hj), edge_colLabel hnl hj⟩,
      colPath hnl j (Nat.le_of_succ_le hj)⟩

/-- The label of level `0` with a column added is the column `(1^n)`. -/
theorem colLabel_eq_addCol (hnl : n < l) (μ : Alc n l 0) :
    colLabel n l hnl le_rfl = addCol μ := by
  refine ext (YoungDiagram.ext (Finset.ext fun x => ?_))
  rw [mem_cells, mem_cells, mem_addCol_of_level_zero, colLabel_cells, and_comm]

/-- The path with a column added: the path of the columns `(1^j)`, `j ≤ n`, followed by the
steps of the path, each label with a column added. -/
def addColPath (hnl : n < l) : ∀ {m : ℕ} {μ : Alc n l m},
    PieriPath (edge n l) m μ → PieriPath (edge n l) (n + m) (addCol μ)
  | 0, μ, _ => (colLabel_eq_addCol hnl μ ▸ colPath hnl n le_rfl :)
  | _ + 1, _, ⟨⟨_, h⟩, s⟩ => ⟨⟨addCol _, addCol_edge h⟩, addColPath hnl s⟩

/-- The tableau of a path of level `0` with a column added is the column tableau. -/
theorem pathStd_addColPath_zero (hnl : n < l) {μ : Alc n l 0} (s : PieriPath (edge n l) 0 μ) :
    pathStd n l (addColPath hnl s) = Std.column n :=
  Std.ext fun j =>
    pathStd_box_of_forall_snd (fun _ hx => ((mem_addCol_of_level_zero μ).1 hx).2) _ j

/-- The tableau of a path with a column added without its last cell is the tableau of the path
without its last step, with a column added. -/
theorem trunc_pathStd_addColPath (hnl : n < l) {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)}
    (h : edge n l m μ ν) (s : PieriPath (edge n l) m μ) :
    (pathStd n l (addColPath hnl (μ := ν) ⟨⟨μ, h⟩, s⟩)).trunc = pathStd n l (addColPath hnl s) :=
  trunc_pathStd n l (addCol_edge h) _

/-- The content of the last cell of the tableau of a path with a column added is the content
of the last cell of the tableau of the path, plus one. -/
theorem content_pathStd_addColPath_last (hnl : n < l) {m : ℕ} {μ : Alc n l m}
    {ν : Alc n l (m + 1)} (h : edge n l m μ ν) (s : PieriPath (edge n l) m μ) :
    (pathStd n l (addColPath hnl (μ := ν) ⟨⟨μ, h⟩, s⟩)).content (Fin.last (n + m)) =
      (pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩).content (Fin.last m) + 1 := by
  rw [VerlindeSL.content_pathStd_last h s, ← addedContent_addCol h]
  exact VerlindeSL.content_pathStd_last (addCol_edge h) (addColPath hnl s)

/-- The shape of the tableau of a path with a column added is the shape of the tableau of the
path with a cell added to each of the first `n` rows. -/
theorem shape_pathStd_addColPath (hnl : n < l) {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (edge n l) m μ) :
    (pathStd n l (addColPath hnl s)).shape = addColumn n (pathStd n l s).shape := by
  rw [shape_pathStd, shape_pathStd, addCol_val]

/-- The tableau of a path with a column added is the column tableau followed by the tableau of
the path moved one column to the right. -/
theorem isColumnShift_pathStd (hnl : n < l) : ∀ {m : ℕ} {μ : Alc n l m}
    (s : PieriPath (edge n l) m μ),
    IsColumnShift n (Std.column n) m (pathStd n l s) (pathStd n l (addColPath hnl s))
  | 0, _, s => by
    rw [pathStd_addColPath_zero hnl s]
    exact .zero _
  | m + 1, ν, ⟨⟨μ, h⟩, s⟩ => by
    refine .succ _ _ ?_ ?_ ?_
    · rw [trunc_pathStd, trunc_pathStd_addColPath]
      exact isColumnShift_pathStd hnl s
    · exact content_pathStd_addColPath_last hnl h s
    · rw [trunc_pathStd, trunc_pathStd_addColPath, shape_pathStd_addColPath,
        addContents_addColumn]

end Alc

end KazhdanWenzl
