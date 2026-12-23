/-
The object of the full column in the Pieri system of the comodules of the quantum group of
`SL_n` is the unit comodule.
-/
import Canon.Lemmas.KazhdanWenzl.ColumnShape
import Canon.Lemmas.KazhdanWenzl.DetLine
import Canon.Lemmas.KazhdanWenzl.WordPieri
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# The determinant object of the Pieri system of `O_q(SL_n)`

In the Pieri system of the vector comodule of `O_q(SL_n)` (`QuantumGroup.OqSL.wordPieri`), the
object of the column with `n` cells is isomorphic to the unit comodule: its idempotent on the
comodule of words of length `n` is the action of the sign idempotent of the Hecke algebra, whose
image is the line of the quantum determinant (`QuantumGroup.OqSL.detIn`,
`QuantumGroup.OqSL.detOut`).

* `QuantumGroup.OqSL.wordPieriDetIso`: the isomorphism of the object of the full column with the
  unit comodule.
-/

universe u

namespace KazhdanWenzl

namespace YDn

open YoungDiagram

/-- The shape of the column tableau with `j ≤ n` cells is the label of the level `j` of the
column chain. -/
theorem shape_column_eq_colChain {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    (Std.column j).shape = ((colChain n hn).c j).1 := by
  ext x
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, colChain_c_cells hn hj, shape_column,
    mem_colDiagram]

end YDn

end KazhdanWenzl

namespace QuantumGroup

namespace OqSL

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
  KazhdanWenzl

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ) (hn : 2 ≤ n) (ht : Admissible (q ^ 2))

section Tableau

variable {n} {m : ℕ}

/-- The inclusion into the comodule of words of the summand of a standard tableau `U` with at
most `n` rows, a copy of the object of the shape of `U`. -/
noncomputable def wordTabIncl (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    (wordPieri q n ht).T m (YDn.ofStd U hU) ⟶ wordComodule q n m :=
  (wordTower q n ht).tabIncl U hU

/-- The projection of the comodule of words onto the summand of a standard tableau `U` with at
most `n` rows. -/
noncomputable def wordTabProj (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    wordComodule q n m ⟶ (wordPieri q n ht).T m (YDn.ofStd U hU) :=
  (wordTower q n ht).tabProj U hU

@[reassoc (attr := simp)]
theorem wordTabIncl_comp_wordTabProj (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    wordTabIncl q ht U hU ≫ wordTabProj q ht U hU = 𝟙 _ :=
  (wordTower q n ht).tabIncl_comp_tabProj U hU

/-- The summand of a standard tableau `U` with at most `n` rows is the image of the action of
the diagonal matrix unit of `U`. -/
@[reassoc]
theorem wordTabProj_comp_wordTabIncl (U : Std m) (hU : U.shape.colLen 0 ≤ n) :
    wordTabProj q ht U hU ≫ wordTabIncl q ht U hU = heckeEnd q n m (matUnit ht U U) :=
  (wordTower q n ht).tabProj_comp_tabIncl U hU

end Tableau

/-- The label of the column tableau with `n` cells is the label of the level `n` of the column
chain. -/
theorem ofStd_column :
    YDn.ofStd (Std.column n) (colLen_shape_column_le n) = (YDn.colChain n hn).c n :=
  Subtype.ext (YDn.shape_column_eq_colChain hn le_rfl)

/-- **The determinant object.** In the Pieri system of the vector comodule of `O_q(SL_n)`, the
object of the column with `n` cells is isomorphic to the unit comodule: the inclusion of the
summand of the column tableau followed by the pairing with the quantum determinant, with inverse
the determinant vector followed by the projection. -/
noncomputable def wordPieriDetIso :
    (wordPieri q n ht).T n ((YDn.colChain n hn).c n) ≅ 𝟙_ (FDComod k (OqSL k q n).1) :=
  eqToIso (congrArg ((wordPieri q n ht).T n) (ofStd_column n hn).symm) ≪≫
    { hom := wordTabIncl q ht (Std.column n) (colLen_shape_column_le n) ≫ detOut q n
      inv := detIn q n ≫ wordTabProj q ht (Std.column n) (colLen_shape_column_le n)
      hom_inv_id := by
        have h : detOut q n ≫ detIn q n = heckeEnd q n n (matUnit ht (Std.column n)
            (Std.column n)) := detOut_detIn ht
        rw [Category.assoc, reassoc_of% h, ← wordTabProj_comp_wordTabIncl q ht (Std.column n)
          (colLen_shape_column_le n), Category.assoc, wordTabIncl_comp_wordTabProj,
          Category.comp_id, wordTabIncl_comp_wordTabProj]
      inv_hom_id := by
        have h : detOut q n ≫ detIn q n = heckeEnd q n n (matUnit ht (Std.column n)
            (Std.column n)) := detOut_detIn ht
        have h1 : detIn q n ≫ heckeEnd q n n (matUnit ht (Std.column n) (Std.column n)) =
            detIn q n := by
          rw [← h, ← Category.assoc, detIn_detOut ht, Category.id_comp]
        rw [Category.assoc, ← Category.assoc _ _ (detOut q n),
          wordTabProj_comp_wordTabIncl, ← Category.assoc, h1, detIn_detOut ht] }

end OqSL

end QuantumGroup
