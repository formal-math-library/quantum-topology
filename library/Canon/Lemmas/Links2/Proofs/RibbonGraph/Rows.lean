import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Rows
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeColours

/-!
# The objects of lines of ends and of boundaries are objects of rows

The proofs attach an object to a line of ends (`RibbonSkein.OtherBridge.lineObj`) and to a set of
framed coloured points of the square (`RibbonGraphB.Boundary.evalObj`). The official notion is the
object of a bracketed row of signed colours (`RibbonDiagramB.obj`). All three are tensor products
of colours and duals of colours. The first two are bracketed to the right, so they are the objects
of the rows that are bracketed to the right, and for a row with another bracketing the comparison
is the rebracketing.

## Main results

* `Published2.Links.RibbonGraph.lineObj_eq_obj`, `Published2.Links.RibbonGraph.evalObj_eq_obj`:
  the objects are those of the rows that are bracketed to the right.
* `Published2.Links.RibbonGraph.lineObjEnds`, `Published2.Links.RibbonGraph.evalObjBoundary`:
  the comparison for every row.
* `Published2.Links.RibbonGraph.lineObjEnds_hom_comp`,
  `Published2.Links.RibbonGraph.evalObjBoundary_hom_comp`: the comparisons are natural.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

open RibbonSkein.OtherBridge (lineObj)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The object of a line of ends is the object of the row that lists the ends and is bracketed to
the right. -/
theorem lineObj_eq_obj (s : List (Canon.TangleEnd V)) : lineObj s = obj (listRow s) :=
  (obj_listRow s).symm

/-- The object of the line of ends of a row is the product, bracketed to the right, of the objects
of the entries of the row. -/
theorem lineObj_ends (X : FreeMonoidalCategory (V × Bool)) :
    lineObj (ends X) = tensorList (endObjs X) :=
  congrArg tensorList (endObjs_eq_map X).symm

/-- The object of the line of ends of a row, with any bracketing, is the object of the row up to
rebracketing. -/
def lineObjEnds (X : FreeMonoidalCategory (V × Bool)) : lineObj (ends X) ≅ obj X :=
  eqToIso (lineObj_ends X) ≪≫ rowIso X

/-- The comparison of the object of the line of ends with the object of the row commutes with the
rebracketings of rows. -/
theorem lineObjEnds_hom_comp {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) :
    (lineObjEnds X).hom ≫ rowMap s =
      eqToHom (congrArg lineObj (ends_eq_of_hom s)) ≫ (lineObjEnds Y).hom := by
  simp only [lineObjEnds, Iso.trans_hom, eqToIso.hom, Category.assoc, rowIso_hom_comp_rowMap,
    eqToHom_trans_assoc]

/-- The evaluation of a boundary is the object of the row that lists the colours and directions of
its points, in the order in which they are read, and is bracketed to the right. -/
theorem evalObj_eq_obj (A : Boundary V) : A.evalObj = obj (listRow A.colWord) := by
  rw [obj_listRow, Boundary.colWord, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun a _ => ?_)
  obtain ⟨p, w, X, d⟩ := a
  cases d <;> rfl

/-- The evaluation of the boundary of a row, with any bracketing, is the object of the row up to
rebracketing. -/
abbrev evalObjBoundary (X : FreeMonoidalCategory (V × Bool)) : (boundary X).evalObj ≅ obj X :=
  rowEval X

/-- The comparison of the evaluation of the boundary with the object of the row commutes with the
rebracketings of rows. -/
theorem evalObjBoundary_hom_comp {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) :
    (evalObjBoundary X).hom ≫ rowMap s =
      eqToHom (by rw [Boundary.evalObj, Boundary.evalObj, map_ptObj_pointList_boundary,
        map_ptObj_pointList_boundary, endObjs_eq_of_hom s]) ≫ (evalObjBoundary Y).hom := by
  simp only [rowEval, Iso.trans_hom, eqToIso.hom, Category.assoc, rowIso_hom_comp_rowMap,
    eqToHom_trans_assoc]

end Published2.Links.RibbonGraph
