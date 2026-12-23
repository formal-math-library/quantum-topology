/-
The outer faces of the cells of an undercategory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.BaseTrack
import Canon.Published2.Decalage.Projection

/-!
# The outer faces of the cells of an undercategory

A cell of the undercategory of a functor `C` from Segal's category to bisimplicial spaces is a cell
of `C` with a new first vertex in the first direction, together with conditions on its first column
and on the others.  So the rows of the undercategory map to the décalages of the rows of `C`, and
the map to `C` in the proofs on the value at the circle is this map followed by the official
projection of the décalage.

## Main results

* `Published2.Links.Decalage.firstLeg`: the rows of the undercategory over the décalages.
* `Published2.Links.Decalage.outerCells_eq_proj`: the outer faces are the projection of the
  décalage.
-/

open CategoryTheory Simplicial Opposite HigherCat FusionFieldTheory

noncomputable section

namespace Published2.Links.Decalage

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : SegalGamma)
  (k : Fin 2 → SimplexCategory)

/-- The map from a row of the undercategory to the décalage of the row of `C` at the same height:
the cell with its new first vertex. -/
def firstLeg : ((Codiagonal.decalage C).obj r).slice 0 k ⟶
    (Published2.Decalage.dec SSet).obj ((C.obj r).slice 0 k) where
  app n := (CircleValue.decalageShift C).app (r, (sliceFunctor 0 k).op.obj n) ≫
    (C.obj r).map ((Codiagonal.shiftRowIso k).inv.app n.unop).op
  naturality m n f := by
    have h := (CircleValue.decalageShift C).naturality ((𝟙 r, (sliceFunctor 0 k).op.map f) :
      (r, (sliceFunctor 0 k).op.obj m) ⟶ (r, (sliceFunctor 0 k).op.obj n))
    change (((Codiagonal.decalage C).map (𝟙 r)).app _ ≫
      ((Codiagonal.decalage C).obj r).map _) ≫ _ = _ ≫ (C.map (𝟙 r)).app _ ≫ (C.obj r).map _ at h
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      NatTrans.id_app, Category.id_comp, Category.id_comp] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans
      (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine ((C.obj r).map_comp _ _).symm.trans (Eq.trans ?_ ((C.obj r).map_comp _ _))
    exact congrArg (fun g => (C.obj r).map (Quiver.Hom.op g))
      ((Codiagonal.shiftRowIso k).inv.naturality f.unop).symm

/-- **The outer faces of the cells of the undercategory are, along every row, the projection of the
décalage of that row of `C`.** -/
theorem outerCells_eq_proj :
    Functor.whiskerLeft (sliceFunctor 0 k).op ((CircleValue.outerCells C).app r) =
      firstLeg C r k ≫ (Published2.Decalage.proj SSet).app ((C.obj r).slice 0 k) := by
  refine NatTrans.ext (funext fun n => ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((CircleValue.decalageShift C).app (r, (sliceFunctor 0 k).op.obj n) ≫ ·) ?_
  change (C.map (𝟙 r)).app _ ≫ (C.obj r).map _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  refine Eq.trans ?_ ((C.obj r).map_comp _ _)
  refine congrArg (fun g => (C.obj r).map (Quiver.Hom.op g)) (funext fun i => ?_)
  fin_cases i
  · exact (Category.comp_id (SimplexCategory.δ 0)).symm
  · exact (Category.comp_id (𝟙 (k 1))).symm

end Published2.Links.Decalage
