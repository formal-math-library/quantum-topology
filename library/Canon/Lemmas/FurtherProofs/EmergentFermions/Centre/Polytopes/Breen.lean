/-
The Breen polytope of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BreenPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Hexagonators

/-!
# The braiding of a braiding

* `FurtherProofs.EmergentFermions.CentreLaws.breenPolytope`: the braiding of half-braided objects
  is natural at braidings, compatibly with both hexagonators.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions.CentreLaws

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (L : CentreLaws MC)

/-- The Breen polytope holds since the cell of a braiding is pasted from monoidality cells. -/
theorem breenPolytope : L.hexagonators.BreenPolytope := fun X Y Z => by
  refine Subtype.ext (core_breenPasting (MC.assocCounitIso X.obj Y.obj Z.obj)
    (MC.assocUnitIso Y.obj X.obj Z.obj) (MC.assocCounitIso Y.obj X.obj Z.obj)
    (MC.assocUnitIso Y.obj Z.obj X.obj) (MC.assocUnitIso Z.obj Y.obj X.obj)
    (MC.assocCounitIso X.obj Z.obj Y.obj) (MC.assocUnitIso Z.obj X.obj Y.obj)
    (MC.assocCounitIso Z.obj X.obj Y.obj) (MC.assocInvAdjunction _ _ _).right_triangle
    (MC.assocInvAdjunction _ _ _).right_triangle (X.braiding.monoidality Y.obj Z.obj)
    (X.braiding.monoidality Z.obj Y.obj)
    (crossSquare_idCell (h := X.braiding) (Y.braiding.app Z.obj)) rfl rfl
    ((crossSquare_id (h := L.tensorBraiding X.braiding Y.braiding)
      (h' := L.tensorBraiding Y.braiding X.braiding)
      (braidingCell X.braiding.squares X.braiding.monoidality Y.braiding.app) Z.obj).trans ?_)
    (S := hexagonCell Y.braiding.app X.braiding.app Z.obj)
    (S' := hexagonCell X.braiding.app Y.braiding.app Z.obj) ?_ ?_)
  all_goals exact Iso.ext (by
    simp only [eqToIso_refl, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl)

end FurtherProofs.EmergentFermions.CentreLaws
