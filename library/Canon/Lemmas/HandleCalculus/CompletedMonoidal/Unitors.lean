/-
The unitor equivalences of the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Unit
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The unitors as adjoint equivalences of homomorphisms

`Completed.tensorUnit k` is the unit category with the unitors of
  `Canon.Lemmas.HandleCalculus.CompletedMonoidal.Unit`
as adjoint equivalences, pseudonatural in the category.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]


/-- The left unitor as a strong transformation. -/
noncomputable def leftTrans :
    (Bicategory.Prod.sectR (unitCat k) (TwoVect.{u, u, u + 1} k)).toPseudofunctor.comp
        (tensor k) ⟶ Pseudofunctor.id (TwoVect.{u, u, u + 1} k) where
  app C := leftHom C
  naturality f := leftNatIso f
  naturality_naturality η := leftNatIso_naturality η
  naturality_id C := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext (denseLeft C) ?_ ?_ <;>
      infer_instance
  naturality_comp {A B C} f g := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext (denseLeft A) ?_ ?_ <;>
      infer_instance

/-- The inverse left unitor as a strong transformation. -/
noncomputable def leftInvTrans :
    Pseudofunctor.id (TwoVect.{u, u, u + 1} k) ⟶
      (Bicategory.Prod.sectR (unitCat k) (TwoVect.{u, u, u + 1} k)).toPseudofunctor.comp
        (tensor k) where
  app C := leftInvHom C
  naturality f := leftInvNatIso f
  naturality_naturality η := leftInvNatIso_naturality η
  naturality_id C := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance
  naturality_comp {A B C} f g := by
    dsimp [Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance

/-- The right unitor as a strong transformation. -/
noncomputable def rightTrans :
    (Bicategory.Prod.sectL (TwoVect.{u, u, u + 1} k) (unitCat k)).toPseudofunctor.comp
        (tensor k) ⟶ Pseudofunctor.id (TwoVect.{u, u, u + 1} k) where
  app C := rightHom C
  naturality f := rightNatIso f
  naturality_naturality η := rightNatIso_naturality η
  naturality_id C := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext (denseRight C) ?_ ?_ <;>
      infer_instance
  naturality_comp {A B C} f g := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext (denseRight A) ?_ ?_ <;>
      infer_instance

/-- The inverse right unitor as a strong transformation. -/
noncomputable def rightInvTrans :
    Pseudofunctor.id (TwoVect.{u, u, u + 1} k) ⟶
      (Bicategory.Prod.sectL (TwoVect.{u, u, u + 1} k) (unitCat k)).toPseudofunctor.comp
        (tensor k) where
  app C := rightInvHom C
  naturality f := rightInvNatIso f
  naturality_naturality η := rightInvNatIso_naturality η
  naturality_id C := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance
  naturality_comp {A B C} f g := by
    dsimp [Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance

/-- The unit of the left unitor equivalence. -/
noncomputable def leftUnitMod :
    𝟙 ((Bicategory.Prod.sectR (unitCat k) (TwoVect.{u, u,
      u + 1} k)).toPseudofunctor.comp (tensor k)) ≅
      leftTrans ≫ leftInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun C => leftUnit C) (by
    intro A B f
    dsimp [leftTrans, leftInvTrans, Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor,
        Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, Iso.trans]
    refine EqAlong.ext (denseLeft A) ?_ ?_ <;>
      infer_instance)

/-- The counit of the left unitor equivalence. -/
noncomputable def leftCounitMod :
    leftInvTrans ≫ leftTrans ≅ 𝟙 (Pseudofunctor.id (TwoVect.{u, u, u + 1} k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun C => leftCounit C) (by
    intro A B f
    dsimp [leftTrans, leftInvTrans, Bicategory.Prod.sectR, StrictlyUnitaryPseudofunctor.mk', tensor,
        Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, Iso.trans]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance)

/-- The left unitor equivalence. -/
noncomputable def leftEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectR (unitCat k) (TwoVect.{u, u,
        u + 1} k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (TwoVect.{u, u, u + 1} k)) where
  hom := leftTrans
  inv := leftInvTrans
  unit := leftUnitMod
  counit := leftCounitMod
  left_triangle := triangle_of_app _ _ fun C => by
    change (leftUnit C).hom ▷ leftHom C ≫
        (α_ (leftHom C) (leftInvHom C) (leftHom C)).hom ≫ leftHom C ◁ (leftCounit C).hom =
      (λ_ (leftHom C)).hom ≫ (ρ_ (leftHom C)).inv
    exact EqAlong.ext (denseLeft C)
      (((eqAlong_leftUnit _).whiskerRight _).comp
        ((eqAlong_associator _ _ _ _).comp (EqAlong.whiskerLeft (eqAlong_leftCounit _))))
      ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

/-- The unit of the right unitor equivalence. -/
noncomputable def rightUnitMod :
    𝟙 ((Bicategory.Prod.sectL (TwoVect.{u, u, u + 1} k) (unitCat k)).toPseudofunctor.comp
      (tensor k)) ≅
      rightTrans ≫ rightInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun C => rightUnit C) (by
    intro A B f
    dsimp [rightTrans, rightInvTrans, Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk',
        tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, Iso.trans]
    refine EqAlong.ext (denseRight A) ?_ ?_ <;>
      infer_instance)

/-- The counit of the right unitor equivalence. -/
noncomputable def rightCounitMod :
    rightInvTrans ≫ rightTrans ≅ 𝟙 (Pseudofunctor.id (TwoVect.{u, u, u + 1} k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun C => rightCounit C) (by
    intro A B f
    dsimp [rightTrans, rightInvTrans, Bicategory.Prod.sectL, StrictlyUnitaryPseudofunctor.mk',
        tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Pseudofunctor.id,
      PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id, Iso.trans]
    refine EqAlong.ext IsLinearDense.id ?_ ?_ <;>
      infer_instance)

/-- The right unitor equivalence. -/
noncomputable def rightEquiv :
    Bicategory.Equivalence ((Bicategory.Prod.sectL (TwoVect.{u, u,
        u + 1} k) (unitCat k)).toPseudofunctor.comp (tensor k))
      (Pseudofunctor.id (TwoVect.{u, u, u + 1} k)) where
  hom := rightTrans
  inv := rightInvTrans
  unit := rightUnitMod
  counit := rightCounitMod
  left_triangle := triangle_of_app _ _ fun C => by
    change (rightUnit C).hom ▷ rightHom C ≫
        (α_ (rightHom C) (rightInvHom C) (rightHom C)).hom ≫ rightHom C ◁ (rightCounit C).hom =
      (λ_ (rightHom C)).hom ≫ (ρ_ (rightHom C)).inv
    exact EqAlong.ext (denseRight C)
      (((eqAlong_rightUnit _).whiskerRight _).comp
        ((eqAlong_associator _ _ _ _).comp (EqAlong.whiskerLeft (eqAlong_rightCounit _))))
      ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

variable (k) in
/-- The unit category with its unitors. -/
noncomputable def tensorUnit : TensorUnit (assocData.{u} k) where
  unit := unitCat k
  leftUnitor := leftEquiv
  rightUnitor := rightEquiv

end HandleCalculus.CompletedTensor.Completed
