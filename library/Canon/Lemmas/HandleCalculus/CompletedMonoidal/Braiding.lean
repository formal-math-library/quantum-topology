/-
The braiding of the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Pentagonator
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The exchange of the factors of a Deligne product

`Completed.braidHom` sends `x ⊠ y` to `y ⊠ x`.  It is its own inverse on pure tensors, so it gives
a braiding, an adjoint equivalence between `⊠` and the opposite product, whose unit and counit
are identities there.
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

variable {k : Type u} [Field k] {C D C' D' : TwoVect.{u, u, u + 1} k}

variable (C D) in
/-- The exchange `C ⊠ D ⟶ D ⊠ C` of the factors. -/
noncomputable def braidHom : prodObj C D ⟶ prodObj D C :=
  extendHom (boxCurried D C).flip

variable {x x' : Ob C} {y y' : Ob D}

/-- The exchange on a pure tensor of morphisms. -/
theorem braidHom_map_box (f : x ⟶ x') (g : y ⟶ y') :
    (linFunctor (braidHom C D)).map ((box C D).map (Prod.mkHom f g)) =
      (box D C).map (Prod.mkHom g f) := by
  refine (extend_map_box (boxCurried D C).flip f g).trans ?_
  change (box D C).map (Prod.mkHom (𝟙 y) f) ≫
      (box D C).map (Prod.mkHom g (𝟙 x')) = _
  rw [← Functor.map_comp]
  simp

variable {I : Type (u + 1)} [Category.{u} I]

instance mapsToBraidHom (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    MapsTo (braidHom C D) (tens P Q) (tens Q P) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (braidHom_map_box (P.map f) (Q.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The naturality cell of the exchange. -/
noncomputable def braidNatIso (f : C ⟶ C') (g : D ⟶ D') :
    tensorHom f g ≫ braidHom C' D' ≅ braidHom C D ≫ tensorHom g f :=
  pureIso dense₂ _ _

variable (C D) in
/-- The unit `𝟙 ≅ b ≫ b⁻¹` of the exchange. -/
noncomputable def braidUnit : 𝟙 (prodObj C D) ≅ braidHom C D ≫ braidHom D C :=
  pureIso dense₂ _ _

variable (C D) in
/-- The counit `b⁻¹ ≫ b ≅ 𝟙` of the exchange. -/
noncomputable def braidCounit : braidHom D C ≫ braidHom C D ≅ 𝟙 (prodObj D C) :=
  pureIso dense₂ _ _

instance eqAlong_braidNatIso (f : C ⟶ C') (g : D ⟶ D') (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    EqAlong (tens P Q) (braidNatIso f g).hom := ⟨fun i =>
  cellApp_pureIso dense₂ _ _ (P.obj i, Q.obj i)⟩

instance eqAlong_braidUnit (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D)) :
    EqAlong (tens P Q) (braidUnit C D).hom := ⟨fun i =>
  cellApp_pureIso dense₂ _ _ (P.obj i, Q.obj i)⟩

instance eqAlong_braidCounit (P : I ⥤ (Ob D)) (Q : I ⥤ (Ob C)) :
    EqAlong (tens P Q) (braidCounit C D).hom := ⟨fun i =>
  cellApp_pureIso dense₂ _ _ (P.obj i, Q.obj i)⟩

theorem braidNatIso_app (f : C ⟶ C') (g : D ⟶ D') (x : Ob C) (y : Ob D) :
    cellApp (braidNatIso f g).hom ((box C D).obj (x, y)) =
      𝟙 _ := by
  obtain ⟨_, e⟩ := cellApp_pureIso (dense₂ (C := C) (D := D)) (tensorHom f g ≫ braidHom C' D')
    (braidHom C D ≫ tensorHom g f) (x, y)
  exact e

/-- The exchange commutes with the tensor of two 2-cells. -/
theorem braidNatIso_naturality {f f' : C ⟶ C'} {g g' : D ⟶ D'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorHom₂ η θ ▷ braidHom C' D' ≫ (braidNatIso f' g').hom =
      (braidNatIso f g).hom ≫ braidHom C D ◁ tensorHom₂ θ η := by
  refine cell_ext dense₂ fun i => ?_
  obtain ⟨x, y⟩ := i
  change (linFunctor (braidHom C' D')).map (cellApp (tensorHom₂ η θ)
      ((box C D).obj (x, y))) ≫
    cellApp (braidNatIso f' g').hom ((box C D).obj (x, y)) =
      cellApp (braidNatIso f g).hom ((box C D).obj (x, y)) ≫
        cellApp (tensorHom₂ θ η) ((box D C).obj (y, x))
  rw [braidNatIso_app, braidNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (linFunctor (braidHom C' D')).map (tensorHom₂_app η θ x y)).trans
    ((braidHom_map_box _ _).trans (tensorHom₂_app θ η y x).symm)


/-- The exchange as a strong transformation. -/
noncomputable def braidTrans :
    tensor.{u} k ⟶ (Bicategory.Prod.swap (TwoVect.{u, u, u + 1} k)
      (TwoVect.{u, u, u + 1} k)).toPseudofunctor.comp (tensor k) where
  app X := braidHom X.1 X.2
  naturality f := braidNatIso f.1 f.2
  naturality_naturality η := braidNatIso_naturality η.1 η.2
  naturality_id X := by
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance
  naturality_comp := by
    intro X Y Z f g
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance

/-- The exchange read in the other direction. -/
noncomputable def braidInvTrans :
    (Bicategory.Prod.swap (TwoVect.{u, u, u + 1} k)
      (TwoVect.{u, u, u + 1} k)).toPseudofunctor.comp (tensor k) ⟶ tensor.{u} k where
  app X := braidHom X.2 X.1
  naturality f := braidNatIso f.2 f.1
  naturality_naturality η := braidNatIso_naturality η.2 η.1
  naturality_id X := by
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance
  naturality_comp := by
    intro X Y Z f g
    dsimp [Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans, Iso.prod, Iso.refl]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance

/-- The unit of the braiding. -/
noncomputable def braidUnitMod : 𝟙 (tensor.{u} k) ≅ braidTrans ≫ braidInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun X => braidUnit X.1 X.2) (by
    intro X Y f
    dsimp [braidTrans, braidInvTrans, Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Iso.trans]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance)

/-- The counit of the braiding. -/
noncomputable def braidCounitMod :
    braidInvTrans ≫ braidTrans ≅
      𝟙 ((Bicategory.Prod.swap (TwoVect.{u, u, u + 1} k)
        (TwoVect.{u, u, u + 1} k)).toPseudofunctor.comp (tensor k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => braidCounit X.1 X.2) (by
    intro X Y f
    dsimp [braidTrans, braidInvTrans, Bicategory.Prod.swap, StrictPseudofunctor.mk', tensor,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Iso.trans]
    refine EqAlong.ext dense₂ ?_ ?_ <;>
      infer_instance)

variable (k) in
/-- The braiding of the completed product. -/
noncomputable def braiding : Braiding (assocData.{u} k) where
  hom := braidTrans
  inv := braidInvTrans
  unit := braidUnitMod
  counit := braidCounitMod
  left_triangle := triangle_of_app _ _ fun X => by
    obtain ⟨A, B⟩ := X
    change (braidUnit A B).hom ▷ braidHom A B ≫
        (α_ (braidHom A B) (braidHom B A) (braidHom A B)).hom ≫
          braidHom A B ◁ (braidCounit A B).hom =
      (λ_ (braidHom A B)).hom ≫ (ρ_ (braidHom A B)).inv
    exact EqAlong.ext dense₂
      (((eqAlong_braidUnit _ _).whiskerRight _).comp
        ((eqAlong_associator _ _ _ _).comp (EqAlong.whiskerLeft (eqAlong_braidCounit _ _))))
      ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

end HandleCalculus.CompletedTensor.Completed
