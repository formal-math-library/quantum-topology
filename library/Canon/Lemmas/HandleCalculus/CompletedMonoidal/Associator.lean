/-
The associator of the completed product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.AssociatorCells

/-!
# The associator of the completed product

The reassociation functors form an adjoint equivalence of homomorphisms; its cells are identities
on pure tensors.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k]

variable {A B C A' B' C' A'' B'' C'' : TwoVect.{u, u, u + 1} k}

theorem assocNatIso_id (A B C : TwoVect.{u, u, u + 1} k) :
    (assocNatIso (𝟙 A) (𝟙 B) (𝟙 C)).hom ≫
        assocHom A B C ◁ (tensorHom₂ (𝟙 (𝟙 A)) (tensorHom₂ (𝟙 (𝟙 B)) (𝟙 (𝟙 C))) ≫
          tensorHom₂ (𝟙 (𝟙 A)) (tensorId B C).hom ≫ (tensorId A (prodObj B C)).hom) =
      (tensorHom₂ (tensorId A B).hom (𝟙 (𝟙 C)) ≫ (tensorId (prodObj A B) C).hom) ▷
          assocHom A B C ≫ (λ_ (assocHom A B C)).hom ≫ (ρ_ (assocHom A B C)).inv := by
  refine EqAlong.ext dense₃ ?_ ?_ <;> infer_instance

theorem assocInvNatIso_id (A B C : TwoVect.{u, u, u + 1} k) :
    (assocInvNatIso (𝟙 A) (𝟙 B) (𝟙 C)).hom ≫
        assocInvHom A B C ◁
          (tensorHom₂ (tensorId A B).hom (𝟙 (𝟙 C)) ≫ (tensorId (prodObj A B) C).hom) =
      (tensorHom₂ (𝟙 (𝟙 A)) (tensorHom₂ (𝟙 (𝟙 B)) (𝟙 (𝟙 C))) ≫
            tensorHom₂ (𝟙 (𝟙 A)) (tensorId B C).hom ≫ (tensorId A (prodObj B C)).hom) ▷
          assocInvHom A B C ≫
        (λ_ (assocInvHom A B C)).hom ≫ (ρ_ (assocInvHom A B C)).inv := by
  refine EqAlong.ext dense₃' ?_ ?_ <;> infer_instance

theorem assocNatIso_comp (f : A ⟶ A') (f' : B ⟶ B') (f'' : C ⟶ C') (g : A' ⟶ A'')
    (g' : B' ⟶ B'') (g'' : C' ⟶ C'') :
    (assocNatIso (f ≫ g) (f' ≫ g') (f'' ≫ g'')).hom ≫
        assocHom A B C ◁
          (tensorHom₂ (𝟙 (f ≫ g)) (tensorHom₂ (𝟙 (f' ≫ g')) (𝟙 (f'' ≫ g''))) ≫
            tensorHom₂ (𝟙 (f ≫ g)) (tensorComp f' g' f'' g'').hom ≫
              (tensorComp f g (tensorHom f' f'') (tensorHom g' g'')).hom) =
      (tensorHom₂ (tensorComp f g f' g').hom (𝟙 (f'' ≫ g'')) ≫
            (tensorComp (tensorHom f f') (tensorHom g g') f'' g'').hom) ▷ assocHom A'' B'' C'' ≫
        (α_ (tensorHom (tensorHom f f') f'') (tensorHom (tensorHom g g') g'')
              (assocHom A'' B'' C'')).hom ≫
          tensorHom (tensorHom f f') f'' ◁ (assocNatIso g g' g'').hom ≫
            (α_ (tensorHom (tensorHom f f') f'') (assocHom A' B' C')
                  (tensorHom g (tensorHom g' g''))).inv ≫
              (assocNatIso f f' f'').hom ▷ tensorHom g (tensorHom g' g'') ≫
                (α_ (assocHom A B C) (tensorHom f (tensorHom f' f''))
                    (tensorHom g (tensorHom g' g''))).hom := by
  refine EqAlong.ext dense₃ ?_ ?_ <;> infer_instance

theorem assocInvNatIso_comp (f : A ⟶ A') (f' : B ⟶ B') (f'' : C ⟶ C') (g : A' ⟶ A'')
    (g' : B' ⟶ B'') (g'' : C' ⟶ C'') :
    (assocInvNatIso (f ≫ g) (f' ≫ g') (f'' ≫ g'')).hom ≫
        assocInvHom A B C ◁
          (tensorHom₂ (tensorComp f g f' g').hom (𝟙 (f'' ≫ g'')) ≫
            (tensorComp (tensorHom f f') (tensorHom g g') f'' g'').hom) =
      (tensorHom₂ (𝟙 (f ≫ g)) (tensorHom₂ (𝟙 (f' ≫ g')) (𝟙 (f'' ≫ g''))) ≫
            tensorHom₂ (𝟙 (f ≫ g)) (tensorComp f' g' f'' g'').hom ≫
              (tensorComp f g (tensorHom f' f'') (tensorHom g' g'')).hom) ▷
          assocInvHom A'' B'' C'' ≫
        (α_ (tensorHom f (tensorHom f' f'')) (tensorHom g (tensorHom g' g''))
              (assocInvHom A'' B'' C'')).hom ≫
          tensorHom f (tensorHom f' f'') ◁ (assocInvNatIso g g' g'').hom ≫
            (α_ (tensorHom f (tensorHom f' f'')) (assocInvHom A' B' C')
                  (tensorHom (tensorHom g g') g'')).inv ≫
              (assocInvNatIso f f' f'').hom ▷ tensorHom (tensorHom g g') g'' ≫
                (α_ (assocInvHom A B C) (tensorHom (tensorHom f f') f'')
                    (tensorHom (tensorHom g g') g'')).hom := by
  refine EqAlong.ext dense₃' ?_ ?_ <;> infer_instance

set_option maxHeartbeats 2000000 in
/-- The reassociations `(C ⊠ D) ⊠ E ⟶ C ⊠ (D ⊠ E)` as a strong transformation. -/
noncomputable def assocTrans :
    tensorLeftAssoc (tensor.{u} k) ⟶ tensorRightAssoc (tensor.{u} k) where
  app X := assocHom X.1.1 X.1.2 X.2
  naturality f := assocNatIso f.1.1 f.1.2 f.2
  naturality_naturality η := assocNatIso_naturality η.1.1 η.1.2 η.2
  naturality_id X := by
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    exact assocNatIso_id _ _ _
  naturality_comp := by
    intro X Y Z f g
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    exact assocNatIso_comp _ _ _ _ _ _

set_option maxHeartbeats 2000000 in
/-- The inverse reassociations `C ⊠ (D ⊠ E) ⟶ (C ⊠ D) ⊠ E` as a strong transformation. -/
noncomputable def assocInvTrans :
    tensorRightAssoc (tensor.{u} k) ⟶ tensorLeftAssoc (tensor.{u} k) where
  app X := assocInvHom X.1.1 X.1.2 X.2
  naturality f := assocInvNatIso f.1.1 f.1.2 f.2
  naturality_naturality η := assocInvNatIso_naturality η.1.1 η.1.2 η.2
  naturality_id X := by
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    exact assocInvNatIso_id _ _ _
  naturality_comp := by
    intro X Y Z f g
    dsimp [tensorLeftAssoc, tensorRightAssoc, tensor, Pseudofunctor.prod, Pseudofunctor.comp,
      PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, Bicategory.Prod.reassoc,
      Pseudofunctor.id, PrelaxFunctor.id, PrelaxFunctorStruct.id, StrictPseudofunctor.mk',
      Prefunctor.id, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.mapIso, Iso.trans,
      Iso.prod, Iso.refl]
    exact assocInvNatIso_comp _ _ _ _ _ _

variable (C D E : TwoVect.{u, u, u + 1} k)

/-- The unit `𝟙 ≅ a ≫ a⁻¹` of the reassociation. -/
noncomputable def assocUnit :
    𝟙 (prodObj (prodObj C D) E) ≅ assocHom C D E ≫ assocInvHom C D E :=
  pureIso dense₃ _ _

/-- The counit `a⁻¹ ≫ a ≅ 𝟙` of the reassociation. -/
noncomputable def assocCounit :
    assocInvHom C D E ≫ assocHom C D E ≅ 𝟙 (prodObj C (prodObj D E)) :=
  pureIso dense₃' _ _

variable {C D E} {I : Type (u + 1)} [Category.{u} I] (P : I ⥤ (Ob C)) (Q : I ⥤ (Ob D))
  (R : I ⥤ (Ob E))

instance eqAlong_assocUnit : EqAlong (tens (tens P Q) R) (assocUnit C D E).hom := ⟨fun i =>
  cellApp_pureIso dense₃ _ _ ((P.obj i, Q.obj i), R.obj i)⟩

instance eqAlong_assocCounit : EqAlong (tens P (tens Q R)) (assocCounit C D E).hom := ⟨fun i =>
  cellApp_pureIso dense₃' _ _ (P.obj i, Q.obj i, R.obj i)⟩


theorem assocUnit_naturality (f : A ⟶ A') (f' : B ⟶ B') (f'' : C ⟶ C') :
    tensorHom (tensorHom f f') f'' ◁ (assocUnit A' B' C').hom ≫
        (α_ (tensorHom (tensorHom f f') f'') (assocHom A' B' C') (assocInvHom A' B' C')).inv ≫
          (assocNatIso f f' f'').hom ▷ assocInvHom A' B' C' ≫
            (α_ (assocHom A B C) (tensorHom f (tensorHom f' f'')) (assocInvHom A' B' C')).hom ≫
              assocHom A B C ◁ (assocInvNatIso f f' f'').hom ≫
                (α_ (assocHom A B C) (assocInvHom A B C) (tensorHom (tensorHom f f') f'')).inv =
      ((ρ_ (tensorHom (tensorHom f f') f'')).hom ≫ (λ_ (tensorHom (tensorHom f f') f'')).inv) ≫
        (assocUnit A B C).hom ▷ tensorHom (tensorHom f f') f'' := by
  refine EqAlong.ext dense₃ ?_ ?_ <;> infer_instance

theorem assocCounit_naturality (f : A ⟶ A') (f' : B ⟶ B') (f'' : C ⟶ C') :
    tensorHom f (tensorHom f' f'') ◁ (assocCounit A' B' C').hom ≫
        (ρ_ (tensorHom f (tensorHom f' f''))).hom ≫ (λ_ (tensorHom f (tensorHom f' f''))).inv =
      ((α_ (tensorHom f (tensorHom f' f'')) (assocInvHom A' B' C') (assocHom A' B' C')).inv ≫
          (assocInvNatIso f f' f'').hom ▷ assocHom A' B' C' ≫
            (α_ (assocInvHom A B C) (tensorHom (tensorHom f f') f'') (assocHom A' B' C')).hom ≫
              assocInvHom A B C ◁ (assocNatIso f f' f'').hom ≫
                (α_ (assocInvHom A B C) (assocHom A B C) (tensorHom f (tensorHom f' f''))).inv) ≫
        (assocCounit A B C).hom ▷ tensorHom f (tensorHom f' f'') := by
  refine EqAlong.ext dense₃' ?_ ?_ <;> infer_instance

set_option maxHeartbeats 2000000 in
/-- The unit of the reassociation equivalence. -/
noncomputable def assocUnitMod :
    𝟙 (tensorLeftAssoc (tensor.{u} k)) ≅ assocTrans ≫ assocInvTrans :=
  Pseudofunctor.StrongTrans.isoMk (fun X => assocUnit X.1.1 X.1.2 X.2) (by
  intro X Y f
  dsimp [assocTrans, assocInvTrans, tensorLeftAssoc, tensorRightAssoc, tensor,
    Pseudofunctor.prod, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Bicategory.Prod.reassoc, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, StrictPseudofunctor.mk', Prefunctor.id, Iso.trans]
  exact assocUnit_naturality _ _ _)

set_option maxHeartbeats 2000000 in
/-- The counit of the reassociation equivalence. -/
noncomputable def assocCounitMod :
    assocInvTrans ≫ assocTrans ≅ 𝟙 (tensorRightAssoc (tensor.{u} k)) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => assocCounit X.1.1 X.1.2 X.2) (by
  intro X Y f
  dsimp [assocTrans, assocInvTrans, tensorLeftAssoc, tensorRightAssoc, tensor,
    Pseudofunctor.prod, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, Bicategory.Prod.reassoc, Pseudofunctor.id, PrelaxFunctor.id,
    PrelaxFunctorStruct.id, StrictPseudofunctor.mk', Prefunctor.id, Iso.trans]
  exact assocCounit_naturality _ _ _)

/-- A triangle identity between modifications holds once it holds at every component. -/
theorem triangle_of_app {B : Type*} [Bicategory B] {M : Type*} [Bicategory M] {F G : B ⥤ᵖ M}
    {σ : F ⟶ G} {τ : G ⟶ F} (η : 𝟙 F ≅ σ ≫ τ) (ε : τ ≫ σ ≅ 𝟙 G)
    (h : ∀ X, η.hom.as.app X ▷ σ.app X ≫ (α_ (σ.app X) (τ.app X) (σ.app X)).hom ≫
        σ.app X ◁ ε.hom.as.app X = (λ_ (σ.app X)).hom ≫ (ρ_ (σ.app X)).inv) :
    leftZigzagIso η ε = λ_ σ ≪≫ (ρ_ σ).symm := by
  apply Iso.ext
  refine Pseudofunctor.StrongTrans.homCategory.ext fun X => ?_
  refine Eq.trans ?_ (h X)
  simp [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]

theorem assoc_left_triangle :
    leftZigzagIso (assocUnitMod.{u} (k := k)) assocCounitMod =
      λ_ assocTrans ≪≫ (ρ_ assocTrans).symm := by
  refine triangle_of_app _ _ fun X => ?_
  obtain ⟨⟨A, B⟩, C⟩ := X
  change (assocUnit A B C).hom ▷ assocHom A B C ≫
      (α_ (assocHom A B C) (assocInvHom A B C) (assocHom A B C)).hom ≫
        assocHom A B C ◁ (assocCounit A B C).hom =
      (λ_ (assocHom A B C)).hom ≫ (ρ_ (assocHom A B C)).inv
  exact EqAlong.ext dense₃
    (((eqAlong_assocUnit _ _ _).whiskerRight _).comp
      ((eqAlong_associator _ _ _ _).comp
        (EqAlong.whiskerLeft (eqAlong_assocCounit _ _ _))))
    ((eqAlong_leftUnitor _ _).comp (eqAlong_rightUnitor_inv _ _))

/-- The reassociations as an adjoint equivalence of homomorphisms: unit and counit are
identities on pure tensors. -/
noncomputable def associator :
    Bicategory.Equivalence (tensorLeftAssoc (tensor.{u} k))
      (tensorRightAssoc (tensor.{u} k)) where
  hom := assocTrans
  inv := assocInvTrans
  unit := assocUnitMod
  counit := assocCounitMod
  left_triangle := assoc_left_triangle

end HandleCalculus.CompletedTensor.Completed
