/-
The pentagonator of the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Associator

/-!
# The pentagonator of the completed product

The two paths of reassociations from `((x ⊠ y) ⊠ z) ⊠ t` agree on pure tensors, so the
pentagonator has identities as components there and satisfies the associahedron axiom.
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

variable (k : Type u) [Field k]

/-- The completed product with its reassociation. -/
noncomputable abbrev assocData : TensorAssociator (TwoVect.{u, u, u + 1} k) :=
  ⟨tensor k, associator⟩

variable {k}

section Normal

variable {A A' B B' C C' : TwoVect.{u, u, u + 1} k}

theorem tensor_obj : (tensor.{u} k).obj (A, B) = prodObj A B := rfl

theorem tensor_map (f : A ⟶ A') (g : B ⟶ B') : (tensor k).map (f ×ₘ g) = tensorHom f g := rfl

theorem assocData_tensorObj : (assocData.{u} k).tensorObj A B = prodObj A B := rfl

theorem assocData_tensorHom (f : A ⟶ A') (g : B ⟶ B') :
    (assocData k).tensorHom f g = tensorHom f g := rfl

theorem assocData_assocApp : (assocData k).assocApp A B C = assocHom A B C := rfl

theorem assocData_assocNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (assocData k).assocNat f g h = assocNatIso f g h := rfl

variable {I : Type (u + 1)} [Category.{u} I]

instance eqAlong_pasteNat {a b c a' b' c' : TwoVect.{u, u, u + 1} k} {f : a ⟶ a'}
    {g : b ⟶ b'} {h : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob b)} [MapsTo x₁ P Q] {n₁ : f ≫ x₁' ≅ x₁ ≫ g}
    {n₂ : g ≫ x₂' ≅ x₂ ≫ h} [h₁ : EqAlong P n₁.hom] [h₂ : EqAlong Q n₂.hom] :
    EqAlong P (pasteNat n₁ n₂).hom :=
  (eqAlong_associator_inv _ _ _ _).comp ((h₁.whiskerRight _).comp
    ((eqAlong_associator _ _ _ _).comp
      ((EqAlong.whiskerLeft h₂).comp (eqAlong_associator_inv _ _ _ _))))

instance eqAlong_idNat (P : I ⥤ (Ob A)) (f : A ⟶ B) : EqAlong P (idNat f).hom :=
  (eqAlong_rightUnitor P f).comp (eqAlong_leftUnitor_inv P f)

instance eqAlong_tensorNat {a b a' b' c d c' d' : TwoVect.{u, u, u + 1} k} {f : a ⟶ a'}
    {f' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {g : c ⟶ c'} {g' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob c)} {σ : f ≫ x' ≅ x ≫ f'}
    {τ : g ≫ y' ≅ y ≫ g'} [hσ : EqAlong P σ.hom] [hτ : EqAlong Q τ.hom] :
    EqAlong (tens P Q) ((assocData k).tensorNat σ τ).hom :=
  (eqAlong_tensorComp f x' g y' P Q).inv.comp
    ((hσ.tensorHom₂ hτ).comp (eqAlong_tensorComp x f' y g' P Q))

instance eqAlong_tensorHomIso {f f' : A ⟶ A'} {g g' : B ⟶ B'} {e₁ : f ≅ f'} {e₂ : g ≅ g'}
    {P : I ⥤ (Ob A)} {Q : I ⥤ (Ob B)} [h₁ : EqAlong P e₁.hom] [h₂ : EqAlong Q e₂.hom] :
    EqAlong (tens P Q) ((assocData k).tensorHomIso e₁ e₂).hom :=
  h₁.tensorHom₂ h₂

instance eqAlong_tensorIdIso (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) :
    EqAlong (tens P Q) ((assocData k).tensorIdIso A B).hom :=
  eqAlong_tensorId P Q

instance eqAlong_tensorIso3 {a b c d b' a' e f g e' : TwoVect.{u, u, u + 1} k}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e}
    {z₂ : e ⟶ f} {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g}
    {π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂}
    {P : I ⥤ (Ob a)} {Q : I ⥤ (Ob a')} {P₁ : I ⥤ (Ob b)} {Q₁ : I ⥤ (Ob e)}
    [MapsTo x₁ P P₁] [MapsTo z₁ Q Q₁] [h₁ : EqAlong P π₁.hom] [h₂ : EqAlong Q π₂.hom] :
    EqAlong (tens P Q) ((assocData k).tensorIso3 π₁ π₂).hom :=
  (EqAlong.whiskerLeft (K := tensorHom x₁ z₁) (eqAlong_tensorComp x₂ x₃ z₂ z₃ P₁ Q₁).inv).comp
    ((eqAlong_tensorComp x₁ (x₂ ≫ x₃) z₁ (z₂ ≫ z₃) P Q).inv.comp
      ((h₁.tensorHom₂ h₂).comp (eqAlong_tensorComp y₁ y₂ w₁ w₂ P Q)))

end Normal


variable (A B C D : TwoVect.{u, u, u + 1} k)

/-- All pure tensors `((x ⊠ y) ⊠ z) ⊠ t`. -/
noncomputable abbrev pure₄ :
    (((Ob A) × (Ob B)) × (Ob C)) × (Ob D) ⥤
      (Ob (prodObj (prodObj (prodObj A B) C) D)) :=
  tens
    (tens
      (tens
        (CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
          CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob C) ⋙
            CategoryTheory.Prod.fst (Ob A) (Ob B))
        (CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
          CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob C) ⋙
            CategoryTheory.Prod.snd (Ob A) (Ob B)))
      (CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
        CategoryTheory.Prod.snd ((Ob A) × (Ob B)) (Ob C)))
    (CategoryTheory.Prod.snd (((Ob A) × (Ob B)) × (Ob C)) (Ob D))

/-- The fourfold pure tensors are dense. -/
theorem dense₄ : IsLinearDense k (pure₄ A B C D) :=
  isLinearDense_prod (C := (prodObj (prodObj A B) C)) (D := D)
    (dense₃ (C := A) (D := B) (E := C)) IsLinearDense.id

/-- The component of the pentagonator. -/
noncomputable def pentagonCell :
    tensorHom (assocHom A B C) (𝟙 D) ≫ assocHom A (prodObj B C) D ≫
        tensorHom (𝟙 A) (assocHom B C D) ≅
      assocHom (prodObj A B) C D ≫ assocHom A B (prodObj C D) :=
  pureIso (dense₄ A B C D) _ _

variable {A B C D} {I : Type (u + 1)} [Category.{u} I]

instance eqAlong_pentagonCell (P : I ⥤ (Ob A)) (Q : I ⥤ (Ob B)) (R : I ⥤ (Ob C))
    (T : I ⥤ (Ob D)) :
    EqAlong (tens (tens (tens P Q) R) T) (pentagonCell A B C D).hom := ⟨fun i =>
  cellApp_pureIso (dense₄ A B C D) _ _ (((P.obj i, Q.obj i), R.obj i), T.obj i)⟩


theorem pentagonCell_naturality {A B C D A' B' C' D' : TwoVect.{u, u, u + 1} k}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (l : D ⟶ D') :
    (assocData k).tensorHom ((assocData k).tensorHom ((assocData k).tensorHom f g) h) l ◁
          (pentagonCell A' B' C' D').hom ≫ ((assocData k).pentagonTargetNat f g h l).hom =
      ((assocData k).pentagonSourceNat f g h l).hom ≫ (pentagonCell A B C D).hom ▷
          (assocData k).tensorHom f ((assocData k).tensorHom g ((assocData k).tensorHom h l)) := by
  dsimp only [assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    TensorAssociator.pentagonSourceNat, TensorAssociator.pentagonTargetNat]
  refine EqAlong.ext (dense₄ A B C D) ?_ ?_ <;>
    infer_instance

/-- The pentagonator of the completed product. -/
noncomputable def pentagonator : Bicategory.Pentagonator (assocData.{u} k) where
  app := pentagonCell
  naturality := pentagonCell_naturality

/-- All pure tensors `(((x ⊠ y) ⊠ z) ⊠ t) ⊠ s`. -/
noncomputable abbrev pure₅ (A B C D E : TwoVect.{u, u, u + 1} k) :
    ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) × (Ob E) ⥤
      (Ob (prodObj (prodObj (prodObj (prodObj A B) C) D) E)) :=
  tens
    (tens
      (tens
        (tens
          (CategoryTheory.Prod.fst ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) (Ob E) ⋙
            CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
              CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob C) ⋙
                CategoryTheory.Prod.fst (Ob A) (Ob B))
          (CategoryTheory.Prod.fst ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) (Ob E) ⋙
            CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
              CategoryTheory.Prod.fst ((Ob A) × (Ob B)) (Ob C) ⋙
                CategoryTheory.Prod.snd (Ob A) (Ob B)))
        (CategoryTheory.Prod.fst ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) (Ob E) ⋙
          CategoryTheory.Prod.fst (((Ob A) × (Ob B)) × (Ob C)) (Ob D) ⋙
            CategoryTheory.Prod.snd ((Ob A) × (Ob B)) (Ob C)))
      (CategoryTheory.Prod.fst ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) (Ob E) ⋙
        CategoryTheory.Prod.snd (((Ob A) × (Ob B)) × (Ob C)) (Ob D)))
    (CategoryTheory.Prod.snd ((((Ob A) × (Ob B)) × (Ob C)) × (Ob D)) (Ob E))

/-- The fivefold pure tensors are dense. -/
theorem dense₅ (A B C D E : TwoVect.{u, u, u + 1} k) :
    IsLinearDense k (pure₅ A B C D E) :=
  isLinearDense_prod (C := (prodObj (prodObj (prodObj A B) C) D))
    (D := E) (dense₄ A B C D) IsLinearDense.id

theorem pentagonator_associahedron : (pentagonator.{u} (k := k)).Associahedron := by
  intro A B C D E
  dsimp only [pentagonator, assocData_tensorHom, assocData_tensorObj, assocData_assocApp,
    assocData_assocNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₅ A B C D E) ?_ ?_ <;>
    infer_instance

end HandleCalculus.CompletedTensor.Completed
