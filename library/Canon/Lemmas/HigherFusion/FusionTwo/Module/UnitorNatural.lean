import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Unitor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Module.UnitorOmega
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerUnit

/-!
# Whiskered transformations and composites with identities

The transformations between a composite with an identity and the functor are natural, and
inverse to each other.

## Main results

* `HigherFusion.leftUnitTransNatural`, `HigherFusion.rightUnitTransNatural`: naturality of the
  transformations with identity components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {F G : A ⥤ᵖ B}

/-- The transformations `(1)F ⟶ F` are natural in `F`. -/
def leftUnitTransNatural (σ : F ⟶ G) :
    preHom (Pseudofunctor.id A) σ ≫ leftUnitTrans G ≅ leftUnitTrans F ≫ σ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (σ.app a) ≪≫ (λ_ _).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    exact ChangeComparison.idNat_natural (σ.naturality f)

/-- The transformations `F(1) ⟶ F` are natural in `F`. -/
def rightUnitTransNatural (σ : F ⟶ G) :
    postHom σ (Pseudofunctor.id B) ≫ rightUnitTrans G ≅ rightUnitTrans F ≫ σ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => ρ_ (σ.app a) ≪≫ (λ_ _).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    have h := ChangeComparison.idNat_natural (σ.naturality f)
    conv_rhs at h => rw [← id_mapSquare (σ.naturality f)]
    exact h

/-- The identity is the composite of `(1)F ⟶ F` and its opposite. -/
def leftUnitTransUnit (F : A ⥤ᵖ B) : 𝟙 ((Pseudofunctor.id A).comp F) ≅ leftUnitTrans F ≫ leftUnitTransInv F :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj a))).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
    exact ChangeComparison.idNat_unit (F.map f)

/-- The identity is the composite of `F ⟶ (1)F` and its opposite. -/
def leftUnitTransCounit (F : A ⥤ᵖ B) : 𝟙 (F) ≅ leftUnitTransInv F ≫ leftUnitTrans F :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj a))).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
    exact ChangeComparison.idNat_unit (F.map f)

/-- The identity is the composite of `F(1) ⟶ F` and its opposite. -/
def rightUnitTransUnit (F : A ⥤ᵖ B) : 𝟙 (F.comp (Pseudofunctor.id B)) ≅ rightUnitTrans F ≫ rightUnitTransInv F :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj a))).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
    exact ChangeComparison.idNat_unit (F.map f)

/-- The identity is the composite of `F ⟶ F(1)` and its opposite. -/
def rightUnitTransCounit (F : A ⥤ᵖ B) : 𝟙 (F) ≅ rightUnitTransInv F ≫ rightUnitTrans F :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (λ_ (𝟙 (F.obj a))).symm) fun {a b} f => by
    rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat']
    exact ChangeComparison.idNat_unit (F.map f)

section Components

variable {a b c : A} (H : A ⥤ᵖ B)

/-- The component of `leftUnitTransNatural` respects modifications. -/
theorem leftUnit_natural_component {t t' : H.obj a ⟶ G.obj a} (δ : t ⟶ t') :
    ((H.map₂ (𝟙 (𝟙 a)) ▷ t ≫ H.map (𝟙 a) ◁ δ) ▷ 𝟙 _) ≫
        ((H.mapId a).hom ▷ t' ≫ (λ_ t').hom) ▷ 𝟙 _ ≫ (ρ_ t').hom ≫ (λ_ t').inv =
      (((H.mapId a).hom ▷ t ≫ (λ_ t).hom) ▷ 𝟙 _ ≫ (ρ_ t).hom ≫ (λ_ t).inv) ≫ 𝟙 _ ◁ δ := by
  rw [H.map₂_id]
  calc
    _ = 𝟙 _ ⊗≫ (H.map (𝟙 a) ◁ δ ≫ (H.mapId a).hom ▷ t') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

/-- The component of `leftUnitTransNatural` at an identity. -/
theorem leftUnit_id_component :
    (((H.mapId a).hom ▷ 𝟙 (H.obj a) ≫ (λ_ (𝟙 (H.obj a))).hom) ▷ 𝟙 _ ≫
        (ρ_ (𝟙 (H.obj a))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ 𝟙 (𝟙 (H.obj a)) =
      (H.map (𝟙 a) ◁ 𝟙 (𝟙 (H.obj a)) ≫ (ρ_ (H.map (𝟙 a))).hom ≫ (H.mapId a).hom) ▷ 𝟙 _ ≫
        (λ_ (𝟙 (H.obj a))).hom ≫ (ρ_ _).inv := by
  bicategory

/-- The component of `leftUnitTransNatural` at a composite. -/
theorem leftUnit_comp_component {K L : A ⥤ᵖ B} (σ : H ⟶ K) (τ : K ⟶ L) :
    (((H.mapId a).hom ▷ (σ.app a ≫ τ.app a) ≫ (λ_ (σ.app a ≫ τ.app a)).hom) ▷ 𝟙 _ ≫
        (ρ_ (σ.app a ≫ τ.app a)).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ 𝟙 (σ.app a ≫ τ.app a) =
      ((H.map₂ (ρ_ (𝟙 a)).inv ▷ (σ.app a ≫ τ.app a) ≫
            H.map (𝟙 a ≫ 𝟙 a) ◁ 𝟙 (σ.app a ≫ τ.app a)) ≫
          (H.mapComp (𝟙 a) (𝟙 a)).hom ▷ (σ.app a ≫ τ.app a) ≫
            (H.map (𝟙 a) ≫ H.map (𝟙 a)) ◁ 𝟙 (σ.app a ≫ τ.app a) ≫ (α_ _ _ _).hom ≫
            H.map (𝟙 a) ◁ ((α_ _ _ _).inv ≫ (σ.naturality (𝟙 a)).hom ▷ τ.app a ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv) ▷ 𝟙 _ ≫
        (α_ _ _ _).hom ≫ (H.map (𝟙 a) ≫ σ.app a) ◁
          (((K.mapId a).hom ▷ τ.app a ≫ (λ_ (τ.app a)).hom) ▷ 𝟙 _ ≫ (ρ_ (τ.app a)).hom ≫
            (λ_ _).inv) ≫
        (α_ _ _ _).inv ≫
          (((H.mapId a).hom ▷ σ.app a ≫ (λ_ (σ.app a)).hom) ▷ 𝟙 _ ≫ (ρ_ (σ.app a)).hom ≫
            (λ_ _).inv) ▷ τ.app a ≫ (α_ _ _ _).hom := by
  have hr : H.map₂ (ρ_ (𝟙 a)).inv ≫ (H.mapComp (𝟙 a) (𝟙 a)).hom =
      (ρ_ (H.map (𝟙 a))).inv ≫ H.map (𝟙 a) ◁ (H.mapId a).inv := by
    rw [← cancel_epi (H.map₂ (ρ_ (𝟙 a)).hom), ← H.map₂_comp_assoc, Iso.hom_inv_id, H.map₂_id,
      Category.id_comp, H.map₂_right_unitor]
    simp [← whiskerLeft_comp]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (H.map₂ (ρ_ (𝟙 a)).inv ≫ (H.mapComp (𝟙 a) (𝟙 a)).hom) ▷ (σ.app a ≫ τ.app a) ⊗≫
          H.map (𝟙 a) ◁ ((σ.naturality (𝟙 a)).hom ≫ σ.app a ◁ (K.mapId a).hom) ▷ τ.app a ⊗≫
          (H.mapId a).hom ▷ (σ.app a ≫ τ.app a) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ H.map (𝟙 a) ◁ ((H.mapId a).inv ≫ (H.mapId a).hom) ▷ (σ.app a ≫ τ.app a) ⊗≫
          (H.mapId a).hom ▷ (σ.app a ≫ τ.app a) ⊗≫ 𝟙 _ := by
      rw [σ.naturality_id, hr]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- The component of `rightUnitTransNatural` respects modifications. -/
theorem rightUnit_natural_component {o o' : B} {t t' : o ⟶ o'} (δ : t ⟶ t') :
    (δ ▷ 𝟙 o' ≫ t' ◁ 𝟙 (𝟙 o')) ▷ 𝟙 o' ≫
        (t' ◁ 𝟙 (𝟙 o') ≫ (ρ_ t').hom) ▷ 𝟙 o' ≫ (ρ_ t').hom ≫ (λ_ t').inv =
      ((t ◁ 𝟙 (𝟙 o') ≫ (ρ_ t).hom) ▷ 𝟙 o' ≫ (ρ_ t).hom ≫ (λ_ t).inv) ≫ 𝟙 o ◁ δ := by
  bicategory

/-- The component of `rightUnitTransNatural` at an identity. -/
theorem rightUnit_id_component (o : B) :
    ((𝟙 o ◁ 𝟙 (𝟙 o) ≫ (ρ_ (𝟙 o)).hom) ▷ 𝟙 o ≫ (ρ_ (𝟙 o)).hom ≫ (λ_ (𝟙 o)).inv) ≫
        𝟙 o ◁ 𝟙 (𝟙 o) =
      (𝟙 o ◁ 𝟙 (𝟙 o) ≫ (ρ_ (𝟙 o)).hom ≫ 𝟙 (𝟙 o)) ▷ 𝟙 o ≫
        (λ_ (𝟙 o)).hom ≫ (ρ_ (𝟙 o)).inv := by
  bicategory

/-- The component of `rightUnitTransNatural` at a composite. -/
theorem rightUnit_comp_component {o o' o'' : B} (t : o ⟶ o') (u : o' ⟶ o'') :
    (((t ≫ u) ◁ 𝟙 (𝟙 o'') ≫ (ρ_ (t ≫ u)).hom) ▷ 𝟙 o'' ≫ (ρ_ (t ≫ u)).hom ≫ (λ_ _).inv) ≫
        𝟙 o ◁ 𝟙 (t ≫ u) =
      ((𝟙 (t ≫ u) ▷ 𝟙 o'' ≫ (t ≫ u) ◁ (λ_ (𝟙 o'')).inv) ≫
          𝟙 (t ≫ u) ▷ (𝟙 o'' ≫ 𝟙 o'') ≫ (t ≫ u) ◁ 𝟙 (𝟙 o'' ≫ 𝟙 o'') ≫ (α_ _ _ _).hom ≫
            t ◁ ((α_ _ _ _).inv ≫ ((ρ_ u).hom ≫ (λ_ u).inv) ▷ 𝟙 o'' ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv) ▷ 𝟙 o'' ≫
        (α_ _ _ _).hom ≫ (t ≫ 𝟙 o') ◁
          ((u ◁ 𝟙 (𝟙 o'') ≫ (ρ_ u).hom) ▷ 𝟙 o'' ≫ (ρ_ u).hom ≫ (λ_ u).inv) ≫
        (α_ _ _ _).inv ≫
          ((t ◁ 𝟙 (𝟙 o') ≫ (ρ_ t).hom) ▷ 𝟙 o' ≫ (ρ_ t).hom ≫ (λ_ t).inv) ▷ u ≫
        (α_ _ _ _).hom := by
  bicategory

end Components

end Plain

end HigherFusion
