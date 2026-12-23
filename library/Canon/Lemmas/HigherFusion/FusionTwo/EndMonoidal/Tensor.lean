import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Composition of pseudofunctors as a pseudofunctor of two variables

For bicategories `A`, `B`, `C`, the composite of pseudofunctors, the horizontal composite of
strong transformations and that of modifications form a pseudofunctor
`(A ⥤ᵖ B) × (B ⥤ᵖ C) ⥤ᵖ (A ⥤ᵖ C)`.

## Main definitions

* `HigherFusion.hcompHom₂`: the horizontal composite of two modifications.
* `HigherFusion.hcompId`, `HigherFusion.hcompComp`: the unit and composition constraints.
* `HigherFusion.compBifunctor`: composition as a pseudofunctor.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion

open Pseudofunctor.StrongTrans (isoMk)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {F F' F'' : A ⥤ᵖ B} {G G' G'' : B ⥤ᵖ C}

/-- The horizontal composite `Gσ ≫ τF'` of transformations, as a composite in the bicategory of
pseudofunctors. -/
abbrev hcompHom (σ : F ⟶ F') (τ : G ⟶ G') : F.comp G ⟶ F'.comp G' :=
  postHom σ G ≫ preHom F' τ

/-- The image of a modification under restriction along `F`. -/
def preHom₂ (F : A ⥤ᵖ B) {τ τ' : G ⟶ G'} (Δ : τ ⟶ τ') : preHom F τ ⟶ preHom F τ' where
  as := Pseudofunctor.StrongTrans.Modification.preWhisker F Δ.as

/-- The image of a modification under `H`. -/
def postHom₂ {σ σ' : F ⟶ F'} (Γ : σ ⟶ σ') (H : B ⥤ᵖ C) : postHom σ H ⟶ postHom σ' H where
  as := Pseudofunctor.StrongTrans.Modification.postWhisker Γ.as H

/-- The horizontal composite of two modifications. -/
def hcompHom₂ {σ σ' : F ⟶ F'} {τ τ' : G ⟶ G'} (Γ : σ ⟶ σ') (Δ : τ ⟶ τ') :
    hcompHom σ τ ⟶ hcompHom σ' τ' :=
  postHom₂ Γ G ▷ preHom F' τ ≫ postHom σ' G ◁ preHom₂ F' Δ

/-- The component of the horizontal composite of two modifications. -/
theorem hcompHom₂_app {σ σ' : F ⟶ F'} {τ τ' : G ⟶ G'} (Γ : σ ⟶ σ') (Δ : τ ⟶ τ') (a : A) :
    (hcompHom₂ Γ Δ).as.app a =
      G.map₂ (Γ.as.app a) ▷ τ.app (F'.obj a) ≫ G.map (σ'.app a) ◁ Δ.as.app (F'.obj a) :=
  rfl

/-- The horizontal composite of identity transformations is the identity. -/
def hcompId (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) : hcompHom (𝟙 F) (𝟙 G) ≅ 𝟙 (F.comp G) :=
  whiskerLeftIso _ (preWhiskerId F G) ≪≫ ρ_ _ ≪≫ postWhiskerId F G

/-- The component of the unit constraint. -/
theorem hcompId_hom_app (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    (hcompId F G).hom.as.app a =
      (ρ_ (G.map (𝟙 (F.obj a)))).hom ≫ (G.mapId (F.obj a)).hom := by
  change G.map (𝟙 (F.obj a)) ◁ 𝟙 (𝟙 _) ≫ (ρ_ _).hom ≫ (G.mapId _).hom = _
  simp

/-- The horizontal composite respects composites, by the interchange. -/
def hcompComp (σ : F ⟶ F') (σ' : F' ⟶ F'') (τ : G ⟶ G') (τ' : G' ⟶ G'') :
    hcompHom (σ ≫ σ') (τ ≫ τ') ≅ hcompHom σ τ ≫ hcompHom σ' τ' :=
  whiskerRightIso (postWhiskerComp σ σ' G) _ ≪≫ whiskerLeftIso _ (preWhiskerComp F'' τ τ') ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (postHom σ G) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (interchange σ' τ) (preHom F'' τ') ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The component of the composition constraint. -/
theorem hcompComp_hom_app (σ : F ⟶ F') (σ' : F' ⟶ F'') (τ : G ⟶ G') (τ' : G' ⟶ G'') (a : A) :
    (hcompComp σ σ' τ τ').hom.as.app a =
      (G.mapComp (σ.app a) (σ'.app a)).hom ▷ (τ.app (F''.obj a) ≫ τ'.app (F''.obj a)) ≫
        (α_ _ _ _).hom ≫
        G.map (σ.app a) ◁ ((α_ _ _ _).inv ≫
          (τ.naturality (σ'.app a)).hom ▷ τ'.app (F''.obj a) ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv := by
  change (G.mapComp (σ.app a) (σ'.app a)).hom ▷ (τ.app (F''.obj a) ≫ τ'.app (F''.obj a)) ≫
    (G.map (σ.app a) ≫ G.map (σ'.app a)) ◁ 𝟙 (τ.app (F''.obj a) ≫ τ'.app (F''.obj a)) ≫
      (α_ _ _ _).hom ≫ G.map (σ.app a) ◁ ((α_ _ _ _).inv ≫
        (τ.naturality (σ'.app a)).hom ▷ τ'.app (F''.obj a) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv = _
  bicategory

section Components

variable {b c d e : B} (τ τ₀ : G ⟶ G')

theorem comp_whiskerLeft_component {τ₁ τ₂ : G'.obj d ⟶ G''.obj d} (x : b ⟶ c) {y y' : c ⟶ d}
    (γ : y ⟶ y') (δ : τ₁ ⟶ τ₂) :
    (G.map₂ (x ◁ γ) ▷ (τ.app d ≫ τ₁) ≫ G.map (x ≫ y') ◁ τ.app d ◁ δ) ≫
      (G.mapComp x y').hom ▷ (τ.app d ≫ τ₂) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality y').hom ▷ τ₂ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv =
    ((G.mapComp x y).hom ▷ (τ.app d ≫ τ₁) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality y).hom ▷ τ₁ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
      (G.map x ≫ τ.app c) ◁ (G'.map₂ γ ▷ τ₁ ≫ G'.map y' ◁ δ) := by
  rw [G.map₂_whisker_left]
  calc _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ τ₁) ⊗≫
          G.map x ◁ G.map₂ γ ▷ (τ.app d ≫ τ₁) ⊗≫
          (((G.mapComp x y').inv ▷ (τ.app d ≫ τ₁) ≫ G.map (x ≫ y') ◁ τ.app d ◁ δ) ≫
            (G.mapComp x y').hom ▷ (τ.app d ≫ τ₂)) ⊗≫
          G.map x ◁ (τ.naturality y').hom ▷ τ₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ τ₁) ⊗≫
          G.map x ◁ G.map₂ γ ▷ (τ.app d ≫ τ₁) ⊗≫
          G.map x ◁ (((G.map y' ≫ τ.app d) ◁ δ) ≫ (τ.naturality y').hom ▷ τ₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (G.mapComp x y').inv, Category.assoc, inv_hom_whiskerRight,
          Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ τ₁) ⊗≫
          G.map x ◁ (G.map₂ γ ▷ τ.app d ≫ (τ.naturality y').hom) ▷ τ₁ ⊗≫
          G.map x ◁ τ.app c ◁ G'.map y' ◁ δ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (τ.naturality y').hom]
        bicategory
    _ = _ := by
        rw [τ.naturality_naturality]
        bicategory

theorem comp_whiskerRight_component {t : G'.obj d ⟶ G''.obj d} {x x' : b ⟶ c}
    (γ : x ⟶ x') (y : c ⟶ d) (Δ : τ ⟶ τ₀) :
    (G.map₂ (γ ▷ y) ▷ (τ.app d ≫ t) ≫ G.map (x' ≫ y) ◁ Δ.as.app d ▷ t) ≫
      (G.mapComp x' y).hom ▷ (τ₀.app d ≫ t) ≫ (α_ _ _ _).hom ≫
        G.map x' ◁ ((α_ _ _ _).inv ≫ (τ₀.naturality y).hom ▷ t ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv =
    ((G.mapComp x y).hom ▷ (τ.app d ≫ t) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality y).hom ▷ t ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
      (G.map₂ γ ▷ τ.app c ≫ G.map x' ◁ Δ.as.app c) ▷ (G'.map y ≫ t) := by
  rw [G.map₂_whisker_right]
  calc _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ t) ⊗≫
          G.map₂ γ ▷ (G.map y ≫ τ.app d ≫ t) ⊗≫
          (((G.mapComp x' y).inv ▷ τ.app d ≫ G.map (x' ≫ y) ◁ Δ.as.app d) ≫
            (G.mapComp x' y).hom ▷ τ₀.app d) ▷ t ⊗≫
          G.map x' ◁ (τ₀.naturality y).hom ▷ t ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ t) ⊗≫
          G.map₂ γ ▷ (G.map y ≫ τ.app d ≫ t) ⊗≫
          G.map x' ◁ (G.map y ◁ Δ.as.app d ≫ (τ₀.naturality y).hom) ▷ t ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (G.mapComp x' y).inv, Category.assoc, inv_hom_whiskerRight,
          Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp x y).hom ▷ (τ.app d ≫ t) ⊗≫
          (G.map₂ γ ▷ (G.map y ≫ τ.app d) ≫ G.map x' ◁ (τ.naturality y).hom) ▷ t ⊗≫
          G.map x' ◁ Δ.as.app c ▷ (G'.map y ≫ t) ⊗≫ 𝟙 _ := by
        rw [Δ.as.naturality]
        bicategory
    _ = _ := by
        rw [← whisker_exchange (G.map₂ γ)]
        bicategory

theorem comp_leftUnitor_component (x : b ⟶ c) (t : G.obj c ⟶ G'.obj c) :
    G.map₂ (λ_ x).hom ▷ (𝟙 _ ≫ t) ≫ G.map x ◁ (λ_ t).hom =
    ((G.mapComp (𝟙 b) x).hom ▷ (𝟙 _ ≫ t) ≫ (α_ _ _ _).hom ≫
        G.map (𝟙 b) ◁ ((α_ _ _ _).inv ≫ ((ρ_ (G.map x)).hom ≫ (λ_ (G.map x)).inv) ▷ t ≫
          (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
      ((ρ_ (G.map (𝟙 b))).hom ≫ (G.mapId b).hom) ▷ (G.map x ≫ t) ≫ (λ_ _).hom := by
  rw [G.map₂_left_unitor]
  bicategory

theorem comp_rightUnitor_component (x : b ⟶ c) :
    G.map₂ (ρ_ x).hom ▷ (τ.app c ≫ 𝟙 _) ≫ G.map x ◁ (ρ_ (τ.app c)).hom =
    ((G.mapComp x (𝟙 c)).hom ▷ (τ.app c ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality (𝟙 c)).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ≫
      (G.map x ≫ τ.app c) ◁ ((ρ_ (G'.map (𝟙 c))).hom ≫ (G'.mapId c).hom) ≫ (ρ_ _).hom := by
  rw [G.map₂_right_unitor]
  calc _ = 𝟙 _ ⊗≫ (G.mapComp x (𝟙 c)).hom ▷ τ.app c ⊗≫
          G.map x ◁ ((G.mapId c).hom ▷ τ.app c ≫ (λ_ _).hom ≫ (ρ_ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp x (𝟙 c)).hom ▷ τ.app c ⊗≫
          G.map x ◁ ((τ.naturality (𝟙 c)).hom ≫ τ.app c ◁ (G'.mapId c).hom) ⊗≫ 𝟙 _ := by
        rw [τ.naturality_id]
    _ = _ := by bicategory

theorem comp_associator_component {G₃ : B ⥤ᵖ C} (τ' : G' ⟶ G'')
    (t : G''.obj e ⟶ G₃.obj e) (x : b ⟶ c) (y : c ⟶ d) (z : d ⟶ e) :
    (G.map₂ (α_ x y z).hom ▷ ((τ.app e ≫ τ'.app e) ≫ t) ≫
        G.map (x ≫ y ≫ z) ◁ (α_ (τ.app e) (τ'.app e) t).hom) ≫
      ((G.mapComp x (y ≫ z)).hom ▷ (τ.app e ≫ τ'.app e ≫ t) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality (y ≫ z)).hom ▷ (τ'.app e ≫ t) ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      (G.map x ≫ τ.app c) ◁ ((G'.mapComp y z).hom ▷ (τ'.app e ≫ t) ≫ (α_ _ _ _).hom ≫
        G'.map y ◁ ((α_ _ _ _).inv ≫ (τ'.naturality z).hom ▷ t ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) =
    ((G.mapComp (x ≫ y) z).hom ▷ ((τ.app e ≫ τ'.app e) ≫ t) ≫ (α_ _ _ _).hom ≫
        G.map (x ≫ y) ◁ ((α_ _ _ _).inv ≫ ((α_ _ _ _).inv ≫ (τ.naturality z).hom ▷ τ'.app e ≫
          (α_ _ _ _).hom ≫ τ.app d ◁ (τ'.naturality z).hom ≫ (α_ _ _ _).inv) ▷ t ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      ((G.mapComp x y).hom ▷ (τ.app d ≫ τ'.app d) ≫ (α_ _ _ _).hom ≫
        G.map x ◁ ((α_ _ _ _).inv ≫ (τ.naturality y).hom ▷ τ'.app d ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv) ▷ (G''.map z ≫ t) ≫ (α_ _ _ _).hom := by
  calc _ = 𝟙 _ ⊗≫ ((G.map₂ (α_ x y z).hom ▷ ((τ.app e ≫ τ'.app e) ≫ t) ≫
            G.map (x ≫ y ≫ z) ◁ (α_ (τ.app e) (τ'.app e) t).hom) ≫
          (G.mapComp x (y ≫ z)).hom ▷ (τ.app e ≫ τ'.app e ≫ t)) ⊗≫
          G.map x ◁ ((τ.naturality (y ≫ z)).hom ≫ τ.app c ◁ (G'.mapComp y z).hom) ▷
            (τ'.app e ≫ t) ⊗≫
          G.map x ◁ τ.app c ◁ G'.map y ◁ (τ'.naturality z).hom ▷ t ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.map₂ (α_ x y z).hom ≫ (G.mapComp x (y ≫ z)).hom ≫
            G.map x ◁ (G.mapComp y z).hom) ▷ (τ.app e ≫ τ'.app e ≫ t) ⊗≫
          G.map x ◁ G.map y ◁ (τ.naturality z).hom ▷ (τ'.app e ≫ t) ⊗≫
          G.map x ◁ ((τ.naturality y).hom ▷ (G'.map z ≫ τ'.app e) ≫
            (τ.app c ≫ G'.map y) ◁ (τ'.naturality z).hom) ▷ t ⊗≫ 𝟙 _ := by
        rw [τ.naturality_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp (x ≫ y) z).hom ▷ (τ.app e ≫ τ'.app e ≫ t) ⊗≫
          ((G.mapComp x y).hom ▷ (G.map z ≫ τ.app e) ≫
            (G.map x ≫ G.map y) ◁ (τ.naturality z).hom) ▷ (τ'.app e ≫ t) ⊗≫
          G.map x ◁ G.map y ◁ τ.app d ◁ (τ'.naturality z).hom ▷ t ⊗≫
          G.map x ◁ (τ.naturality y).hom ▷ (τ'.app d ≫ G''.map z ≫ t) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (τ.naturality y).hom, G.map₂_associator]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (G.mapComp (x ≫ y) z).hom ▷ (τ.app e ≫ τ'.app e ≫ t) ⊗≫
          G.map (x ≫ y) ◁ (τ.naturality z).hom ▷ (τ'.app e ≫ t) ⊗≫
          ((G.mapComp x y).hom ▷ (τ.app d ≫ G'.map z ≫ τ'.app e) ≫
            (G.map x ≫ G.map y) ◁ τ.app d ◁ (τ'.naturality z).hom) ▷ t ⊗≫
          G.map x ◁ (τ.naturality y).hom ▷ (τ'.app d ≫ G''.map z ≫ t) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (G.mapComp x y).hom (τ.naturality z).hom]
        bicategory
    _ = _ := by
        rw [← whisker_exchange (G.mapComp x y).hom]
        bicategory

end Components

theorem hcompHom₂_id (σ : F ⟶ F') (τ : G ⟶ G') : hcompHom₂ (𝟙 σ) (𝟙 τ) = 𝟙 _ := by
  ext a
  change G.map₂ (𝟙 (σ.app a)) ▷ τ.app (F'.obj a) ≫ G.map (σ.app a) ◁ 𝟙 (τ.app (F'.obj a)) = 𝟙 _
  simp

theorem hcompHom₂_comp {σ σ' σ'' : F ⟶ F'} {τ τ' τ'' : G ⟶ G'} (Γ : σ ⟶ σ') (Γ' : σ' ⟶ σ'')
    (Δ : τ ⟶ τ') (Δ' : τ' ⟶ τ'') :
    hcompHom₂ (Γ ≫ Γ') (Δ ≫ Δ') = hcompHom₂ Γ Δ ≫ hcompHom₂ Γ' Δ' := by
  ext a
  change G.map₂ (Γ.as.app a ≫ Γ'.as.app a) ▷ τ.app (F'.obj a) ≫
      G.map (σ''.app a) ◁ (Δ.as.app (F'.obj a) ≫ Δ'.as.app (F'.obj a)) =
    (G.map₂ (Γ.as.app a) ▷ τ.app (F'.obj a) ≫ G.map (σ'.app a) ◁ Δ.as.app (F'.obj a)) ≫
      G.map₂ (Γ'.as.app a) ▷ τ'.app (F'.obj a) ≫ G.map (σ''.app a) ◁ Δ'.as.app (F'.obj a)
  simp [whisker_exchange_assoc]

theorem hcompHom₂_whisker_left (σ : F ⟶ F') (τ : G ⟶ G') {σ₁ σ₂ : F' ⟶ F''} {τ₁ τ₂ : G' ⟶ G''}
    (Γ : σ₁ ⟶ σ₂) (Δ : τ₁ ⟶ τ₂) :
    hcompHom₂ (σ ◁ Γ) (τ ◁ Δ) ≫ (hcompComp σ σ₂ τ τ₂).hom =
      (hcompComp σ σ₁ τ τ₁).hom ≫ hcompHom σ τ ◁ hcompHom₂ Γ Δ := by
  ext a
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  exact comp_whiskerLeft_component τ (σ.app a) (Γ.as.app a) (Δ.as.app (F''.obj a))

theorem hcompHom₂_whisker_right {σ₁ σ₂ : F ⟶ F'} {τ₁ τ₂ : G ⟶ G'} (Γ : σ₁ ⟶ σ₂) (Δ : τ₁ ⟶ τ₂)
    (σ : F' ⟶ F'') (τ : G' ⟶ G'') :
    hcompHom₂ (Γ ▷ σ) (Δ ▷ τ) ≫ (hcompComp σ₂ σ τ₂ τ).hom =
      (hcompComp σ₁ σ τ₁ τ).hom ≫ hcompHom₂ Γ Δ ▷ hcompHom σ τ := by
  ext a
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app]
  exact comp_whiskerRight_component τ₁ τ₂ (Γ.as.app a) (σ.app a) Δ

theorem hcompHom₂_leftUnitor (σ : F ⟶ F') (τ : G ⟶ G') :
    hcompHom₂ (λ_ σ).hom (λ_ τ).hom =
      (hcompComp (𝟙 F) σ (𝟙 G) τ).hom ≫ (hcompId F G).hom ▷ hcompHom σ τ ≫ (λ_ _).hom := by
  ext a
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app, hcompId_hom_app,
    Pseudofunctor.StrongTrans.leftUnitor_hom_as_app]
  exact comp_leftUnitor_component (σ.app a) (τ.app (F'.obj a))

theorem hcompHom₂_rightUnitor (σ : F ⟶ F') (τ : G ⟶ G') :
    hcompHom₂ (ρ_ σ).hom (ρ_ τ).hom =
      (hcompComp σ (𝟙 F') τ (𝟙 G')).hom ≫ hcompHom σ τ ◁ (hcompId F' G').hom ≫ (ρ_ _).hom := by
  ext a
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, hcompId_hom_app,
    Pseudofunctor.StrongTrans.rightUnitor_hom_as_app]
  exact comp_rightUnitor_component τ (σ.app a)

theorem hcompHom₂_associator {F₃ : A ⥤ᵖ B} {G₃ : B ⥤ᵖ C} (σ : F ⟶ F') (σ' : F' ⟶ F'')
    (σ'' : F'' ⟶ F₃) (τ : G ⟶ G') (τ' : G' ⟶ G'') (τ'' : G'' ⟶ G₃) :
    hcompHom₂ (α_ σ σ' σ'').hom (α_ τ τ' τ'').hom ≫ (hcompComp σ (σ' ≫ σ'') τ (τ' ≫ τ'')).hom ≫
        hcompHom σ τ ◁ (hcompComp σ' σ'' τ' τ'').hom =
      (hcompComp (σ ≫ σ') σ'' (τ ≫ τ') τ'').hom ≫
        (hcompComp σ σ' τ τ').hom ▷ hcompHom σ'' τ'' ≫ (α_ _ _ _).hom := by
  ext a
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, hcompComp_hom_app, hcompHom₂_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app]
  exact comp_associator_component τ τ' (τ''.app (F₃.obj a)) (σ.app a) (σ'.app a) (σ''.app a)

variable (A B C) in
/-- Composition of pseudofunctors, as a pseudofunctor of two variables. -/
def compBifunctor : (A ⥤ᵖ B) × (B ⥤ᵖ C) ⥤ᵖ (A ⥤ᵖ C) where
  obj X := X.1.comp X.2
  map f := hcompHom f.1 f.2
  map₂ η := hcompHom₂ η.1 η.2
  map₂_id f := hcompHom₂_id f.1 f.2
  map₂_comp η θ := hcompHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := hcompId X.1 X.2
  mapComp f g := hcompComp f.1 g.1 f.2 g.2
  map₂_whisker_left f _ _ η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom₂_whisker_left f.1 f.2 η.1 η.2
  map₂_whisker_right η h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom₂_whisker_right η.1 η.2 h.1 h.2
  map₂_associator f g h := by
    have h := hcompHom₂_associator f.1 g.1 h.1 f.2 g.2 h.2
    simp only [← Category.assoc] at h ⊢
    rw [Iso.eq_comp_inv, ← cancel_mono (hcompHom f.1 f.2 ◁ (hcompComp g.1 _ g.2 _).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h ⊢
    exact h
  map₂_left_unitor f := hcompHom₂_leftUnitor f.1 f.2
  map₂_right_unitor f := hcompHom₂_rightUnitor f.1 f.2

end HigherFusion
