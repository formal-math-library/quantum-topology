import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Whisker

/-!
# Units of the composition of pseudofunctors

The composites of a pseudofunctor with identities are joined to it, in either direction, by strong
transformations with identity components.

## Main definitions

* `HigherFusion.leftUnitTrans`, `HigherFusion.leftUnitTransInv`, `HigherFusion.rightUnitTrans`,
  `HigherFusion.rightUnitTransInv`: the transformations with identity components.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (F : A ⥤ᵖ B)

/-- Transformations with identity components respect unit constraints. -/
theorem identityComponents_id (a : A) :
    ((ρ_ (F.map (𝟙 a))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapId a).hom =
      (F.mapId a).hom ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  bicategory

/-- Transformations with identity components respect composition constraints. -/
theorem identityComponents_comp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((ρ_ (F.map (f ≫ g))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapComp f g).hom =
      (F.mapComp f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (F.map g)).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (F.map f)).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom := by
  bicategory

/-- The identity before `F` does not change the unit constraint. -/
theorem id_comp_mapId_hom (a : A) :
    (((Pseudofunctor.id A).comp F).mapId a).hom = (F.mapId a).hom := by
  change F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom = _
  simp

/-- The identity before `F` does not change the composition constraint. -/
theorem id_comp_mapComp_hom {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (((Pseudofunctor.id A).comp F).mapComp f g).hom = (F.mapComp f g).hom := by
  change F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = _
  simp

/-- The identity after `F` does not change the unit constraint. -/
theorem comp_id_mapId_hom (a : A) :
    ((F.comp (Pseudofunctor.id B)).mapId a).hom = (F.mapId a).hom := by
  change (F.mapId a).hom ≫ 𝟙 _ = _
  simp

/-- The identity after `F` does not change the composition constraint. -/
theorem comp_id_mapComp_hom {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp (Pseudofunctor.id B)).mapComp f g).hom = (F.mapComp f g).hom := by
  change (F.mapComp f g).hom ≫ 𝟙 _ = _
  simp

/-- The transformation `(1)F ⟶ F` with identity components. -/
def leftUnitTrans : (Pseudofunctor.id A).comp F ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    change F.map₂ η ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.map₂ η
    simp
  naturality_id a := by rw [id_comp_mapId_hom]; exact identityComponents_id F a
  naturality_comp f g := by rw [id_comp_mapComp_hom]; exact identityComponents_comp F f g

/-- The transformation `F ⟶ (1)F` with identity components. -/
def leftUnitTransInv : F ⟶ (Pseudofunctor.id A).comp F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ _).symm
  naturality_naturality {a b f g} η := by
    change F.map₂ η ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.map₂ η
    simp
  naturality_id a := by
    rw [id_comp_mapId_hom]
    change ((ρ_ (F.map (𝟙 a))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapId a).hom =
      (F.mapId a).hom ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    bicategory
  naturality_comp {a b c} f g := by
    rw [id_comp_mapComp_hom]
    change ((ρ_ (F.map (f ≫ g))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapComp f g).hom =
      (F.mapComp f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (F.map g)).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (F.map f)).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    bicategory

/-- The transformation `F(1) ⟶ F` with identity components. -/
def rightUnitTrans : F.comp (Pseudofunctor.id B) ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    change F.map₂ η ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.map₂ η
    simp
  naturality_id a := by rw [comp_id_mapId_hom]; exact identityComponents_id F a
  naturality_comp f g := by rw [comp_id_mapComp_hom]; exact identityComponents_comp F f g

/-- The transformation `F ⟶ F(1)` with identity components. -/
def rightUnitTransInv : F ⟶ F.comp (Pseudofunctor.id B) where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ _).symm
  naturality_naturality {a b f g} η := by
    change F.map₂ η ▷ 𝟙 _ ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ F.map₂ η
    simp
  naturality_id a := by
    rw [comp_id_mapId_hom]
    change ((ρ_ (F.map (𝟙 a))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapId a).hom =
      (F.mapId a).hom ▷ 𝟙 _ ≫ (λ_ _).hom ≫ (ρ_ _).inv
    bicategory
  naturality_comp {a b c} f g := by
    rw [comp_id_mapComp_hom]
    change ((ρ_ (F.map (f ≫ g))).hom ≫ (λ_ _).inv) ≫ 𝟙 _ ◁ (F.mapComp f g).hom =
      (F.mapComp f g).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((ρ_ (F.map g)).hom ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ (F.map f)).hom ≫ (λ_ _).inv) ▷ _ ≫ (α_ _ _ _).hom
    bicategory

end HigherFusion
