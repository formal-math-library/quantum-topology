import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Functoriality of whiskering of strong transformations

Whiskering of strong transformations by a pseudofunctor, on either side, respects identities
and composites up to invertible modifications, and the two orders of horizontally composing
two strong transformations agree up to an invertible modification.

## Main definitions

* `HigherFusion.preWhiskerId`, `HigherFusion.preWhiskerComp`: the comparisons for `σ ↦ σF`.
* `HigherFusion.postWhiskerId`, `HigherFusion.postWhiskerComp`: the comparisons for `σ ↦ Hσ`.
* `HigherFusion.interchange`: `Gσ ≫ τF' ≅ τF ≫ G'σ`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

open Pseudofunctor.StrongTrans (isoMk preWhisker postWhisker)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Restriction `σF` of a transformation along `F`, as a morphism of pseudofunctors. -/
abbrev preHom (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') : F.comp G ⟶ F.comp G' :=
  preWhisker F σ

/-- Image `Hσ` of a transformation under `H`, as a morphism of pseudofunctors. -/
abbrev postHom {G G' : A ⥤ᵖ B} (σ : G ⟶ G') (H : B ⥤ᵖ C) : G.comp H ⟶ G'.comp H :=
  postWhisker σ H

theorem comp_map (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b : A} (f : a ⟶ b) :
    (F.comp G).map f = G.map (F.map f) := rfl

theorem comp_map₂ (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (F.comp G).map₂ η = G.map₂ (F.map₂ η) := rfl

theorem comp_mapId_hom (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) (a : A) :
    ((F.comp G).mapId a).hom = G.map₂ (F.mapId a).hom ≫ (G.mapId (F.obj a)).hom := rfl

theorem comp_mapComp_hom (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.comp G).mapComp f g).hom =
      G.map₂ (F.mapComp f g).hom ≫ (G.mapComp (F.map f) (F.map g)).hom := rfl

@[simp] theorem preWhisker_app (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (a : A) :
    (preWhisker F σ).app a = σ.app (F.obj a) := rfl

@[simp] theorem preWhisker_naturality (F : A ⥤ᵖ B) {G G' : B ⥤ᵖ C} (σ : G ⟶ G') {a b : A}
    (f : a ⟶ b) : (preWhisker F σ).naturality f = σ.naturality (F.map f) := rfl

@[simp] theorem postWhisker_app {G G' : A ⥤ᵖ B} (σ : G ⟶ G') (H : B ⥤ᵖ C) (a : A) :
    (postWhisker σ H).app a = H.map (σ.app a) := rfl

@[simp] theorem postWhisker_naturality {G G' : A ⥤ᵖ B} (σ : G ⟶ G') (H : B ⥤ᵖ C) {a b : A}
    (f : a ⟶ b) : (postWhisker σ H).naturality f =
      (H.mapComp _ _).symm ≪≫ H.map₂Iso (σ.naturality f) ≪≫ H.mapComp _ _ := rfl

/-- The image of an inverse associator, between composition constraints. -/
theorem mapComp_inv_associator_inv_mapComp (H : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    (H.mapComp f (g ≫ h)).inv ≫ H.map₂ (α_ f g h).inv ≫ (H.mapComp (f ≫ g) h).hom =
      H.map f ◁ (H.mapComp g h).hom ≫ (α_ _ _ _).inv ≫ (H.mapComp f g).inv ▷ H.map h := by
  rw [← cancel_epi (H.mapComp f (g ≫ h)).hom, Iso.hom_inv_id_assoc,
    H.mapComp_assoc_right_hom_assoc]
  simp

/-- The image of an inverse associator, followed by composition constraints. -/
theorem associator_inv_mapComp_whiskerRight (H : B ⥤ᵖ C) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) :
    H.map₂ (α_ f g h).inv ≫ (H.mapComp (f ≫ g) h).hom ≫ (H.mapComp f g).hom ▷ H.map h =
      (H.mapComp f (g ≫ h)).hom ≫ H.map f ◁ (H.mapComp g h).hom ≫ (α_ _ _ _).inv := by
  rw [H.mapComp_assoc_right_hom_assoc]
  simp

/-- The naturality squares at two composable 1-cells, pasted, give that at the composite. -/
theorem paste_naturality {G G' : B ⥤ᵖ C} (τ : G ⟶ G') {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    G.map f ◁ (τ.naturality g).hom ≫ (α_ _ _ _).inv ≫ (τ.naturality f).hom ▷ G'.map g ≫
        (α_ _ _ _).hom ≫ τ.app a ◁ (G'.mapComp f g).inv =
      (α_ _ _ _).inv ≫ (G.mapComp f g).inv ▷ τ.app c ≫ (τ.naturality (f ≫ g)).hom := by
  rw [← cancel_mono (τ.app a ◁ (G'.mapComp f g).hom)]
  simp

/-- The naturality square at a composite, in terms of those at the factors. -/
theorem naturality_comp_associator_inv {G G' : B ⥤ᵖ C} (τ : G ⟶ G') {a b c : B} (f : a ⟶ b)
    (g : b ⟶ c) :
    (τ.naturality (f ≫ g)).hom ≫ τ.app a ◁ (G'.mapComp f g).hom ≫ (α_ _ _ _).inv =
      (G.mapComp f g).hom ▷ τ.app c ≫ (α_ _ _ _).hom ≫ G.map f ◁ (τ.naturality g).hom ≫
        (α_ _ _ _).inv ≫ (τ.naturality f).hom ▷ G'.map g := by
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the identity transformation of `G` along `F` gives the identity of `FG`. -/
def preWhiskerId (F : A ⥤ᵖ B) (G : B ⥤ᵖ C) :
    (preHom F (𝟙 G)) ≅ 𝟙 (F.comp G) :=
  isoMk (fun a => Iso.refl (𝟙 (G.obj (F.obj a)))) fun f => by
    change G.map (F.map f) ◁ 𝟙 (𝟙 _) ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ 𝟙 (𝟙 _) ▷ G.map (F.map f)
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along `F` respects composites of transformations. -/
def preWhiskerComp (F : A ⥤ᵖ B) {G G' G'' : B ⥤ᵖ C} (σ : G ⟶ G') (τ : G' ⟶ G'') :
    (preHom F (σ ≫ τ)) ≅ preHom F σ ≫ preHom F τ :=
  isoMk (fun a => Iso.refl (σ.app (F.obj a) ≫ τ.app (F.obj a))) fun f => by
    dsimp +instances [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The image of the identity transformation of `F` under `H` is the identity of `FH`. -/
def postWhiskerId (F : A ⥤ᵖ B) (H : B ⥤ᵖ C) :
    (postHom (𝟙 F) H) ≅ 𝟙 (F.comp H) :=
  isoMk (fun a => H.mapId (F.obj a)) fun {a b} f => by
    change H.map (F.map f) ◁ (H.mapId _).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((H.mapComp (F.map f) (𝟙 (F.obj b))).inv ≫ H.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ _).inv) ≫
      (H.mapComp (𝟙 (F.obj a)) (F.map f)).hom) ≫ (H.mapId _).hom ▷ H.map (F.map f)
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_right_unitor, Category.assoc,
      Iso.inv_hom_id_assoc]
    simp only [Pseudofunctor.whiskerRight_mapId_hom, Iso.hom_inv_id_assoc,
      ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The image under `H` respects composites of transformations. -/
def postWhiskerComp {F F' F'' : A ⥤ᵖ B} (σ : F ⟶ F') (τ : F' ⟶ F'') (H : B ⥤ᵖ C) :
    (postHom (σ ≫ τ) H) ≅ postHom σ H ≫ postHom τ H :=
  isoMk (fun a => H.mapComp (σ.app a) (τ.app a)) fun f => by
    dsimp +instances [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]
    simp
    rw [associator_inv_mapComp_whiskerRight, Iso.inv_hom_id_assoc,
      reassoc_of% mapComp_inv_associator_inv_mapComp]

set_option backward.isDefEq.respectTransparency false in
/-- The two horizontal composites of `σ` and `τ` are isomorphic, by the naturality of `τ` at the
components of `σ`. -/
def interchange {F F' : A ⥤ᵖ B} {G G' : B ⥤ᵖ C} (σ : F ⟶ F') (τ : G ⟶ G') :
    (postHom σ G ≫ preHom F' τ) ≅
      preHom F τ ≫ postHom σ G' :=
  isoMk (fun a => τ.naturality (σ.app a)) fun f => by
    dsimp +instances [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Prefunctor.comp]
    simp
    erw [reassoc_of% paste_naturality τ (F.map f) (σ.app _),
      ← naturality_comp_associator_inv τ (σ.app _) (F'.map f), τ.naturality_naturality_assoc
      (σ.naturality f).hom]

end HigherFusion
