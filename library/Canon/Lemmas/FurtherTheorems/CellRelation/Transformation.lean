/-
Related pseudofunctors and transformations.
-/
import Canon.Lemmas.FurtherTheorems.CellRelation.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Related pseudofunctors and transformations

Let the cells of `C` be related to those of `D`.  Two pseudofunctors `B ⥤ᵖ C` and `B ⥤ᵖ D` are
related if their values and structure 2-cells are, and transformations between them if their
components and naturality 2-cells are.

## Main definitions

* `FurtherTheorems.CellRelation.Functor`: related pseudofunctors.
* `FurtherTheorems.CellRelation.Trans`: related transformations.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace FurtherTheorems.CellRelation

variable {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
  (R : CellRelation C D) {F G H : B ⥤ᵖ C} {F' G' H' : B ⥤ᵖ D}

/-- Related pseudofunctors with the same source: they send every cell to related cells, and their
structure 2-cells are related. -/
class Functor (F : B ⥤ᵖ C) (F' : B ⥤ᵖ D) : Prop where
  obj (a : B) : R.Obj (F.obj a) (F'.obj a)
  map {a b : B} (f : a ⟶ b) : R.Hom (F.map f) (F'.map f)
  map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : R.Cell (F.map₂ η) (F'.map₂ η)
  mapId (a : B) : R.Iso (F.mapId a) (F'.mapId a)
  mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) : R.Iso (F.mapComp f g) (F'.mapComp f g)

attribute [local instance] Functor.obj Functor.map Functor.map₂ Functor.mapId Functor.mapComp

instance [R.Functor F F'] : R.symm.Functor F' F where
  obj _ := inferInstance
  map _ := inferInstance
  map₂ _ := inferInstance
  mapId _ := inferInstance
  mapComp _ _ := inferInstance

instance [R.Functor F F'] {a b : B} {f g : a ⟶ b} (e : f ≅ g) :
    R.Iso (F.map₂Iso e) (F'.map₂Iso e) :=
  ⟨(Functor.map₂ e.hom).out, (Functor.map₂ e.inv).out⟩

/-- Composites of related pseudofunctors with the same pseudofunctor before them are related. -/
instance {A : Type*} [Bicategory A] (K : A ⥤ᵖ B) [R.Functor F F'] :
    R.Functor (K.comp F) (K.comp F') where
  obj a := inferInstanceAs (R.Obj (F.obj (K.obj a)) (F'.obj (K.obj a)))
  map f := inferInstanceAs (R.Hom (F.map (K.map f)) (F'.map (K.map f)))
  map₂ η := inferInstanceAs (R.Cell (F.map₂ (K.map₂ η)) (F'.map₂ (K.map₂ η)))
  mapId a := inferInstanceAs (R.Iso (F.map₂Iso (K.mapId a) ≪≫ F.mapId (K.obj a))
    (F'.map₂Iso (K.mapId a) ≪≫ F'.mapId (K.obj a)))
  mapComp f g := inferInstanceAs (R.Iso (F.map₂Iso (K.mapComp f g) ≪≫ F.mapComp (K.map f) (K.map g))
    (F'.map₂Iso (K.mapComp f g) ≪≫ F'.mapComp (K.map f) (K.map g)))

/-- Related transformations: their components and naturality 2-cells are related. -/
class Trans (θ : F ⟶ G) (θ' : F' ⟶ G') : Prop where
  app (a : B) : R.Hom (θ.app a) (θ'.app a)
  naturality {a b : B} (f : a ⟶ b) : R.Iso (θ.naturality f) (θ'.naturality f)

attribute [local instance] Trans.app Trans.naturality

instance {θ : F ⟶ G} {θ' : F' ⟶ G'} [R.Trans θ θ'] : R.symm.Trans θ' θ where
  app _ := inferInstance
  naturality _ := inferInstance

instance [R.Functor F F'] : R.Trans (𝟙 F) (𝟙 F') where
  app a := inferInstanceAs (R.Hom (𝟙 (F.obj a)) (𝟙 (F'.obj a)))
  naturality f := inferInstanceAs (R.Iso (ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm)
    (ρ_ (F'.map f) ≪≫ (λ_ (F'.map f)).symm))

instance [R.Functor F F'] [R.Functor G G'] [R.Functor H H'] {θ : F ⟶ G} {κ : G ⟶ H} {θ' : F' ⟶ G'}
    {κ' : G' ⟶ H'} [R.Trans θ θ'] [R.Trans κ κ'] : R.Trans (θ ≫ κ) (θ' ≫ κ') where
  app a := inferInstanceAs (R.Hom (θ.app a ≫ κ.app a) (θ'.app a ≫ κ'.app a))
  naturality {a b} f := inferInstanceAs (R.Iso
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality f) (κ.app b) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (θ.app a) (κ.naturality f) ≪≫ (α_ _ _ _).symm)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ'.naturality f) (κ'.app b) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (θ'.app a) (κ'.naturality f) ≪≫ (α_ _ _ _).symm))

end FurtherTheorems.CellRelation
