import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.Group.PUnit
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# The trivial module 2-category on a bicategory

The monoidal 2-category with one object, one 1-morphism and one 2-morphism acts on every
bicategory by the projection.

* `HigherFusion.trivialAction M`: this module structure.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable (M : Type u) [Bicategory.{w, v} M]

/-- The projection onto the bicategory acted on. -/
@[implicit_reducible]
def trivialAct : LocallyDiscrete (Discrete PUnit.{1}) × M ⥤ᵖ M where
  obj X := X.2
  map f := f.2
  map₂ η := η.2
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _

/-- The trivial action on a bicategory, with identity associativity and unit 1-morphisms. -/
@[implicit_reducible]
def trivialData : ActionData
    (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) M where
  act := trivialAct M
  assoc := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f :=
      { app := fun p => 𝟙 p.2
        naturality := fun f => ρ_ f.2 ≪≫ (λ_ f.2).symm
        naturality_naturality := fun {_ _ f g} η => by
          change η.2 ▷ _ ≫ (ρ_ g.2 ≪≫ (λ_ g.2).symm).hom =
            (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ≫ _ ◁ η.2
          simp
        naturality_id := fun a => by
          change (ρ_ (𝟙 a.2) ≪≫ (λ_ (𝟙 a.2)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
            (𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (λ_ (𝟙 a.2)).hom ≫ (ρ_ (𝟙 a.2)).inv
          simp
        naturality_comp := fun {a b c} f g => by
          change (ρ_ (f.2 ≫ g.2) ≪≫ (λ_ (f.2 ≫ g.2)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
            (𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (α_ f.2 g.2 (𝟙 c.2)).hom ≫
              f.2 ◁ (ρ_ g.2 ≪≫ (λ_ g.2).symm).hom ≫ (α_ f.2 (𝟙 b.2) g.2).inv ≫
              (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ▷ g.2 ≫ (α_ (𝟙 a.2) f.2 g.2).hom
          simp })
    (g :=
      { app := fun p => 𝟙 p.2
        naturality := fun f => ρ_ f.2 ≪≫ (λ_ f.2).symm
        naturality_naturality := fun {_ _ f g} η => by
          change η.2 ▷ _ ≫ (ρ_ g.2 ≪≫ (λ_ g.2).symm).hom =
            (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ≫ _ ◁ η.2
          simp
        naturality_id := fun a => by
          change (ρ_ (𝟙 a.2) ≪≫ (λ_ (𝟙 a.2)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _) =
            (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (λ_ (𝟙 a.2)).hom ≫ (ρ_ (𝟙 a.2)).inv
          simp
        naturality_comp := fun {a b c} f g => by
          change (ρ_ (f.2 ≫ g.2) ≪≫ (λ_ (f.2 ≫ g.2)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _) =
            (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (α_ f.2 g.2 (𝟙 c.2)).hom ≫
              f.2 ◁ (ρ_ g.2 ≪≫ (λ_ g.2).symm).hom ≫ (α_ f.2 (𝟙 b.2) g.2).inv ≫
              (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ▷ g.2 ≫ (α_ (𝟙 a.2) f.2 g.2).hom
          simp })
    (Pseudofunctor.StrongTrans.isoMk (fun _ => (λ_ _).symm) (fun {a b} f => by
      change f.2 ◁ (λ_ (𝟙 _)).inv ≫ (α_ f.2 _ _).inv ≫ (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ▷ _ ≫
          (α_ _ f.2 _).hom ≫ _ ◁ (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ≫ (α_ _ _ f.2).inv =
        ((ρ_ f.2).hom ≫ (λ_ f.2).inv) ≫ (λ_ (𝟙 _)).inv ▷ f.2
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => λ_ _) (fun {a b} f => by
      change f.2 ◁ (λ_ (𝟙 _)).hom ≫ (ρ_ f.2).hom ≫ (λ_ f.2).inv =
        ((α_ f.2 _ _).inv ≫ (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ▷ _ ≫ (α_ _ f.2 _).hom ≫
          _ ◁ (ρ_ f.2 ≪≫ (λ_ f.2).symm).hom ≫ (α_ _ _ f.2).inv) ≫ (λ_ (𝟙 _)).hom ▷ f.2
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory))
  unit := Bicategory.Equivalence.mkOfAdjointifyCounit
    (f :=
      { app := fun m => 𝟙 m
        naturality := fun f => ρ_ f ≪≫ (λ_ f).symm
        naturality_naturality := fun {_ _ f g} η => by
          change η ▷ _ ≫ (ρ_ g ≪≫ (λ_ g).symm).hom = (ρ_ f ≪≫ (λ_ f).symm).hom ≫ _ ◁ η
          simp
        naturality_id := fun a => by
          change (ρ_ (𝟙 a) ≪≫ (λ_ (𝟙 a)).symm).hom ≫ _ ◁ (𝟙 _) =
            (𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv
          simp
        naturality_comp := fun {a b c} f g => by
          change (ρ_ (f ≫ g) ≪≫ (λ_ (f ≫ g)).symm).hom ≫ _ ◁ (𝟙 _) =
            (𝟙 _ ≫ 𝟙 _) ▷ _ ≫ (α_ f g (𝟙 c)).hom ≫ f ◁ (ρ_ g ≪≫ (λ_ g).symm).hom ≫
              (α_ f (𝟙 b) g).inv ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ▷ g ≫ (α_ (𝟙 a) f g).hom
          simp })
    (g :=
      { app := fun m => 𝟙 m
        naturality := fun f => ρ_ f ≪≫ (λ_ f).symm
        naturality_naturality := fun {_ _ f g} η => by
          change η ▷ _ ≫ (ρ_ g ≪≫ (λ_ g).symm).hom = (ρ_ f ≪≫ (λ_ f).symm).hom ≫ _ ◁ η
          simp
        naturality_id := fun a => by
          change (ρ_ (𝟙 a) ≪≫ (λ_ (𝟙 a)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _) =
            (𝟙 _) ▷ _ ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv
          simp
        naturality_comp := fun {a b c} f g => by
          change (ρ_ (f ≫ g) ≪≫ (λ_ (f ≫ g)).symm).hom ≫ _ ◁ (𝟙 _ ≫ 𝟙 _) =
            (𝟙 _) ▷ _ ≫ (α_ f g (𝟙 c)).hom ≫ f ◁ (ρ_ g ≪≫ (λ_ g).symm).hom ≫
              (α_ f (𝟙 b) g).inv ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ▷ g ≫ (α_ (𝟙 a) f g).hom
          simp })
    (Pseudofunctor.StrongTrans.isoMk (fun _ => (λ_ _).symm) (fun {a b} f => by
      change f ◁ (λ_ (𝟙 _)).inv ≫ (α_ f _ _).inv ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ▷ _ ≫
          (α_ _ f _).hom ≫ _ ◁ (ρ_ f ≪≫ (λ_ f).symm).hom ≫ (α_ _ _ f).inv =
        ((ρ_ f).hom ≫ (λ_ f).inv) ≫ (λ_ (𝟙 _)).inv ▷ f
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => λ_ _) (fun {a b} f => by
      change f ◁ (λ_ (𝟙 _)).hom ≫ (ρ_ f).hom ≫ (λ_ f).inv =
        ((α_ f _ _).inv ≫ (ρ_ f ≪≫ (λ_ f).symm).hom ▷ _ ≫ (α_ _ f _).hom ≫
          _ ◁ (ρ_ f ≪≫ (λ_ f).symm).hom ≫ (α_ _ _ f).inv) ≫ (λ_ (𝟙 _)).hom ▷ f
      simp only [Iso.trans_hom, Iso.symm_hom]
      bicategory))

/-- The trivial action acts on 2-morphisms by the projection. -/
theorem trivialData_map₂ {X Y : LocallyDiscrete (Discrete PUnit.{1}) × M} {f g : X ⟶ Y}
    (η : f ⟶ g) : (trivialData M).act.map₂ η = η.2 := rfl

/-- The composition constraint of the trivial action is the identity. -/
theorem trivialData_mapComp {X Y Z : LocallyDiscrete (Discrete PUnit.{1}) × M} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (trivialData M).act.mapComp f g = Iso.refl (f.2 ≫ g.2) := rfl

/-- The unit constraint of the trivial action is the identity. -/
theorem trivialData_mapId (X : LocallyDiscrete (Discrete PUnit.{1}) × M) :
    (trivialData M).act.mapId X = Iso.refl (𝟙 X.2) := rfl

/-- The naturality of the associativity is by the unitors. -/
theorem trivialData_assocNat {c d c' d' : LocallyDiscrete (Discrete PUnit.{1})} {m m' : M}
    (f : c ⟶ c') (g : d ⟶ d') (x : m ⟶ m') :
    (trivialData M).assocNat f g x = ρ_ x ≪≫ (λ_ x).symm := rfl

/-- The naturality of the unit equivalence is by the unitors. -/
theorem trivialData_unitNat {m m' : M} (x : m ⟶ m') :
    (trivialData M).unitNat x = ρ_ x ≪≫ (λ_ x).symm := rfl

/-- The trivial action of a pair of 1-morphisms is the second. -/
theorem trivialData_actHom {c c' : LocallyDiscrete (Discrete PUnit.{1})} {m m' : M}
    (f : c ⟶ c') (x : m ⟶ m') : (trivialData M).actHom f x = x := rfl

/-- The trivial action fixes objects. -/
theorem trivialData_actObj (c : LocallyDiscrete (Discrete PUnit.{1})) (m : M) :
    (trivialData M).actObj c m = m := rfl

/-- The associativity 1-morphisms are identities. -/
theorem trivialData_assocApp (c d : LocallyDiscrete (Discrete PUnit.{1})) (m : M) :
    (trivialData M).assocApp c d m = 𝟙 m := rfl

/-- The unit 1-morphisms are identities. -/
theorem trivialData_unitApp (m : M) : (trivialData M).unitApp m = 𝟙 m := rfl

open ActionData in
/-- The trivial action on a bicategory. -/
def trivialAction : ModuleTwoCategory
    (LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1})) M where
  toActionData := trivialData M
  pentagonator a b c m := whiskerLeftIso (𝟙 m) (λ_ (𝟙 m))
  pentagonator_naturality f g h x := by
    simp only [pentagonTargetNat, pentagonSourceNat, pasteNat, actNat, actComp, actHomIso,
      trivialData_assocNat, idNat, PrelaxFunctor.map₂Iso_hom, trivialData_mapComp,
      trivialData_map₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.prod_hom]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory
  lambda c m := (λ_ (𝟙 m)).symm
  lambda_naturality f x := by
    simp only [pasteNat, actNat, actComp, actHomIso,
      trivialData_assocNat, trivialData_unitNat, idNat, PrelaxFunctor.map₂Iso_hom,
      trivialData_mapComp, trivialData_map₂, Iso.trans_hom, Iso.symm_hom,
      Iso.prod_hom]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory
  mu c m := (λ_ (𝟙 m)).symm
  mu_naturality f x := by
    simp only [pasteNat, actNat, actComp, actHomIso,
      trivialData_assocNat, trivialData_unitNat, idNat, PrelaxFunctor.map₂Iso_hom,
      trivialData_mapComp, trivialData_map₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      Iso.prod_hom]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory
  associahedron := by
    intro a b c d m
    simp only [actIso3, actComp, actHomIso, actIdIso, trivialData_assocNat, trivialData_mapId,
      PrelaxFunctor.map₂Iso_hom, trivialData_mapComp, trivialData_map₂, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      Iso.prod_hom, Iso.refl_hom, Iso.refl_inv]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory
  unitPrism₂ := by
    intro a c m
    simp only [actComp, actHomIso, actIdIso, trivialData_assocNat, trivialData_mapId,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, trivialData_mapComp, trivialData_map₂,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory
  unitPrism₃ := by
    intro a b m
    simp only [actComp, actHomIso, trivialData_assocNat,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, trivialData_mapComp, trivialData_map₂,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    dsimp [trivialData_actHom, trivialData_actObj, trivialData_assocApp, trivialData_unitApp,
      bicategoricalComp, Iso.prod_hom]
    simp
    bicategory

end HigherFusion
