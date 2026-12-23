/-
Module transformations from their comparisons.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation

/-!
# Module transformations from their comparisons

A transformation between two module 2-functors with a comparison that is natural and associative is
a module transformation, since the unit equation follows.

* `FurtherProofs.EmergentFermions.ComparisonNatural`,
  `FurtherProofs.EmergentFermions.ComparisonAssoc`: the two conditions.
* `FurtherProofs.EmergentFermions.transformationOfComparison`: the module transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  {t : F.toPseudofunctor ⟶ G.toPseudofunctor}

/-- A comparison of a transformation with the actions is natural. -/
def ComparisonNatural (κ : ∀ (c : C) (m : M),
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m) : Prop :=
  ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m'),
    B.actHom f (F.map x) ◁ (κ c' m').hom ≫
        (pasteNat (B.actNat (idNat f) (t.naturality x)) (G.χNat f x)).hom =
      (pasteNat (F.χNat f x) (t.naturality (A.actHom f x))).hom ≫
        (κ c m).hom ▷ G.map (A.actHom f x)

/-- A comparison of a transformation with the actions is compatible with their associativity. -/
def ComparisonAssoc (κ : ∀ (c : C) (m : M),
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m) : Prop :=
  ∀ (a b : C) (m : M),
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁ (κ a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp b m) (t.app (A.actObj b m)) ≪≫
            B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (t.app m)) (G.χApp b m)).symm).hom ▷
          G.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (κ (MC.tensorObj a b) m).hom ▷ G.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (G.ω a b m).hom ⊗≫
      ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (t.app m))).hom ▷
            B.assocApp a b (G.obj m) ≫ (B.assocNat (𝟙 a) (𝟙 b) (t.app m)).hom) ▷
        (B.actHom (𝟙 a) (G.χApp b m) ≫ G.χApp a (A.actObj b m)) ⊗≫ 𝟙 _

/-- A module transformation from its comparison with the actions. -/
def transformationOfComparison (t : F.toPseudofunctor ⟶ G.toPseudofunctor)
    (κ : ∀ (c : C) (m : M),
      F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m)
    (hn : ComparisonNatural κ) (ha : ComparisonAssoc κ) : F ⟶ G where
  trans := t
  comparison := κ
  comparison_naturality := hn
  assoc_axiom := ha
  unit_axiom m := F.unit_axiom_of_assoc_axiom m t κ hn ha

end FurtherProofs.EmergentFermions

end
