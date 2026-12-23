/-
The multiplication of the regular module category on the chosen products.
-/
import Canon.Lemmas.TensorCat.Suspension.UnitSimple
import Canon.Lemmas.TensorCat.Suspension.Unitors

/-!
# The multiplication out of the product of two regular module categories

The pairing `(a, b) ↦ b ⊙ᵣ a` of the regular module category with itself is universal, as is the
chosen one, so the module functor that it induces on the chosen product is an equivalence.

## Main definitions and results

* `HigherFusion.Suspension.mulHom`: the module functor `R ⊠ R ⟶ R`.
* `HigherFusion.Suspension.mulBox`: its value `a ⊠ b ↦ b ⊗ a`, natural by `mulBox_natural`.
* `HigherFusion.Suspension.isEquivalence_mulHom`: it is an equivalence.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction
open TensorCat TensorCat.Suspension
open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFiniteAbelian k A] [IsSemisimple A] (P : Products.{w, v, u} k A)

/-- Universality lifts the multiplication pairing along the chosen pairing. -/
theorem exists_mulHom :
    (P.pairing (regular k A) (regular k A)).Lifts (leftAct (regular k A)) :=
  (P.isUniversal _ _).lifts _ isUniversal_leftAct.crossed

/-- The multiplication `R ⊠ R ⟶ R` of the regular module category. -/
def mulHom : P.obj (regular k A) (regular k A) ⟶ regular k A :=
  (exists_mulHom P).choose

/-- The multiplication on the pairing. -/
def mulIso : Multi.pushObj (mulHom P) (P.pairing (regular k A) (regular k A)) ≅
    leftAct (regular k A) :=
  (exists_mulHom P).choose_spec.some

/-- The isomorphism `mul (a ⊠ b) ≅ b ⊗ a`. -/
def mulBox (a b : A) :
    (mulHom P).functor.obj (P.pure (X := regular k A) (Y := regular k A) a b) ≅
      (b ⊗ a : A) :=
  Multi.appIso (mulIso P) (a, b)

/-- The value of the multiplication is natural. -/
@[reassoc]
theorem mulBox_natural {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    (mulHom P).functor.map (P.pureHom (X := regular k A) (Y := regular k A) f g) ≫
        (mulBox P a' b').hom =
      (mulBox P a b).hom ≫ g ▷ a ≫ b' ◁ f :=
  (mulIso P).hom.nat.naturality (X := (a, b)) (Y := (a', b')) (f, g)

/-- The multiplication sends `a ⊠ b` to `b ⊗ a`. -/
instance mapsMulHom (a b : A) :
    Maps (mulHom P) (P.pure (X := regular k A) (Y := regular k A) a b) (b ⊗ a : A) :=
  ⟨mulBox P a b⟩

/-- The multiplication is an equivalence of module categories. -/
theorem isEquivalence_mulHom : Bicategory.IsEquivalence (mulHom P) := by
  obtain ⟨G, ⟨e⟩⟩ := (isUniversal_leftAct (X := regular k A)).lifts _
    (P.isUniversal (regular k A) (regular k A)).crossed
  exact ⟨G,
    ⟨(P.isUniversal _ _).dense.liftIso (Multi.pushId _ ≪≫ e.symm ≪≫
      Multi.pushIso G (mulIso P).symm ≪≫ (Multi.pushComp _ _ _).symm)⟩,
    ⟨isUniversal_leftAct.dense.liftIso (Multi.pushComp _ _ _ ≪≫
      Multi.pushIso (mulHom P) e ≪≫ mulIso P ≪≫ (Multi.pushId _).symm)⟩⟩

end HigherFusion.Suspension

end
