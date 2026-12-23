/-
The squares of tensor products of module transformations with identities.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquare

/-!
# Tensor products of module transformations with identities

For module 2-functors from a module 2-category to itself, the tensor product of an identity and a
transformation is isomorphic to an image of the transformation or to a restriction. The components
of these isomorphisms are the usual readings. Over the evaluation action of the endofunctors this
gives the squares of these tensor products.

* `FurtherProofs.EmergentFermions.tensorLeftIso`,
  `FurtherProofs.EmergentFermions.tensorRightIso`: the two isomorphisms.
* `FurtherProofs.EmergentFermions.actionSquare_tensorLeft`,
  `FurtherProofs.EmergentFermions.actionSquare_tensorRight`: the squares.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation preWhiskerIdIso
  postWhiskerIdIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Whiskering an identity changes nothing. -/
theorem core_whiskerIdComp {a b c : Q} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (η : f ≫ g ⟶ h) :
    f ◁ 𝟙 g ≫ η = η := by
  simp

/-- The second square and the legs of a commuting pair of squares can be replaced by equal ones. -/
theorem core_legsCongr {a b a' b' : Q} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m m' : u₂ ≫ x' ≅ x ≫ v₂} {s s' : u ⟶ u₂} {t t' : v ⟶ v₂}
    (h : LegsComm n m s t) (hm : m = m') (hs : s = s') (ht : t = t') : LegsComm n m' s' t' := by
  subst hm hs ht
  exact h

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

section General

variable {B : ModuleTwoCategory MC M} {Y Y' : LinearModuleEnd k B}

/-- A tensor product with an identity on the left is an image. -/
def tensorLeftIso (X : LinearModuleEnd k B) (φ : Y ⟶ Y') :
    ((OppEnd.monoidal k B).tensorHom (𝟙 X) φ).hom ≅ postTransformation φ.hom X.1 :=
  whiskerLeftIso _ (preWhiskerIdIso Y'.1 X.1) ≪≫ ρ_ _

/-- A tensor product with an identity on the right is a restriction. -/
def tensorRightIso (φ : Y ⟶ Y') (X : LinearModuleEnd k B) :
    ((OppEnd.monoidal k B).tensorHom φ (𝟙 X)).hom ≅ preTransformation X.1 φ.hom :=
  whiskerRightIso (postWhiskerIdIso X.1 Y.1) _ ≪≫ λ_ _

/-- The components of `tensorLeftIso` are the readings. -/
theorem tensorLeftIso_hom_app (X : LinearModuleEnd k B) (φ : Y ⟶ Y') (m : M) :
    (tensorLeftIso X φ).hom.1.as.app m = (OppEnd.readLeft k B X φ m).hom :=
  core_whiskerIdComp (Q := M) (ρ_ _).hom

/-- The components of `tensorRightIso` are the readings. -/
theorem tensorRightIso_hom_app (φ : Y ⟶ Y') (X : LinearModuleEnd k B) (m : M) :
    (tensorRightIso φ X).hom.1.as.app m = (OppEnd.readRight k B φ X m).hom :=
  rfl

end General

variable {A : ModuleTwoCategory MC M} {Y Y' : LinearModuleEnd k (evalModule k A)}

/-- The square of a tensor product with an identity on the left. -/
theorem actionSquare_tensorLeft (X : LinearModuleEnd k (evalModule k A)) (φ : Y ⟶ Y')
    (G : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 X) φ).hom G m)
      (pasteNat (exchangeNat X.1 G (φ.hom.trans.app m))
        (X.1.toPseudofunctor.mapSquare (actionSquare φ.hom G m)))
      (G.1.map₂ (OppEnd.readLeft k (evalModule k A) X φ m).hom)
      (OppEnd.readLeft k (evalModule k A) X φ (G.1.obj m)).hom :=
  core_legsCongr (Q := M) ((isModuleModification_iff _).1 (tensorLeftIso X φ).hom.2 G m)
    (actionSquare_post φ.hom X.1 G m) (congrArg G.1.map₂ (tensorLeftIso_hom_app X φ m))
    (tensorLeftIso_hom_app X φ (G.1.obj m))

/-- The square of a tensor product with an identity on the right. -/
theorem actionSquare_tensorRight (φ : Y ⟶ Y') (X : LinearModuleEnd k (evalModule k A))
    (G : LinearModuleEnd k A) (m : M) :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom φ (𝟙 X)).hom G m)
      (pasteNat (actionSquare φ.hom G (X.1.obj m)) (φ.hom.trans.naturality (X.1.χApp G m)).symm)
      (G.1.map₂ (OppEnd.readRight k (evalModule k A) φ X m).hom)
      (OppEnd.readRight k (evalModule k A) φ X (G.1.obj m)).hom :=
  core_legsCongr (Q := M) ((isModuleModification_iff _).1 (tensorRightIso φ X).hom.2 G m)
    (actionSquare_pre X.1 φ.hom G m) (congrArg G.1.map₂ (tensorRightIso_hom_app φ X m))
    (tensorRightIso_hom_app φ X (G.1.obj m))

end FurtherProofs.EmergentFermions

end
