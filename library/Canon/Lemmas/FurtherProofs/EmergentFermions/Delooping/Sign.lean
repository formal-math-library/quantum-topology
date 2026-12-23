import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Fermion

/-!
# Signs of transformations at the fermion

A transformation of the delooping over an Ising category passes the fermion of every variable as the
braiding does, up to a sign. These signs classify associators of the tensor product.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.HasSign`: the sign of a square at the fermion.
* `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns`: the signs of an associator.
* `FurtherProofs.EmergentFermions.FermionDelooping.TensorSigns`: the signs of an endomorphism of the
  tensor product.
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- The fermion passes a 1-morphism by the braiding. -/
def crossing {x y : FermionDelooping F c} (a : x ⟶ y) : loop F x ≫ a ≅ a ≫ loop F y :=
  homIso (β_ (F.line 1) (Hom.obj a))

/-- The square `n` at two endomorphisms that are the fermion is the crossing, up to the sign of
`ε`. -/
def HasSign (ε : ZMod 2) {x y : FermionDelooping F c} {a : x ⟶ y} {f : x ⟶ x} {g : y ⟶ y}
    (u : f ≅ loop F x) (v : g ≅ loop F y) (n : f ≫ a ≅ a ≫ g) : Prop :=
  n.hom ≫ Bicategory.whiskerLeft a v.hom =
    sign ε • (Bicategory.whiskerRight u.hom a ≫ (crossing a).hom)

/-- The fermion of the first factor is that of the product. -/
def fstLoop (x y : FermionDelooping F c) :
    (tensor (F.steps c)).map (loop F x ×ₘ 𝟙 y) ≅ loop F ((tensor (F.steps c)).obj (x, y)) :=
  homIso (ρ_ (F.line 1))

/-- The fermion of the second factor is that of the product. -/
def sndLoop (x y : FermionDelooping F c) :
    (tensor (F.steps c)).map (𝟙 x ×ₘ loop F y) ≅ loop F ((tensor (F.steps c)).obj (x, y)) :=
  homIso (λ_ (F.line 1))

/-- The tensor product with an associator. -/
abbrev withAssociator (a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))) : TensorAssociator (FermionDelooping F c) :=
  ⟨tensor (F.steps c), a⟩

/-- The signs of an associator at the fermions of its three variables. -/
structure AssociatorSigns (a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))) (κ₁ κ₂ κ₃ : K → K → K → ZMod 2) : Prop where
  first (x y z : FermionDelooping F c) : HasSign (κ₁ x.elt y.elt z.elt)
    ((withAssociator a).tensorHomIso (fstLoop x y) (Iso.refl (𝟙 z)) ≪≫
      fstLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (loop F x)) ((withAssociator a).tensorIdIso y z) ≪≫
      fstLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (loop F x) (𝟙 y) (𝟙 z))
  second (x y z : FermionDelooping F c) : HasSign (κ₂ x.elt y.elt z.elt)
    ((withAssociator a).tensorHomIso (sndLoop x y) (Iso.refl (𝟙 z)) ≪≫
      fstLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (𝟙 x)) (fstLoop y z) ≪≫
      sndLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (𝟙 x) (loop F y) (𝟙 z))
  third (x y z : FermionDelooping F c) : HasSign (κ₃ x.elt y.elt z.elt)
    ((withAssociator a).tensorHomIso ((withAssociator a).tensorIdIso x y) (Iso.refl (loop F z)) ≪≫
      sndLoop ((tensor (F.steps c)).obj (x, y)) z)
    ((withAssociator a).tensorHomIso (Iso.refl (𝟙 x)) (sndLoop y z) ≪≫
      sndLoop x ((tensor (F.steps c)).obj (y, z)))
    ((withAssociator a).assocNat (𝟙 x) (𝟙 y) (loop F z))

/-- The signs of an endomorphism of the tensor product at the fermions of the two variables. -/
structure TensorSigns (Λ : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _)) (κ₁ κ₂ : K → K → ZMod 2) : Prop where
  first (x y : FermionDelooping F c) : HasSign (κ₁ x.elt y.elt) (fstLoop x y) (fstLoop x y)
    (Λ.naturality (loop F x ×ₘ 𝟙 y))
  second (x y : FermionDelooping F c) : HasSign (κ₂ x.elt y.elt) (sndLoop x y) (sndLoop x y)
    (Λ.naturality (𝟙 x ×ₘ loop F y))

end FurtherProofs.EmergentFermions.FermionDelooping
