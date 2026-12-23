/-
Presentations of monoidal 2-categories by fermion deloopings.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.FermionDatum

/-!
# Presentations by fermion deloopings

The delooping of a datum presents a monoidal 2-category if it embeds into it, with the tensor
product, its associativity and its unit, and all simple objects are equivalent to images.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.pentagonator`: the pentagonator of the data.
* `FurtherProofs.EmergentFermions.FermionDatum.Presentation`: the presentations.
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory MonoidalCategory Limits TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDatum

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) (d : FermionDatum)

/-- The pentagonator of the data. -/
def pentagonator : Pentagonator (FermionDelooping.tensorAssociator P d.cochain) :=
  FermionDelooping.pentagonator P d.cochain d.isPentagonScalar d.isCocycle

theorem associahedron : (d.pentagonator P).Associahedron :=
  FermionDelooping.pentagonator_associahedron P d.cochain d.isPentagonScalar d.isCocycle
    d.isAssociahedronScalar

/-- A presentation of a monoidal 2-category by the delooping of the data. -/
structure Presentation {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear ℂ (a ⟶ b)] (MD : MonoidalBicategory D) where
  /-- The pseudofunctor. -/
  functor : FermionDelooping F d.involution ⥤ᵖ D
  isEquivalence_mapFunctor (x y : FermionDelooping F d.involution) :
    (functor.mapFunctor x y).IsEquivalence
  locallyLinear : functor.LocallyLinear ℂ
  /-- The comparison of the tensor products. -/
  χ : Bicategory.Equivalence ((functor.prod functor).comp MD.tensor)
    ((FermionDelooping.tensorAssociator P d.cochain).tensor.comp functor)
  /-- The comparison of the associators. -/
  ω (p q r : FermionDelooping F d.involution) : AssocCell (S' := MD.toTensorAssociator) χ.hom p q r
  ω_naturality : AssocCellNatural χ.hom ω
  hta1 : HTA1 χ.hom ω (d.pentagonator P) MD.pentagonator
  /-- The comparison of the units. -/
  unit : Bicategory.Equivalence MD.tensorUnit.unit (functor.obj ⟨1⟩)
  exists_equivalence (X : D) :
    Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (functor.obj x))

end FurtherProofs.EmergentFermions.FermionDatum

end
