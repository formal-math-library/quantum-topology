/-
Braided equivalence of linear braided monoidal 2-categories is symmetric.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.BraidedSymm

/-!
# Symmetry of braided equivalence

* `HigherFusion.areBraidedEquivalent_symm`: an inverse of the underlying pseudofunctor of a braided
  equivalence carries a braided structure.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)] [LocallyLinear k B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- **A braided equivalence of linear braided monoidal 2-categories has a braided inverse.** -/
theorem areBraidedEquivalent_symm (h : AreBraidedEquivalent k Br Br') :
    AreBraidedEquivalent k Br' Br :=
  areBraidedEquivalent_of_common k (areBraidedEquivalent_refl k MB' Br') h

end HigherFusion
