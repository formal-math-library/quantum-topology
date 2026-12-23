import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Pentagonator

/-!
# Associativity cells of a comparison

A comparison of the tensor products of two deloopings of a fermion may compare the charges of their
associators. Then it has associativity cells. Their components compare the products of the lines of
the charges, up to scalars.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.assocCell`: the cells.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'}

/-- The products of lines on the two sides of an associativity cell. -/
def FermionLines.assocIso (F : FermionLines M) {a₁ a₂ a₃ a₄ a₅ a₆ : ZMod 2}
    (h : a₁ + (a₂ + a₃) = a₄ + (a₅ + a₆)) : (F.line a₁ ⊗ 𝟙_ M) ⊗ (F.line a₂ ⊗ F.line a₃) ≅
      F.line a₄ ⊗ ((𝟙_ M ⊗ F.line a₅) ⊗ F.line a₆) :=
  ((ρ_ (F.line a₁) ⊗ᵢ F.mul rfl) ≪≫ F.mul h) ≪≫
    (whiskerLeftIso (F.line a₄) (whiskerRightIso (λ_ (F.line a₅)) (F.line a₆) ≪≫ F.mul rfl) ≪≫
      F.mul rfl).symm

namespace FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable (P : LineCrossing F) {φ : K →* K'} {hφ : φ c.elt = c'.elt} {x : AssociatorCochain c}
  {y : AssociatorCochain c'} {r : ComparisonCochain c}

/-- The associativity cells of a family of scalars. -/
noncomputable def assocCell (h : r.Compares x (y.pullback φ hφ)) (S : K → K → K → ℂˣ)
    (A B C : FermionDelooping F c) : AssocCell (S := tensorAssociator P x)
      (S' := tensorAssociator P y) (comparison P φ hφ r).hom A B C :=
  homIso (scaleIso (S A.elt B.elt C.elt) (F.assocIso (h.charge A.elt B.elt C.elt)))

end FermionDelooping

end FurtherProofs.EmergentFermions
