/-
Half-braided endofunctors over the endofunctors, as a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModuleTwoFunctorEquivalence
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestrictionLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmegaAxiom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmegaNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorEquivalence

/-!
# The monoidal homomorphism of half-braided endofunctors

A half-braided endofunctor of a module 2-category is an endofunctor over the endofunctors. This is
compatible with tensor products, and the half-braided unit gives the identity, so it is a monoidal
homomorphism.

* `FurtherProofs.EmergentFermions.exists_sharpUnit`: the unit.
* `FurtherProofs.EmergentFermions.sharpHomomorphism`: the monoidal homomorphism.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellIso)
open FurtherNotions.UnitUnique (isEquivalence_lApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))

/-- **The half-braided unit gives the identity functor.** -/
theorem exists_sharpUnit : Nonempty (Bicategory.Equivalence
    (OppEnd.monoidal k (evalModule k A)).tensorUnit.unit
    ((sharp (k := k) (A := A)).obj L.monoidal.tensorUnit.unit)) := by
  let D := OppEnd.monoidal k (evalModule k A)
  let J := (sharp (k := k) (A := A)).obj L.monoidal.tensorUnit.unit
  have h₁ : IsEquivalence ((sharpTensor L).app (L.unitObj, L.unitObj)) :=
    FurtherTheory.isEquivalence_app (isEquivalence_sharpTensor L) _
  have h₂ : IsEquivalence (sharp.map (L.monoidal.tensorUnit.lApp L.unitObj)) :=
    Bicategory.IsEquivalence.map' sharp (isEquivalence_lApp L.monoidal.tensorUnit L.unitObj)
  obtain ⟨l, ⟨u⟩, ⟨c⟩⟩ := isEquivalence_lApp D.tensorUnit J
  obtain ⟨ψ', ⟨i⟩, ⟨j⟩⟩ : IsEquivalence ((sharpTensor L).app (L.unitObj, L.unitObj) ≫
      sharp.map (L.monoidal.tensorUnit.lApp L.unitObj) ≫ l) :=
    h₁.comp (h₂.comp ⟨_, ⟨c.symm⟩, ⟨u.symm⟩⟩)
  obtain ⟨θ, hθ⟩ := exists_transformation_of_restriction (J := J.1) (P := J.1)
    (Q := D.tensorUnit.unit.1) rfl ((sharpTensor L).app (L.unitObj, L.unitObj) ≫
      sharp.map (L.monoidal.tensorUnit.lApp L.unitObj) ≫ l).hom
    fun m ↦ ⟨ψ'.hom.trans.app m, ⟨cellIso k _ i m⟩, ⟨cellIso k _ j m⟩⟩
  obtain ⟨θ', ⟨p⟩, ⟨q⟩⟩ := ModuleTwoFunctor.isEquivalence_of_app θ hθ
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := InducedBicategory.mkHom θ')
    (g := InducedBicategory.mkHom θ) (InducedBicategory.isoMk q.symm)
    (InducedBicategory.isoMk p.symm)⟩

/-- **Half-braided endofunctors over the endofunctors, as a monoidal homomorphism.** -/
def sharpHomomorphism :
    MonoidalHomomorphism L.monoidal (OppEnd.monoidal k (evalModule k A)) :=
  homomorphismOfTensor (sharpTensorEquivalence L) (exists_sharpUnit L).some (sharpOmega L)
    (sharpOmega_natural L) (sharpOmega_hta1 L)

end FurtherProofs.EmergentFermions

end
