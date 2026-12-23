import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints

/-!
# Point particles of equivalent braided monoidal 2-categories

* `FurtherProofs.EmergentFermions.hasPointParticles_of_areBraidedEquivalent`: they agree.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] [CharZero k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)] [LocallyLinear k B']
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}

/-- **Equivalent braided monoidal 2-categories have the same point particles.** -/
theorem hasPointParticles_of_areBraidedEquivalent (h : AreBraidedEquivalent k Br Br')
    {S : FiniteSupergroup.{w}} (hS : HasPointParticles k MB' S) : HasPointParticles k MB S := by
  obtain ⟨H, hl, hH⟩ := h
  have : (H.toPseudofunctor.endFunctor MB.tensorUnit.unit).IsEquivalence :=
    (Pseudofunctor.IsEquivalence.isBiequivalence hH).2 _ _
  have : H.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence H.ι
  exact FurtherNotions.FusionTwo.hasPointParticles_of_unitFunctor H.toMonoidalHomomorphism hl
    inferInstance hS

end FurtherProofs.EmergentFermions
