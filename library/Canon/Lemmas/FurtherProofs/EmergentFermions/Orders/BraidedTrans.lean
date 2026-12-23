/-
Braided equivalence of linear braided monoidal 2-categories is transitive.
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans

/-!
# Braided equivalence is transitive

The composite of two braided equivalences of linear braided monoidal 2-categories is one
(`FurtherProofs.EmergentFermions.areBraidedEquivalent_trans`).
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)]
  {B'' : Type u₃} [Bicategory.{w₃, v₃} B''] [∀ a b : B'', Preadditive (a ⟶ b)]
  [∀ a b : B'', Linear k (a ⟶ b)]
  {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'} {MB'' : MonoidalBicategory B''}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
    MB'.tensorUnit MB'.twoUnitors}
  {Br'' : BraidedMonoidalBicategory MB''.toTensorAssociator MB''.pentagonator MB''.associahedron
    MB''.tensorUnit MB''.twoUnitors}

/-- **Braided equivalence of linear braided monoidal 2-categories is transitive.** -/
theorem areBraidedEquivalent_trans (h : AreBraidedEquivalent k Br Br')
    (h' : AreBraidedEquivalent k Br' Br'') : AreBraidedEquivalent k Br Br'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  exact ⟨BraidedMonoidalHomomorphism.ofData
      (SymBicatComp.compBraidedData H.toBraidedMonoidalHomomorphismData
        K.toBraidedMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ H.hta1 K.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ H.hta2 K.hta2)
      (SymBicatComp.compBraidedData_bha1 _ _ H.bha1 K.bha1)
      (SymBicatComp.compBraidedData_bha2 _ _ H.bha2 K.bha2),
    FurtherTheory.isLinearBiequivalence_comp hH hK⟩

end FurtherProofs.EmergentFermions
