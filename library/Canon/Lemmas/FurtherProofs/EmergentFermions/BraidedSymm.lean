/-
Linear braided monoidal 2-categories that are braided equivalent to a third one.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.BraidedEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.LiftBraiding

/-!
# Braided monoidal 2-categories equivalent to a third one

A braided equivalence lifts along another one with the same target, so two braided monoidal
2-categories that are equivalent to a third one are equivalent
(`HigherFusion.areBraidedEquivalent_of_common`).
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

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

/-- Two linear braided monoidal 2-categories that are braided equivalent to a third one, in which
whiskering is linear, are braided equivalent. -/
theorem areBraidedEquivalent_of_common {D : Type u₃} [Bicategory.{w₃, v₃} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
    {Bd : BraidedMonoidalBicategory MD.toTensorAssociator MD.pentagonator MD.associahedron
      MD.tensorUnit MD.twoUnitors} (h : AreBraidedEquivalent k Bd Br')
    (h' : AreBraidedEquivalent k Br Br') : AreBraidedEquivalent k Bd Br := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨H, hl, he⟩ := h'
  have hb : H.toBraidedMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence :=
    he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb G.toBraidedMonoidalHomomorphismData.toPseudofunctor
  exact ⟨BraidedMonoidalHomomorphism.ofData
      (BraidedMonoidalHomomorphismData.liftBraidedData E)
      (MonoidalHomomorphismData.liftData_hta1 E G.hta1 H.hta1)
      (MonoidalHomomorphismData.liftData_hta2 E G.hta2 H.hta2)
      (BraidedMonoidalHomomorphismData.liftBraidedData_bha1 E G.bha1 H.bha1)
      (BraidedMonoidalHomomorphismData.liftBraidedData_bha2 E G.bha2 H.bha2),
    ⟨E.isLinear_lift k hl hG.isLinear,
      (E.isBiequivalence_lift hG.isEquivalence.isBiequivalence).isEquivalence⟩⟩

end HigherFusion
