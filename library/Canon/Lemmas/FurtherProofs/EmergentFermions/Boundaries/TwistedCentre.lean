/-
The cocycle of the point does not change the Drinfeld centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentreOfPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PresentedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.TwistedPair

/-!
# The Drinfeld centre and the cocycle of the point

If two data belong to a cocycle and to its sum with the cocycle of the point, then the fusion
2-categories that they present have the same Drinfeld centre.

## Main result

* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_addTwist`
-/

universe w w₁ w₂ v v₀ v₁ v₂ u u₀ u₁ u₂

open CategoryTheory Bicategory MonoidalCategory HigherFusion StatementNotions FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d d' : FermionDatum} {S : FiniteSupergroup.{0}}
  {γ : S.carrier → S.carrier → ZMod 2} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {D' : Type u₁} [Bicategory.{w₁, v₁} D'] [∀ a b : D', Preadditive (a ⟶ b)]
  [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'} {Z : Type u₂}
  [Bicategory.{w₂, v₂} Z] {MZ : MonoidalBicategory Z} [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear ℂ (a ⟶ b)] {Br : BraidedMonoidalBicategory MZ.toTensorAssociator
    MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors}

/-- **The cocycle of the point does not change the Drinfeld centre.** -/
theorem isLinearDrinfeldCentre_of_addTwist (hF : F.IsIsing) {σ : M} {hσ : F.HasCharge 1 σ}
    (hσ' : Simple σ) (hP : P.IsCentral hσ) (x : GroupCocycle S γ)
    (hd : Matches x.val d.cochain d.scalar) (hd' : Matches x.addTwist.val d'.cochain d'.scalar)
    (hD : IsFusionTwoCategory ℂ MD) (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD)
    (p' : d'.Presentation P MD') (h : IsLinearDrinfeldCentre Br ℂ MD') :
    IsLinearDrinfeldCentre Br ℂ MD := by
  obtain ⟨-, -, K', hK', hKl'⟩ := h
  obtain ⟨U', s', μ', m', h'⟩ := p'.exists_isMarkedCentre hF hD' hK' hKl'
  let _ := preadditiveHalfBraided hD.isLinear
  let _ := linearHalfBraided hD.isLinear
  have := hD.isLinear.toLocallyLinear
  have := locallyLinear_halfBraided hD.isLinear
  obtain ⟨-, -, K, hK, hKl⟩ :=
    (centreLaws_of_isFusionTwoCategory hD).isLinearDrinfeldCentre hD.isLinear
  obtain ⟨U, s, μ, m, h⟩ := p.exists_isMarkedCentre hF hD hK hKl
  have L := (centreLaws_of_isFusionTwoCategory h.isFusionTwoCategory_marked).toTensorLaws
  have L' := (centreLaws_of_isFusionTwoCategory h'.isFusionTwoCategory_marked).toTensorLaws
  obtain ⟨Φ, N, ψ, hΦ, hN, hψ⟩ := exists_twisted_pair hF hP hσ' x hd hd' hD hD' p p' μ h.endSwap μ'
    h'.endSwap L L'
  exact h.isLinearDrinfeldCentre_of_hom h' hΦ hN ψ hψ

end FurtherProofs.EmergentFermions
