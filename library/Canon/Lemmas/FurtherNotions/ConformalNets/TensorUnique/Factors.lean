/-
Homomorphisms between products of the same algebras that keep the factors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCoherence

/-!
# Homomorphisms that keep the factors

Between two spatial tensor products of the same two algebras there is the homomorphism that keeps
both factors. Such homomorphisms commute with tensor products of homomorphisms, with exchanges and
with reassociations.

## Main definitions

* `FurtherNotions.ConformalNets.KeepsFactors`: keeping both factors.

## Main results

* `FurtherNotions.ConformalNets.KeepsFactors.natural`, `FurtherNotions.ConformalNets.KeepsFactors.exchange`,
  `FurtherNotions.ConformalNets.KeepsFactors.associativity`: the equations.
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {M M' N N' O P P' Q Q' T T' U U' V V' W : VonNeumannAlgCat.{0}}

/-- A homomorphism between two products of the same algebras keeps both factors. -/
abbrev KeepsFactors (ι : NormalStarAlgHom P.alg (spatialTensor M.alg N.alg))
    (ι' : NormalStarAlgHom P'.alg (spatialTensor M.alg N.alg))
    (κ : NormalStarAlgHom P.alg P'.alg) : Prop :=
  IsTensorMap ι ι' (NormalStarAlgHom.id M.alg) (NormalStarAlgHom.id N.alg) κ

/-- Homomorphisms that keep the factors commute with tensor products of homomorphisms. -/
theorem KeepsFactors.natural {ι : NormalStarAlgHom P.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom)
    {ι' : NormalStarAlgHom P'.alg (spatialTensor M.alg N.alg)}
    {π : NormalStarAlgHom Q.alg (spatialTensor M'.alg N'.alg)}
    {π' : NormalStarAlgHom Q'.alg (spatialTensor M'.alg N'.alg)}
    (hπ' : Function.Bijective π'.toStarAlgHom) {κ : NormalStarAlgHom P.alg P'.alg}
    {χ : NormalStarAlgHom Q.alg Q'.alg} (hκ : KeepsFactors ι ι' κ) (hχ : KeepsFactors π π' χ)
    {ρ : NormalStarAlgHom M.alg M'.alg} {θ : NormalStarAlgHom N.alg N'.alg}
    {Φ : NormalStarAlgHom P.alg Q.alg} {Φ' : NormalStarAlgHom P'.alg Q'.alg}
    (hΦ : IsTensorMap ι π ρ θ Φ) (hΦ' : IsTensorMap ι' π' ρ θ Φ') : χ.comp Φ = Φ'.comp κ :=
  IsTensorMap.hom_eq (ρ := ρ) (θ := θ) hι hπ' (hΦ.comp hχ :) (hκ.comp hΦ' :)

/-- Homomorphisms that keep the factors commute with exchanges. -/
theorem KeepsFactors.exchange {ι : NormalStarAlgHom P.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom)
    {ι' : NormalStarAlgHom P'.alg (spatialTensor M.alg N.alg)}
    {π : NormalStarAlgHom Q.alg (spatialTensor N.alg M.alg)}
    {π' : NormalStarAlgHom Q'.alg (spatialTensor N.alg M.alg)}
    (hπ' : Function.Bijective π'.toStarAlgHom) {κ : NormalStarAlgHom P.alg P'.alg}
    {χ : NormalStarAlgHom Q.alg Q'.alg} (hκ : KeepsFactors ι ι' κ) (hχ : KeepsFactors π π' χ)
    {Φ : NormalStarAlgHom P.alg Q.alg} {Φ' : NormalStarAlgHom P'.alg Q'.alg}
    (hΦ : IsExchangeMap ι π Φ) (hΦ' : IsExchangeMap ι' π' Φ') : χ.comp Φ = Φ'.comp κ :=
  IsExchangeMap.hom_eq hι hπ'
    ⟨fun z x hz => hχ.2 _ x (hΦ.1 z x hz), fun z y hz => hχ.1 _ y (hΦ.2 z y hz), hι, hπ'⟩
    ⟨fun z x hz => hΦ'.1 _ x (hκ.1 z x hz), fun z y hz => hΦ'.2 _ y (hκ.2 z y hz), hι, hπ'⟩

/-- Homomorphisms that keep the factors commute with reassociations. -/
theorem KeepsFactors.associativity {τ : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hτ : Function.Bijective τ.toStarAlgHom)
    {τ' : NormalStarAlgHom T'.alg (spatialTensor M.alg N.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    (hπ : Function.Bijective π.toStarAlgHom)
    {π₁ : NormalStarAlgHom Q.alg (spatialTensor T'.alg O.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor T'.alg O.alg)}
    {σ : NormalStarAlgHom U.alg (spatialTensor N.alg O.alg)}
    (hσ : Function.Bijective σ.toStarAlgHom)
    {σ' : NormalStarAlgHom U'.alg (spatialTensor N.alg O.alg)}
    (hσ' : Function.Bijective σ'.toStarAlgHom)
    {ω : NormalStarAlgHom V.alg (spatialTensor M.alg U.alg)}
    {ω₁ : NormalStarAlgHom W.alg (spatialTensor M.alg U'.alg)}
    {ω' : NormalStarAlgHom V'.alg (spatialTensor M.alg U'.alg)}
    (hω' : Function.Bijective ω'.toStarAlgHom)
    {κ : NormalStarAlgHom T.alg T'.alg} (hκ : KeepsFactors τ τ' κ)
    {κ₁ : NormalStarAlgHom P.alg Q.alg} (hκ₁ : IsTensorMap π π₁ κ (NormalStarAlgHom.id O.alg) κ₁)
    {κ₂ : NormalStarAlgHom Q.alg P'.alg} (hκ₂ : KeepsFactors π₁ π' κ₂)
    {α' : NormalStarAlgHom P'.alg V'.alg} (hα' : IsReassociationMap τ' π' σ' ω' α')
    {α : NormalStarAlgHom P.alg V.alg} (hα : IsReassociationMap τ π σ ω α)
    {χ : NormalStarAlgHom U.alg U'.alg} (hχ : KeepsFactors σ σ' χ)
    {χ₁ : NormalStarAlgHom V.alg W.alg} (hχ₁ : IsTensorMap ω ω₁ (NormalStarAlgHom.id M.alg) χ χ₁)
    {χ₂ : NormalStarAlgHom W.alg V'.alg} (hχ₂ : KeepsFactors ω₁ ω' χ₂) :
    (α'.comp κ₂).comp κ₁ = (χ₂.comp χ₁).comp α := by
  refine IsReassociationMap.hom_eq hτ hπ hσ' hω' ⟨fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_,
    fun z p b hp hb => ?_, hτ, hπ, hσ', hω'⟩ ⟨fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_,
      fun z p b hp hb => ?_, hτ, hπ, hσ', hω'⟩
  · exact hα'.1 x _ _ (hκ.1 a x ha) (hκ₂.1 _ _ (hκ₁.1 p a hp))
  · exact hα'.2 y _ _ b (hκ.2 a y ha) (hκ₂.1 _ _ (hκ₁.1 p a hp)) hb
  · exact hα'.3 z _ b (hκ₂.2 _ _ (hκ₁.2 p z hp)) hb
  · exact hχ₂.1 _ x (hχ₁.1 _ x (hα.1 x a p ha hp))
  · obtain ⟨c, hc⟩ := hσ.2 (leftFactor _ y)
    have h := hχ₂.2 _ _ (hχ₁.2 _ c (hα.2 y a p c ha hp hc))
    exact h.trans (congrArg (rightFactor _) (hσ'.1 ((hχ.1 c y hc).trans hb.symm)))
  · obtain ⟨c, hc⟩ := hσ.2 (rightFactor _ z)
    have h := hχ₂.2 _ _ (hχ₁.2 _ c (hα.3 z p c hp hc))
    exact h.trans (congrArg (rightFactor _) (hσ'.1 ((hχ.2 c z hc).trans hb.symm)))

end FurtherNotions.ConformalNets
