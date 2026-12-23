import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism

/-!
# Homomorphisms of data as functors of the presented fusion 2-categories

A homomorphism of data is a monoidal homomorphism of their deloopings. It extends to the fusion
2-categories that the data present.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.exists_homomorphism`
-/

universe w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d d' : FermionDatum} {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {D' : Type u₂} [Bicategory.{w₂, v₂} D'] [∀ a b : D', Preadditive (a ⟶ b)]
  [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'}

/-- **Homomorphisms of data extend to the presented fusion 2-categories.** -/
theorem FermionDatum.Hom.exists_homomorphism (E : d.Hom d') (hD : IsFusionTwoCategory ℂ MD)
    (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD) (p' : d'.Presentation P MD') :
    ∃ L : MonoidalHomomorphism MD MD', L.toPseudofunctor.IsLinear ℂ := by
  have := hD.isLinear.toLocallyLinear
  have (a b : FermionDelooping F d.involution) :
      (p.homomorphism.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    p.isEquivalence_mapFunctor a b
  let K := FurtherNotions.compHomomorphism (E.homomorphism P) p'.homomorphism
  have hK : K.toPseudofunctor.LocallyLinear ℂ :=
    ⟨fun η θ => p'.locallyLinear.map₂_add ((E.homomorphism P).map₂ η) ((E.homomorphism P).map₂ θ),
      fun r η => p'.locallyLinear.map₂_smul r ((E.homomorphism P).map₂ η)⟩
  exact (exists_homomorphism_of_simples hD hD' p.homomorphism p.locallyLinear K hK
    p.exists_equivalence).imp fun _ h => h.1

end FurtherProofs.EmergentFermions

end
