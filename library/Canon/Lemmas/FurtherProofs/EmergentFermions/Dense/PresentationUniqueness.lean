/-
The monoidal 2-category presented by given fermion data is unique.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.TensorEquivalence

/-!
# Uniqueness of the presented fusion 2-category

Two fusion 2-categories presented by the same data are linearly monoidally equivalent: each is the
extension of the presentation of the other from the simple objects. The equivalence carries one
presentation to the other.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.exists_homomorphism`,
  `FurtherProofs.EmergentFermions.areMonoidallyEquivalent_of_presentation`: the equivalence.
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ v₃ w₃ u₃ u₀ u₁ u₂

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d : FermionDatum} {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {D' : Type u₂} [Bicategory.{w₂, v₂} D'] [∀ a b : D', Preadditive (a ⟶ b)]
  [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'}

/-- **The fusion 2-category of the data is unique**, over the data. -/
theorem FermionDatum.Presentation.exists_homomorphism (hD : IsFusionTwoCategory ℂ MD)
    (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD) (p' : d.Presentation P MD') :
    ∃ L : MonoidalHomomorphism MD MD', IsLinearBiequivalence ℂ L.toPseudofunctor ∧
      AreTensorEquivalent p'.homomorphism.toMonoidalHomomorphismData
        (SymBicatComp.compMonoidal p.homomorphism.toMonoidalHomomorphismData
          L.toMonoidalHomomorphismData) := by
  have := hD.isLinear.toLocallyLinear
  have := hD'.isLinear.toLocallyLinear
  have h := hD.isFiniteSemisimpleTwoCategory
  have h' := hD'.isFiniteSemisimpleTwoCategory
  have := p.isEquivalence_mapFunctor
  have := p'.isEquivalence_mapFunctor
  let H := p.homomorphism
  let K := p'.homomorphism
  obtain ⟨G, τ, hG, hτ⟩ := exists_pseudofunctor_of_simples h h' p.functor p.locallyLinear
    p'.functor p'.locallyLinear p.exists_equivalence
  obtain ⟨G', τ', hG', hτ'⟩ := exists_pseudofunctor_of_simples h' h p'.functor p'.locallyLinear
    p.functor p.locallyLinear p'.exists_equivalence
  have : G.IsLinear ℂ := ⟨fun _ _ => ⟨fun {_ _ η θ} => hG.map₂_add η θ⟩,
    fun _ _ => ⟨fun η r => hG.map₂_smul r η⟩⟩
  have (a b : D') : (G'.mapFunctor a b).Additive := ⟨fun {_ _ η θ} => hG'.map₂_add η θ⟩
  have (a b : FermionDelooping F d.involution) : (H.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    p.isEquivalence_mapFunctor a b
  have (a b : FermionDelooping F d.involution) : (K.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    p'.isEquivalence_mapFunctor a b
  have := fun a b : D => (h.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  have := fun a b : D' => (h'.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  obtain ⟨L, σ, hL, hσ, ⟨T⟩⟩ := exists_homomorphism_of_extension H K
    (exists_cover_of_simple h p.exists_equivalence)
    (exists_cover_of_simple h' p'.exists_equivalence) hD.isLinear hD'.isLinear
    (fun a b => (h.isFiniteSemisimple a b).1.toIsIdempotentComplete)
    (fun a b => (h'.isFiniteSemisimple a b).1.toIsIdempotentComplete) τ hτ τ' hτ'
  exact ⟨L, hL, T.areTensorEquivalent hσ⟩

/-- **The fusion 2-category of the data is unique.** -/
theorem areMonoidallyEquivalent_of_presentation (hD : IsFusionTwoCategory ℂ MD)
    (hD' : IsFusionTwoCategory ℂ MD') (p : d.Presentation P MD) (p' : d.Presentation P MD') :
    AreMonoidallyEquivalent ℂ MD MD' :=
  let ⟨L, hL, _⟩ := p.exists_homomorphism hD hD' p'
  ⟨L, hL⟩

end FurtherProofs.EmergentFermions

end
