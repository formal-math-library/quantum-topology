import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness

/-!
# Monoidal homomorphisms that are given on simple objects

A local equivalence into a fusion 2-category that meets all simple objects is dense. So every linear
monoidal homomorphism from its source to a fusion 2-category extends.

## Main results

* `FurtherProofs.EmergentFermions.exists_homomorphism_of_simples`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear ℂ (a ⟶ b)] {MB : MonoidalBicategory B} {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear ℂ (a ⟶ b)] {MM : MonoidalBicategory M}
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Monoidal homomorphisms extend from simple objects.** -/
theorem exists_homomorphism_of_simples (hM : IsFusionTwoCategory ℂ MM)
    (hD : IsFusionTwoCategory ℂ MD) (H : MonoidalHomomorphism MB MM)
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (hH : H.toPseudofunctor.LocallyLinear ℂ) (K : MonoidalHomomorphism MB MD)
    (hK : K.toPseudofunctor.LocallyLinear ℂ)
    (hall : ∀ X : M, Simple (𝟙 X) → ∃ b, Nonempty (Bicategory.Equivalence X (H.obj b))) :
    ∃ L : MonoidalHomomorphism MM MD, L.toPseudofunctor.IsLinear ℂ ∧
      ∀ b, ∃ e : K.obj b ⟶ L.obj (H.obj b), Bicategory.IsEquivalence e := by
  have := hM.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  have h := hM.isFiniteSemisimpleTwoCategory
  have h' := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨G, τ, hG, hτ⟩ := exists_pseudofunctor_of_simples h h' H.toPseudofunctor hH
    K.toPseudofunctor hK hall
  have hG' : G.IsLinear ℂ := ⟨fun _ _ => ⟨fun {_ _ η θ} => hG.map₂_add η θ⟩,
    fun _ _ => ⟨fun η r => hG.map₂_smul r η⟩⟩
  have := hG'.additive
  have := fun a b : D => (h'.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  obtain ⟨L, σ, rfl, -⟩ := exists_monoidalHomomorphism_over H K G τ hτ
    (exists_cover_of_simple h hall)
    (fun {a b} x => ⟨(H.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((H.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence H K G τ) hM.isLinear hD.isLinear
    (fun a b => (h'.isFiniteSemisimple a b).1.toIsIdempotentComplete)
  exact ⟨L, hG', fun b => ⟨_, hτ b⟩⟩

end FurtherProofs.EmergentFermions
