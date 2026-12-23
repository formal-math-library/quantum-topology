/-
Dense monoidal homomorphisms with the same 2-morphisms between images have equivalent targets.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MonoidalComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MatchedExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness

/-!
# Equivalent targets of dense homomorphisms

Let `H` and `K` be monoidal homomorphisms from one monoidal bicategory to fusion 2-categories, with
dense images. A linear comparison of the 2-morphisms between their images that respects tensor
products is given by a monoidal equivalence of the two fusion 2-categories, and `K` lies over `H`
along it.

## Main result

* `FurtherProofs.EmergentFermions.ImageComparison.exists_monoidalHomomorphism`
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits Pseudofunctor.StrongTrans HigherFusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions.ImageComparison

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} {H : MonoidalHomomorphism MA MM} {K : MonoidalHomomorphism MA MD}
  {β : ImageComparison H.toPseudofunctor K.toPseudofunctor}

/-- A pseudofunctor that gives a comparison which respects tensor products is multiplicative. -/
theorem IsMonoidal.isMultiplicative (h : β.IsMonoidal) {G : M ⥤ᵖ D}
    {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G}
    (hτ : ∀ {a b : A} {f g : a ⟶ b} (φ : H.map f ⟶ H.map g),
      G.OverCell (τ.naturality f) (τ.naturality g) (β.equiv f g φ) φ) :
    IsMultiplicative H K G τ := by
  intro a b a' b' f g f' g' η η'
  obtain ⟨_, ⟨u⟩, ⟨v⟩⟩ := (TensorComparison.isEquivalence_app H.χ (a, a')).1
  obtain ⟨ζ, hζ⟩ := FarTopology.Fusion.LegsComm.exists_right
    (Bicategory.Equivalence.mkOfAdjointifyCounit u v) rfl (tensorComparisonNat H.χ.hom f f')
    (tensorComparisonNat H.χ.hom g g') (MM.tensorHom₂ η η')
  exact ⟨_, _, ζ, _, hτ η, hτ η', hζ, h hζ, hτ ζ⟩

variable {k : Type w} [Field k] [IsAlgClosed k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- **Dense monoidal homomorphisms with the same 2-morphisms between images have equivalent
targets.** -/
theorem exists_monoidalHomomorphism (hM : IsFusionTwoCategory k MM) (hD : IsFusionTwoCategory k MD)
    (hβ : ∀ {a b : A} {f g : a ⟶ b} (φ ψ : H.map f ⟶ H.map g) (c : k),
      β.equiv f g (φ + c • ψ) = β.equiv f g φ + c • β.equiv f g ψ) (hβ' : β.IsMonoidal)
    (hH : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hH' : ∀ X : M, Simple (𝟙 X) → ∃ (a : A) (x : H.obj a ⟶ X), ¬ IsZero x)
    (hK : ∀ {a b : A} (x : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (K.map f)))
    (hK' : ∀ X : D, Simple (𝟙 X) → ∃ (a : A) (x : K.obj a ⟶ X), ¬ IsZero x) :
    ∃ (L : MonoidalHomomorphism MM MD)
      (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp L.toPseudofunctor),
      L.toPseudofunctor.IsLinear k ∧ L.toPseudofunctor.IsBiequivalence ∧
        (∀ a, Bicategory.IsEquivalence (τ.app a)) ∧
          Nonempty (TensorOver H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
            L.toMonoidalHomomorphismData τ) := by
  have := hM.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  have hM' := hM.isFiniteSemisimpleTwoCategory
  have hD' := hD.isFiniteSemisimpleTwoCategory
  have (a b : M) := (hM'.isFiniteSemisimple a b).1
  have (a b : D) := (hD'.isFiniteSemisimple a b).1
  have hi (a b : M) : IsIdempotentComplete (a ⟶ b) := inferInstance
  have hi' (a b : D) : IsIdempotentComplete (a ⟶ b) := inferInstance
  have hl {a b : A} {f g : a ⟶ b} (φ ψ : K.map f ⟶ K.map g) (c : k) :
      β.symm.equiv f g (φ + c • ψ) = β.symm.equiv f g φ + c • β.symm.equiv f g ψ := by
    simp [Equiv.symm_apply_eq, hβ]
  have hcov := exists_cover_of_points hM' hH'
  have hcov' := exists_cover_of_points hD' hK'
  obtain ⟨G, τ, hG, hτ, h⟩ := exists_pseudofunctor_of_images k hM' hD' β hβ hH hH'
  obtain ⟨G', τ', hG', hτ', h'⟩ := exists_pseudofunctor_of_images k hD' hM' β.symm hl hK hK'
  have := hG.additive
  have := hG'.additive
  obtain ⟨L, τ, rfl, hL, hT⟩ := exists_monoidalHomomorphism_over H K G τ hτ hcov hH
    (hβ'.isMultiplicative h) hM.isLinear hD.isLinear hi'
  obtain rfl := eq_of_heq hL
  refine ⟨L, τ, hG, Pseudofunctor.IsEquivalence.isBiequivalence ⟨G',
    equivalent_comp_of_images k hcov' hi' τ' hτ' τ hτ hK fun {a b f g} η => ?_,
    equivalent_comp_of_images k hcov hi τ hτ τ' hτ' hH fun {a b f g} η => ?_⟩, hτ, hT⟩
  · exact ⟨_, h' η, by simpa using h (β.symm.equiv _ _ η)⟩
  · exact ⟨_, h η, by simpa using h' (β.equiv _ _ η)⟩

end FurtherProofs.EmergentFermions.ImageComparison

end
