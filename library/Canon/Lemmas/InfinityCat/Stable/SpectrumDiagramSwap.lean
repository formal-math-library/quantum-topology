import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Limits.DiagramSwap
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.DiagramPullbacks
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue

/-!
# Spectrum diagrams of spectrum diagrams

Exchanging the two arguments of a spectrum diagram of spectrum diagrams gives one again, so, when
spectrum diagrams form a stable `∞`-category, taking the first terms of all terms is an equivalence
from their spectrum diagrams, as taking the first term is.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.21 and Corollary 1.4.2.23.

## Main results

* `InfinityFoundations.exists_isEquivalence_spectrumDiagrams_evalAt`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

open InfinityCat (Band IsEquivalence)

variable {S : SSet.{u}} [Quasicategory S]

/-- **Taking the first term of every term is an equivalence from spectrum diagrams of spectrum
diagrams, when these form a stable ∞-category.** -/
theorem exists_isEquivalence_spectrumDiagrams_evalAt
    (hS : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ S, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ S) (y : S _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (hterm : ∃ t, IsHomTerminal S t)
    (hD : IsStableCategory (spectrumDiagrams S : SSet.{u})) :
    ∃ q : (spectrumDiagrams (spectrumDiagrams S : SSet.{u}) : SSet.{u}) ⟶
        (spectrumDiagrams S : SSet.{u}),
      q ≫ (spectrumDiagrams S).ι = (spectrumDiagrams (spectrumDiagrams S : SSet.{u})).ι ≫
          (ihom _).map ((spectrumDiagrams S).ι ≫ evalAt S
            ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
              (staircaseToBand.app _ (staircaseVertex 0)))) ∧
        IsEquivalence q := by
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : (spectrumDiagrams (spectrumDiagrams S : SSet.{u}) : SSet.{u}) ⟶
      (spectrumDiagrams (spectrumDiagrams S : SSet.{u}) : SSet.{u}), IsIso φ ∧
        ∀ b, (φ ≫ (spectrumDiagrams _).ι ≫ evalAt _ b) ≫ (spectrumDiagrams S).ι =
          (spectrumDiagrams _).ι ≫ (ihom _).map ((spectrumDiagrams S).ι ≫ evalAt S b) := by
    rw [spectrumDiagrams_eq_pullbackDiagrams (S := S), spectrumDiagrams_eq_pullbackDiagrams]
    exact InfinityCat.exists_isIso_pullbackDiagrams hS hterm
  have := hD.quasicategory
  have : Quasicategory (spectrumDiagrams (spectrumDiagrams S : SSet.{u}) : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  exact ⟨_, hφ' _, (InfinityCat.isEquivalence_of_isIso φ).comp
    (InfinityCat.isEquivalence_of_trivialFibration _
      (hasLiftingProperty_spectrumDiagrams_of_stable hD))⟩

end InfinityFoundations
