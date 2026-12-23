import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.FiniteIndCompletion
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.SphereUnique
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.SpectrumObjects
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Spectra are the reduced excisive functors from pointed finite spaces to spaces

Lurie defines the spectrum objects of an `∞`-category as the reduced excisive functors to it from
pointed finite spaces, and spectra as those of the `∞`-category of spaces.  The spectra of the
library are the sequences of pointed spaces with equivalences from each to the loops of the next.
The two `∞`-categories are equivalent, and the equivalence carries the value at the pointed sphere
of dimension zero to `Ω^∞`.

See more: Lurie, *Higher algebra*, Definition 1.4.2.8, Notation 1.4.2.20, Proposition 1.4.2.24,
Remark 1.4.2.25 and Definition 1.4.3.1.

## Main results

* `InfinityFoundations.exists_isEquivalence_spectra_excSpectrumObjects`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace InfinityFoundations

/-- **Spectra are the reduced excisive functors from pointed finite spaces to spaces**, and `Ω^∞` is
the value at the pointed sphere of dimension zero. -/
theorem exists_isEquivalence_spectra_excSpectrumObjects :
    ∃ e : spectra.{u} ⟶ (excSpectrumObjects infinityCategoryOfSpaces.{u} : SSet.{u + 1}),
      IsEquivalence e ∧ ∀ K : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌,
        IsPointedSphere 0 (pointedFiniteInclusion.app _ K) →
          AreNaturallyEquivalent (e ≫ spectrumEvaluation _ K) omegaInfinity := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (spectra.objects
      (pointedObjectCategory infinityCategoryOfSpaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
    quasicategory_spectra
  have : Quasicategory (spectrumDiagrams infinityCategoryOfSpaces.{u} : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u + 1}))
  have hX := FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan.{u}
  have h₀ : ∃ t, IsHomTerminal infinityCategoryOfSpaces.{u} t := ⟨_, isHomTerminal_pt⟩
  obtain ⟨ψ, -, hψ⟩ := exists_map_spectrumObjects hX
  have hψ := isEquivalence_of_trivialFibration ψ hψ
  obtain ⟨_, hS⟩ := exists_isPresentable_spectra.{u}
  have hD : IsStableCategory (spectrumDiagrams infinityCategoryOfSpaces.{u} : SSet.{u + 1}) := by
    obtain ⟨_, _, G, h₁, h₂⟩ := id hψ
    exact isStableCategory_of_isEquivalence (F := G)
      ⟨inferInstance, inferInstance, ψ, h₂.symm, h₁.symm⟩
      FoundationalLemmas.StableSpectra.isStableCategory
  have h := isEquivalence_evalAt_rightExactFunctors isPointedSphere_pointedTwoPoints
    (hψ.isPresentable_iff.2 hS) hD.exists_zero
  rw [← excSpectrumObjects_eq_rightExactFunctors hD] at h
  obtain ⟨e, he, he'⟩ := exists_isEquivalence_spectrumObjects_excZero hX h₀
    (isStableCategory_excSpectrumObjects hX h₀) h
  exact ⟨e, he, fun K hK => ((areNaturallyEquivalent_evalAt_of_isPointedSphere hK
    isPointedSphere_pointedTwoPoints).comp_left (e ≫ Subcomplex.ι _)).trans he'⟩

end InfinityFoundations
