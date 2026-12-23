import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.SpectrumDiagramSwap

/-!
# Spectrum objects as reduced excisive functors

Let `X` be a quasicategory with pullbacks and a terminal object, and `J` a simplicial set such that
the reduced excisive functors from `J` to `X` form a stable `∞`-category.  Then these are their own
spectrum objects, which are the reduced excisive functors from `J` to the spectrum objects of `X`.
If evaluation at a vertex `K` of `J` is an equivalence from these to the spectrum objects of `X`,
then the spectrum objects of `X` are the reduced excisive functors from `J` to `X`, and the first
term of a spectrum object is the value at `K`.

See more: Lurie, *Higher algebra*, Propositions 1.4.2.21 and 1.4.2.24 and Remark 1.4.2.25.

## Main results

* `InfinityCat.exists_isEquivalence_spectrumObjects_excZero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations

namespace InfinityCat

variable {J X : SSet.{u}} [Quasicategory X]
  (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
    ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsHomTerminal X z)
include hX h₀

/-- **Spectrum diagrams of reduced excisive functors** are reduced excisive functors to spectrum
diagrams. -/
theorem exists_isIso_spectrumDiagrams_excZero :
    ∃ φ : (spectrumDiagrams (excZero J X : SSet.{u}) : SSet.{u}) ⟶
        (excZero J (spectrumDiagrams X : SSet.{u}) : SSet.{u}),
      IsIso φ ∧ ∀ b, (φ ≫ (excZero J _).ι ≫ evalAt _ b) ≫ (spectrumDiagrams X).ι =
        (spectrumDiagrams _).ι ≫ (ihom _).map ((excZero J X).ι ≫ evalAt X b) := by
  have : Quasicategory (spectrumDiagrams X : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  rw [excZero_eq_pullbackDiagrams (X := (spectrumDiagrams X : SSet.{u})),
    excZero_eq_pullbackDiagrams (X := X), spectrumDiagrams_eq_pullbackDiagrams (S := X),
    spectrumDiagrams_eq_pullbackDiagrams]
  exact exists_isIso_pullbackDiagrams hX h₀

/-- **Spectrum objects are reduced excisive functors**, if the latter form a stable `∞`-category and
those to spectrum diagrams are determined by their value at `K`. -/
theorem exists_isEquivalence_spectrumObjects_excZero
    (hE : IsStableCategory (excZero J X : SSet.{u})) {K : J _⦋0⦌}
    (hK : IsEquivalence ((excZero J (spectrumDiagrams X : SSet.{u})).ι ≫ evalAt _ K)) :
    ∃ e : (spectra.objects (pointedObjectCategory X : SSet.{u}) : SSet.{u}) ⟶
        (excZero J X : SSet.{u}), IsEquivalence e ∧
      AreNaturallyEquivalent (e ≫ (excZero J X).ι ≫ evalAt X K)
        ((spectra.objects (pointedObjectCategory X : SSet.{u})).ι ≫
          evalAt _ (staircaseVertex 0) ≫ pointedObjectCategory.forget X) := by
  obtain ⟨φ, _, hφ⟩ := exists_isIso_spectrumDiagrams_excZero (J := J) hX h₀
  obtain ⟨ψ, hψ, hψ'⟩ := exists_map_spectrumObjects hX
  have := hE.quasicategory
  have hq (Y : SSet.{u}) [Quasicategory Y] : Quasicategory (spectrumDiagrams Y : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  have := hq X
  have := hq (excZero J X : SSet.{u})
  have : Quasicategory (pointedObjectCategory X : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have : Quasicategory (spectra.objects (pointedObjectCategory X : SSet.{u}) : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  have h₁ := isEquivalence_of_trivialFibration _ (hasLiftingProperty_spectrumDiagrams_of_stable hE)
  have h₂ : IsEquivalence (φ ≫ ((excZero J _).ι ≫ evalAt _ K) ≫ ψ) :=
    (isEquivalence_of_isIso φ).comp (hK.comp (isEquivalence_of_trivialFibration _ hψ'))
  obtain ⟨hW, hS, G, e₁, e₂⟩ := id h₂
  refine ⟨G ≫ (spectrumDiagrams _).ι ≫ evalAt _ _, IsEquivalence.comp
    ⟨hS, hW, _, e₂.symm, e₁.symm⟩ h₁, ?_⟩
  have h₃ := congrArg (· ≫ evalAt X ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
    (staircaseToBand.app _ (staircaseVertex 0)))) (hφ K)
  have h₄ := e₂.comp_right ((spectra.objects (pointedObjectCategory X : SSet.{u})).ι ≫
    evalAt _ (staircaseVertex 0) ≫ pointedObjectCategory.forget X)
  simp only [Category.assoc, Category.id_comp, map_comp_evalAt, ← hψ] at h₃ h₄ ⊢
  rwa [h₃] at h₄

end InfinityCat
