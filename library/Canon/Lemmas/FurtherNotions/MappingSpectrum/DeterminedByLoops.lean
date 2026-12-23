import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# Exact functors to spectra are determined by their infinite loop spaces

Composition with `Ω^∞` identifies the exact functors from a stable infinity-category to spectra
with the left exact functors to spaces.  So a functor of two variables to spectra that is exact in
the second one is determined, up to natural equivalence, by its composite with `Ω^∞`.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main results

* `FurtherNotions.MappingSpectrum.exists_isEquivalence_leftExact`
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_comp`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (curry uncurry)
open InfinityCat InfinityFoundations
open CobordismGeneral.Localisation (natEquiv_uncurry)

namespace FurtherNotions.MappingSpectrum

/-- **`Ω^∞` identifies exact functors to spectra with left exact functors to spaces.** -/
theorem exists_isEquivalence_leftExact {C : SSet.{w + 1}} (hC : IsStableCategory C) :
    ∃ R : (rightExactFunctors C spectra.{w} : SSet.{w + 1}) ⟶
        (InfinityCat.fullSubcomplex ((ihom C).obj kanComplexNerve.{w})
          {G | SSet.IsLeftExact (SSet.homOfVertex G)} : SSet.{w + 1}),
      R ≫ (InfinityCat.fullSubcomplex ((ihom C).obj kanComplexNerve.{w})
          {G | SSet.IsLeftExact (SSet.homOfVertex G)}).ι =
        (rightExactFunctors C spectra.{w}).ι ≫ (ihom C).map omegaInfinity.{w} ∧
        InfinityCat.IsEquivalence R := by
  have hSp := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  have := hC.quasicategory
  have := hSp.quasicategory
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have hS := FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan.{w}
  have : Quasicategory (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨ψ, hψ, hψlift⟩ := exists_map_spectrumObjects hS
  have hψe : InfinityCat.IsEquivalence (Y := spectra.{w}) ψ :=
    InfinityCat.isEquivalence_of_trivialFibration (Y := spectra.{w}) ψ hψlift
  obtain ⟨s, -, hs, -⟩ := InfinityCat.exists_section_homotopy_over (Y := spectra.{w}) ψ hψlift
  have hse : InfinityCat.IsEquivalence s :=
    hψe.of_comp_right (by rw [hs]; exact InfinityCat.isEquivalence_identity _)
  have hD : IsStableCategory (spectrumDiagrams kanComplexNerve.{w} : SSet.{w + 1}) :=
    InfinityCat.isStableCategory_of_isEquivalence hse hSp
  obtain ⟨R₀, hR₀, hR₀e⟩ :=
    exists_isEquivalence_leftExact_evalAt hS ⟨_, isHomTerminal_pt⟩ hD hC
  obtain ⟨P, hP, hPe⟩ := InfinityCat.exists_isEquivalence_rightExactFunctors_map (W := C) hse
  refine ⟨P ≫ R₀, ?_, hPe.comp hR₀e⟩
  rw [Category.assoc, hR₀, reassoc_of% hP, ← Functor.map_comp]
  refine congrArg ((rightExactFunctors C spectra.{w}).ι ≫ (ihom C).map ·) ?_
  rw [← hψ, ← Category.assoc]
  exact (congrArg (· ≫ _) hs).trans (Category.id_comp _)

/-- **A functor to spectra that is exact in the second variable is determined by its composite
with `Ω^∞`.** -/
theorem areNaturallyEquivalent_of_comp {T W : SSet.{w + 1}}
    (hW : IsStableCategory W) {m m' : T ⊗ W ⟶ spectra.{w}}
    (hm : ∀ t : T _⦋0⦌, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ m))
    (hm' : ∀ t : T _⦋0⦌, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ m'))
    (h : AreNaturallyEquivalent (m ≫ omegaInfinity.{w}) (m' ≫ omegaInfinity.{w})) :
    AreNaturallyEquivalent m m' := by
  have hSp := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  have := hW.quasicategory
  have := hSp.quasicategory
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨R, hR, -, -, G, hG, -⟩ := exists_isEquivalence_leftExact hW
  have hX : ∀ {n : T ⊗ W ⟶ spectra.{w}},
      (∀ t : T _⦋0⦌, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ n)) →
        Subcomplex.range (curry ((β_ W T).hom ≫ n)) ≤ rightExactFunctors W spectra.{w} :=
    fun hn => range_le_fullSubcomplex _ fun t => by
      change SSet.IsRightExact (homOfVertex _)
      rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry, ← Category.assoc, lift_braiding_hom]
      exact hn t
  let f := Subcomplex.lift _ (hX hm)
  let f' := Subcomplex.lift _ (hX hm')
  have hf : ∀ {n : T ⊗ W ⟶ spectra.{w}} (hn : Subcomplex.range (curry ((β_ W T).hom ≫ n)) ≤
      rightExactFunctors W spectra.{w}),
      (Subcomplex.lift _ hn ≫ R) ≫ (InfinityCat.fullSubcomplex _ _).ι =
        curry ((β_ W T).hom ≫ n ≫ omegaInfinity.{w}) := fun hn => by
    rw [Category.assoc, hR, Subcomplex.lift_ι_assoc, ← MonoidalClosed.curry_natural_right,
      Category.assoc]
  have h₁ : AreNaturallyEquivalent (f ≫ R) (f' ≫ R) := areNaturallyEquivalent_of_comp_ι (by
    rw [hf, hf]
    exact (h.comp_left _).curry_congr)
  have h₂ : AreNaturallyEquivalent f f' := by
    have := InfinityCat.quasicategory_fullSubcomplex (X := (ihom W).obj spectra.{w})
      {F | SSet.IsRightExact (homOfVertex F)}
    have e := hG.comp_left f
    have e' := hG.comp_left f'
    rw [Category.comp_id, ← Category.assoc] at e e'
    exact (e.trans (h₁.comp_right G)).trans e'.symm
  have h₃ := h₂.comp_right (rightExactFunctors W spectra.{w}).ι
  rw [Subcomplex.lift_ι, Subcomplex.lift_ι, areNaturallyEquivalent_iff_natEquiv] at h₃
  have h₄ := natEquiv_uncurry h₃
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    ← areNaturallyEquivalent_iff_natEquiv] at h₄
  simpa using h₄.comp_left (β_ W T).inv

end FurtherNotions.MappingSpectrum
