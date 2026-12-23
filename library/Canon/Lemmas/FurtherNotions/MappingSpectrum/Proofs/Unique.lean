import Canon.Bridge.Proofs.InfinityCat.Dualisable.OmegaInfinityExact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.InfinityCat.MappingSpectrum
import Canon.Lemmas.CobordismGeneral.Localisation.Components

/-!
# The mapping spectrum functor is unique

A functor of two variables to spectra that is exact in the second one is determined, up to natural
equivalence, by its composite with `Ω^∞`, because composition with `Ω^∞` identifies the exact
functors out of a stable `∞`-category with the left exact functors to spaces.  So any two mapping
spectrum functors of a stable `∞`-category are naturally equivalent.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main results

* `FurtherNotions.areNaturallyEquivalent_of_comp_omegaInfinity`
* `FurtherNotions.areNaturallyEquivalent_of_isMappingSpectrumFunctor`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (curry uncurry)
open InfinityCat InfinityFoundations
open CobordismGeneral.Localisation (natEquiv_uncurry)

namespace FurtherNotions

/-- **A functor to spectra that is exact in the second variable is determined by its composite
with `Ω^∞`.** -/
theorem areNaturallyEquivalent_of_comp_omegaInfinity {T W : SSet.{w + 1}}
    (hW : IsStableCategory W) {m m' : T ⊗ W ⟶ spectra.{w}}
    (hm : ∀ t : T _⦋0⦌, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ m))
    (hm' : ∀ t : T _⦋0⦌, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ m'))
    (h : AreNaturallyEquivalent (m ≫ omegaInfinity.{w}) (m' ≫ omegaInfinity.{w})) :
    AreNaturallyEquivalent m m' := by
  have hSp := isStableCategory_spectra.{w}
  have := hW.quasicategory
  have := hSp.quasicategory
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨R, hR, -, -, G, hG, -⟩ := exists_isEquivalence_omegaInfinity_leftExact hW hSp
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

/-- **Any two mapping spectrum functors of a stable ∞-category are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isMappingSpectrumFunctor {C : SSet.{w + 1}}
    (hC : IsStableCategory C) {m m' : C.op ⊗ C ⟶ spectra.{w}} (hm : IsMappingSpectrumFunctor m)
    (hm' : IsMappingSpectrumFunctor m') : AreNaturallyEquivalent m m' := by
  have := hC.quasicategory
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensor
  exact areNaturallyEquivalent_of_comp_omegaInfinity hC hm.2.1 hm'.2.1
    (areNaturallyEquivalent_iff_natEquiv.2 (hm.2.2.2.natEquiv hm'.2.2.2))

end FurtherNotions
