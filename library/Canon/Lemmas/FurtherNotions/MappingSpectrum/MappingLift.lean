import Canon.InfinityCat.MappingSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.Stable.ExactLiftSpectra
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact
import Canon.Lemmas.Quasicategory.LeftExactTerminal

/-!
# Mapping spectrum functors of stable infinity-categories exist

The mapping spaces of a stable infinity-category preserve finite limits in each variable, so a
mapping space functor lifts along `Ω^∞` to a functor to spectra that is exact in each variable.

See more: Gaitsgory–Rozenblyum, Chapter 1, §7.2; Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main results

* `FurtherNotions.MappingSpectrum.exists_comp_omegaInfinity_eq`: every mapping space functor lifts.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityFoundations

namespace FurtherNotions.MappingSpectrum

/-- A left exact map carries pullback squares to pullback squares. -/
theorem isPullbackSquare_comp {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
    (hF : SSet.IsLeftExact F) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare, ← opSquare_comp, isPushoutSquare_iff_squareSpan]
  rw [isPullbackSquare_iff_opSquare, isPushoutSquare_iff_squareSpan] at hz
  have h := (isRightExact_iff_isColimitCocone _).1 hF _ _ _ hz
  simp only [Category.assoc] at h
  exact h

/-- **Every mapping space functor of a stable infinity-category is `Ω^∞` of a mapping spectrum
functor.** -/
theorem exists_comp_omegaInfinity_eq {C : SSet.{w + 1}} (hC : IsStableCategory C)
    {F : C.op ⊗ C ⟶ kanComplexNerve.{w}} (hF : IsClassifiedBySpaces (SSet.twistedDiagonal C) F) :
    ∃ m : C.op ⊗ C ⟶ spectra.{w}, IsMappingSpectrumFunctor m ∧ m ≫ omegaInfinity.{w} = F := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨m, hm, hmW, hmT⟩ := exists_exactLift_spectrumObjects
    FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan
    FoundationalLemmas.StableSpectra.isStableCategory (isStableCategory_op hC) hC F
    (fun t z hz => by
      have h := (isLeftExact_mapsFrom hF t).isHomTerminal_app hz.2
      rwa [show (lift (SSet.const (X := C) t) (𝟙 C) ≫ F).app _ z =
          F.app _ ((SSet.const (X := C) t).app _ z, z) from rfl, SSet.const_app_vertex] at h)
    (fun t z => isPullbackSquare_comp (isLeftExact_mapsFrom hF t) z)
    (fun z d hz => by
      have h := (isLeftExact_mapsInto hF d).isHomTerminal_app hz.2
      rwa [show (lift (𝟙 C.op) (SSet.const (X := C.op) d) ≫ F).app _ z =
          F.app _ (z, (SSet.const (X := C.op) d).app _ z) from rfl, SSet.const_app_vertex] at h)
    fun d z => isPullbackSquare_comp (isLeftExact_mapsInto hF d) z
  have hm' : m ≫ omegaInfinity.{w} = F := hm
  exact ⟨m, ⟨hmT, hmW, hC, hm' ▸ hF⟩, hm'⟩

/-- **A stable infinity-category with few twisted arrows between given simplices has a mapping
spectrum functor.** -/
theorem exists_isMappingSpectrumFunctor {C : SSet.{w + 1}} (hC : IsStableCategory C)
    (hs : ∀ (d : SimplexCategoryᵒᵖ) (t : (C.op ⊗ C).obj d),
      Small.{w} {x : (edgewiseSubdivision.obj C).obj d // C.twistedDiagonal.app d x = t}) :
    ∃ m : C.op ⊗ C ⟶ spectra.{w}, IsMappingSpectrumFunctor m := by
  have := hC.quasicategory
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensorObj _ _
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces (SatakeTheory.leftFibrations_twistedDiagonal C) hs
  obtain ⟨m, hm, -⟩ := exists_comp_omegaInfinity_eq hC hF
  exact ⟨m, hm⟩

end FurtherNotions.MappingSpectrum
