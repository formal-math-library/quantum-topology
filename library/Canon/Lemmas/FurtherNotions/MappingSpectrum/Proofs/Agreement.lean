import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.Existence
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.OfInnerHom
import Canon.Lemmas.FurtherNotions.MappingSpectrum.Proofs.Unique

/-!
# Mapping spectra are relative inner Homs

Let spectra act on a stable infinity-category `C`, by `a : Sp × C ⟶ C`, with colimits preserved in
each variable and with the sphere as unit.  A functor `m : Cᵒᵖ × C ⟶ Sp` is a mapping spectrum
functor, that is, exact in each variable and a mapping space functor after `Ω^∞`, exactly when it
is the relative inner Hom of `a`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Sections 3.6.1 and 6.2.10.

## Main results

* `FurtherNotions.IsRelativeInnerHom.of_areNaturallyEquivalent`: invariance.
* `FurtherNotions.isMappingSpectrumFunctor_iff_isRelativeInnerHom`: the theorem.
-/

universe w

open CategoryTheory MonoidalCategory SSet Simplicial Opposite
open InfinityCat InfinityFoundations

namespace FurtherNotions

variable {U C D : SSet.{w + 1}}

/-- The ends of the maps into equivalent functors are equivalent. -/
theorem areNaturallyEquivalent_relativeHomEnds {m m' : C.op ⊗ D ⟶ U}
    (h : AreNaturallyEquivalent m m') :
    AreNaturallyEquivalent (relativeHomEnds m) (relativeHomEnds m') :=
  AreNaturallyEquivalent.prod_lift (areNaturallyEquivalent_refl _) (h.comp_left _)

/-- A functor that is naturally equivalent to a relative inner Hom is one. -/
theorem IsRelativeInnerHom.of_areNaturallyEquivalent [Quasicategory U] [Quasicategory C]
    [Quasicategory D] {a : U ⊗ C ⟶ D} {m m' : C.op ⊗ D ⟶ U} (hm : IsRelativeInnerHom a m)
    (h : AreNaturallyEquivalent m m') : IsRelativeInnerHom a m' := by
  obtain ⟨χ, hχ⟩ := hm
  have : Quasicategory U.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (U ⊗ C).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory ((U ⊗ C).op ⊗ D) := quasicategory_tensor
  have hU : SSet.leftFibrations U.twistedDiagonal :=
    SSet.TwistedArrow.leftFibrations_twistedDiagonal U
  obtain ⟨e, he, -⟩ := hU.isCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent
    (areNaturallyEquivalent_relativeHomEnds h) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _)
  exact ⟨χ ≫ e, hχ.trans_of_leftFibrations (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (SSet.TwistedArrow.leftFibrations_twistedDiagonal D)) (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hU) he⟩

/-- **Mapping spectra are relative inner Homs.**  For a stable infinity-category on which spectra
act, with the sphere as unit, the mapping spectrum functors are the relative inner Homs. -/
theorem isMappingSpectrumFunctor_iff_isRelativeInnerHom (hC : IsStableCategory C)
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}} (hL : IsLeftAdjoint L omegaInfinity.{w})
    {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : IsUnitConstraint (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) a η)
    {m : C.op ⊗ C ⟶ spectra.{w}} : IsMappingSpectrumFunctor m ↔ IsRelativeInnerHom a m := by
  refine ⟨fun hm => ?_, isMappingSpectrumFunctor_of_isRelativeInnerHom hC hL ha hη⟩
  have := hC.quasicategory
  have : Quasicategory spectra.{w} := quasicategory_spectra
  obtain ⟨_, hS⟩ := exists_isPresentable_spectra.{w}
  obtain ⟨m', hm'⟩ := exists_isRelativeInnerHom hS hm.2.2.2 a ha.1
  exact hm'.of_areNaturallyEquivalent (areNaturallyEquivalent_of_isMappingSpectrumFunctor hC
    (isMappingSpectrumFunctor_of_isRelativeInnerHom hC hL ha hη hm') hm)

end FurtherNotions
