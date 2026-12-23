import Canon.Lemmas.LanglandsSpectral.SL.AtlasAccessible
import Canon.Lemmas.FurtherNotions.AffineLine.Line
import Canon.Lemmas.FurtherNotions.AffineLine.PolynomialPoints
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance
import Canon.Lemmas.FurtherNotions.FilteredAlgebras.TruncatedColimits

/-!
# Points of affine spaces over filtered colimits of algebras

The values of animated algebras commute with filtered colimits of truncated algebras, and the point
is a compact space.  So over any ground ring the affine line and the spectra of polynomial algebras
in finitely many variables take filtered colimits of truncated algebras to colimits.

## Main results

* `FurtherNotions.preservesFilteredColimitsOfTruncated_affineLine`: the affine line.
* `FurtherNotions.preservesFilteredColimitsOfTruncated_affineSpace`: spectra of polynomial algebras.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat InfinityFoundations DerivedGeometry
open DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The points of the value at some variables take filtered colimits of truncated algebras to
colimits. -/
theorem preservesFilteredColimitsOfTruncated_of_isPullback {a : PolynomialAlgebraCat k}
    {Y : Prestack k} {g : Y.points ⟶ altSliceUnder kanComplexNerve.point.{u}}
    (sq : IsPullback g Y.proj pointedSpacesProjection (animatedValue k a)) (n : ℕ) :
    PreservesFilteredColimitsOfTruncated n Y := by
  intro J _ _ h x hh
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have := small_nerve_asSmall.{u} J
  obtain ⟨s, hs, hsp⟩ := exists_slice_vertex (kanComplexNerve.point.{u})
  have hw := LanglandsSpectral.isWeakEquivalence_start_of_isCardinalCompact
    (isCardinalFiltered_aleph0_nerve (C := AsSmall.{u + 1} J))
    (isColimitCocone_comp_evalAt_of_truncated hh (opVertex a))
    (altSlice.leftFibrations_forget _) hs (hsp.symm ▸ isCardinalCompact_point)
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart Y (h ≫ (truncated n).ι) rfl).1 ?_)
  refine (isWeakEquivalence_fst_iff_of_isPullback ((IsPullback.of_hasPullback Y.proj
    (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ h ≫ (truncated n).ι)).paste_horiz sq)
      (IsPullback.of_hasPullback _ ι₀)).1 ?_
  have e : (snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ h ≫ (truncated n).ι) ≫ animatedValue k a =
      snd (Δ[0] : SSet.{u + 1}) _ ▷ Δ[1] ≫ (h ≫ (truncated n).ι ≫ animatedAlgebras.ι k) ≫
        evalAt infinityCategoryOfSpaces.{u} (opVertex a) := by
    simp only [Category.assoc, animatedValue]
  rw [e]
  exact hw

/-- **The affine line takes filtered colimits of truncated algebras to colimits.** -/
theorem preservesFilteredColimitsOfTruncated_affineLine (n : ℕ) :
    PreservesFilteredColimitsOfTruncated n (affineLine k) :=
  preservesFilteredColimitsOfTruncated_of_isPullback (affineLine.isPullback k) n

variable (k) in
/-- **Affine spaces take filtered colimits of truncated algebras to colimits.** -/
theorem preservesFilteredColimitsOfTruncated_affineSpace (m n : ℕ) :
    PreservesFilteredColimitsOfTruncated n
      (Spec (ofAlgebra (k := k) (MvPolynomial (Fin m) k))) := by
  let Y : Prestack k := ⟨Over.mk (pullback.snd pointedSpacesProjection.{u} (animatedValue k ⟨m⟩)),
    have := kanComplexNerve_isQuasicategory.{u}
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
      (altSlice.leftFibrations_forget _)⟩
  have sq : IsPullback _ Y.proj _ _ := IsPullback.of_hasPullback _ _
  obtain ⟨f, hf⟩ := exists_isEquivalence_spec_polynomials (Y := Y) sq
  exact DerivedAlgebras.preservesFilteredColimitsOfTruncated_of_isEquivalence f hf
    (preservesFilteredColimitsOfTruncated_of_isPullback (Y := Y) sq n)

end FurtherNotions
