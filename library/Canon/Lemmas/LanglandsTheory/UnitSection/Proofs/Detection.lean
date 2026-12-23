import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack
import Canon.Lemmas.LanglandsTheory.UnitSection.Reach

/-!
# Pullback along the unit section detects on the unit locus

The unit section reaches the unit locus étale locally, so pullback of D-modules from the
sub-prestack of the unit locus to tuples of points is conservative and preserves the
totalisations it splits.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.UnitSection.unitSectionToLocus`: the unit section into the unit locus.

## Main results

* `LanglandsTheory.UnitSection.isConservative_dmodPullback_unitSectionToLocus`: it detects
  isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  HopfAlgebra DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsTheory.UnitSection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- The unit section, into the sub-prestack of the unit locus. -/
abbrev unitSectionToLocus :
    (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
      (restrictPoints (grassmannianGerbe k H X n)
        (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n))
        Kashiwara.locusPoints_of_hom).toBasedCategory :=
  (UnitLocus.cutOut_unitLocus k H X n).toLocusPoints (unitSection hH)
    fun e _ => unitSection_mem_unitLocus hH e

/-- The unit section reaches the sub-prestack of the unit locus smooth locally. -/
theorem exists_smooth_reach_unitSectionToLocus
    (A : (restrictPoints (grassmannianGerbe k H X n)
      (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n)) Kashiwara.locusPoints_of_hom).obj)
    (hA : IsReduced ((grassmannianGerbe k H X n).p.obj A.obj))
    (q : PrimeSpectrum ((grassmannianGerbe k H X n).p.obj A.obj)) :
    ∃ (e : (pointsStack X (ULift.{u} (Fin (n + 1)))).obj)
      (b : (restrictPoints (grassmannianGerbe k H X n)
        (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n)) Kashiwara.locusPoints_of_hom).obj)
      (m : A ⟶ b), Nonempty ((unitSectionToLocus hH).obj e ⟶ b) ∧
      ((grassmannianGerbe k H X n).p.map m.hom).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap
        ((grassmannianGerbe k H X n).p.map m.hom).hom.toRingHom) := by
  obtain ⟨e, b, m, ⟨g⟩, hm, hq⟩ := exists_smooth_reach_unitSection hH A.obj
    (((UnitLocus.cutOut_unitLocus k H X n).locusPoints_iff hA).1 A.property) q
  exact ⟨e, ⟨b, Kashiwara.locusPoints_of_hom m A.property⟩, ObjectProperty.homMk m,
    ⟨ObjectProperty.homMk g⟩, hm, hq⟩

/-- **Pullback along the unit section detects isomorphisms on the unit locus.** -/
theorem isConservative_dmodPullback_unitSectionToLocus :
    IsConservative (dmodPullback (unitSectionToLocus (X := X) (n := n) hH)) :=
  isConservative_dmodPullback_of_reached _ (exists_smooth_reach_unitSectionToLocus hH)

/-- **Pullback along the unit section preserves the totalisations it splits on the unit locus.** -/
theorem hasPreservedTotalization_dmodPullback_unitSectionToLocus
    (V : CosimplicialObjectIn (Prestack.QCoh (restrictPoints (grassmannianGerbe k H X n)
      (Kashiwara.locusPoints (UnitLocus.unitLocus k H X n))
      Kashiwara.locusPoints_of_hom).deRham : SSet.{u + 1}))
    (hV : IsFSplit (dmodPullback (unitSectionToLocus hH)) V) :
    HasPreservedTotalization (dmodPullback (unitSectionToLocus hH)) V :=
  hasPreservedTotalization_dmodPullback_of_reached _
    (exists_smooth_reach_unitSectionToLocus hH) V hV

end LanglandsTheory.UnitSection

end
