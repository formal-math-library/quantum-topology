import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramSquares

/-!
# Maps out of a diagram with a coreflective part

A part of a diagram of classical points included by a left adjoint has the same sections, so the
same maps out of what it generates: on every fibre restriction to it is a weak equivalence.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_precomp`
* `LanglandsSpectral.isWeakEquivalence_fibre_diagramRestrict_of_adjunction`
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (overFibreMap leftFibrations)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace LanglandsSpectral

/-- A map of left fibrations along which maps into left fibrations restrict by weak equivalences
gives weak equivalences on the fibres of mapping objects. -/
theorem isWeakEquivalence_fibre_precomp {S : SSet.{u}} [SSet.Quasicategory S] {W N N' : Over S}
    (s : S _⦋0⦌) (hW : leftFibrations W.hom) (hN : leftFibrations N.hom)
    (hN' : leftFibrations N'.hom) (f : N' ⟶ N)
    (h : ∀ V : Over S, leftFibrations V.hom →
      IsWeakEquivalence (mapOver.precomp f.left (Over.w f) V.hom)) :
    IsWeakEquivalence (overFibreMap (precomp f W) s) := by
  have hsq := (h _ (mappingFibration.leftFibrations_hom (N := Over.mk (sliceEnd s)) hW)).comp
    (isWeakEquivalence_sliceMapsToPairs W s hN')
  rw [sliceMapsToPairs_natural] at hsq
  have hp := (isWeakEquivalence_fibreToPairs W s N).comp
    (HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_sliceMapsToPairs W s hN) hsq)
  rw [← fibreToPairs_natural] at hp
  exact HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_fibreToPairs W s N') hp

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J']
  {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X}

omit [CharZero k] in
/-- **A coreflective part of a diagram has the same maps out.** -/
theorem isWeakEquivalence_fibre_diagramRestrict_of_adjunction (Z : Prestack k) {Φ : J' ⥤ J}
    {R : J ⥤ J'} (adj : Φ ⊣ R) (h : Φ ⋙ F = F')
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (diagramRestrict Z Φ h) s) := by
  have := animatedAlgebras.quasicategory k
  subst h
  refine isWeakEquivalence_fibre_precomp s Z.property (leftFibrations_diagramSupport F)
    (leftFibrations_diagramSupport (Φ ⋙ F)) _ fun V hV => ?_
  have hloc := isLocalAlong_nerveMap_of_adjunction adj (diagramNerve F) hV
  have := hV.kanComplex_mapOver (Over.mk (diagramNerve F)).hom
  have := hV.kanComplex_mapOver (Over.mk (nerveMap Φ ≫ diagramNerve F)).hom
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence]
    at hloc
  have hs : IsWeakEquivalence (sectionsRestrict (F := F) V Φ (rfl : _ = Φ ⋙ F)) := hloc
  have hn := toDiagramSections_natural (F := F) V Φ (rfl : _ = Φ ⋙ F)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_toDiagramSections (Φ ⋙ F) hV) ?_
  rw [hn]
  exact (isWeakEquivalence_toDiagramSections F hV).comp hs

end LanglandsSpectral

end
