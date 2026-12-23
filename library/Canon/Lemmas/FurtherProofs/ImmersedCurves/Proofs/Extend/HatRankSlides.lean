/-
Handleslides of based diagrams keep the dimension of the hat homology modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinSlide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.ThinSlide
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Slide.MiddleCycle

/-!
# Handleslides keep the dimension of the hat homology

A thin slide off a witness at the basepoints is matched, and the top of its middle pair is a
cycle, so it keeps the dimension of the hat homology modulo two; with isotopies this gives all
handleslides off the basepoints.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.hasSameHatRank_of_upperSlide`: handleslides.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

/-- **Thin slides** keep the dimension. -/
theorem isThinSlideInvariant_hasSameHatRank : IsThinSlideInvariant HasSameHatRank := by
  intro D K B a ha hcore hx T hwK _ hTK harc hcorners hthin hwit
  have hcoreK : Disjoint K (circleSet B.coreCurve) := disjoint_iUnion_right.2 fun l => by
    rw [B.range_coreCurve l]
    refine disjoint_left.2 ?_
    rintro x hxK ⟨θ, rfl⟩
    exact B.isBandFamily_shell.notMem l (θ, 0) (by simp) hxK
  let D₀ := withCircles ha hcore hx
  have hb : IsDiagramFamily D₀ B.coreCurve :=
    ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
  obtain ⟨ν, hν⟩ := (Slide.eventually_isThinMatched (D := D₀) B hwK hTK hb hx
    (hwit _ hcore hcoreK) harc hcorners (U := fun _ => univ) fun _ _ => univ_mem).exists
  obtain ⟨η, P, -, hm⟩ := hν.exists
  have hc' : IsDiagramFamily D (FarFloer.Signs.thinFamily B ν η) := hthin ν η P
  have hc : IsDiagramFamily D₀ (FarFloer.Signs.thinFamily B ν η) :=
    ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩
  obtain ⟨hac, hbc, h3, E, _, e, hm⟩ := hm hc (hwit _ hc' (disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm))
  refine ⟨ν, η, P, hc', hac, isMoveRelation_hasSameHatRank.symm (hasSameHatRank_of_matched
    hm.admissible ⟨_, hm.top⟩ (fun A O hO => ?_) e (fun Δ => hm.units Δ 1 le_rfl) hm.unitsPair
    hm.acyclic)⟩
  obtain ⟨J, hJ, hp, hz, hr⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (NearlySymmetricData.HoldsForGenericPath.and
      (Slide.holdsForGenericPath_hatDifferential_thin_eq_zero (D := D₀) P hwK hb hc hbc
        (hm.admissible.pair (show (1 : Fin 3) ≠ 2 by decide)) A)
      (holdsForGenericPath_isRegularBothWays A)) hO
  exact ⟨J, hJ, hp, hr, hz _⟩

/-- **A slide of an upper circle keeps the dimension of the hat homology.** -/
theorem hasSameHatRank_of_upperSlide {D : BasedDiagram} {a c : Fin D.d → Circle → D.Surface}
    (hD : D.IsAdmissible) (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) (hP : (withCircles ha hc hx).IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ D.lower))
    (hu : IsSmoothHandleslide (range D.w) c D.upper) :
    HasSameHatRank (withCircles ha hc hx) D :=
  isMoveRelation_hasSameHatRank.of_upperSlide isTranslateInvariant_hasSameHatRank
    isFingerInvariant_hasSameHatRank
    (isSlideInvariant_of_thin isMoveRelation_hasSameHatRank isThinSlideInvariant_hasSameHatRank)
    hD ha hc hx hP hl hu

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
