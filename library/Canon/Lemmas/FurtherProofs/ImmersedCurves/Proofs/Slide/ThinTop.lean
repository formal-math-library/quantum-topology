/-
Lemmas only: the top of a thin slide with pushed left circles is a cycle on the glued surface.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Family.LocalEquivalence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.GluedFrame
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Slide.MiddleCycle

/-!
# The top of a thin slide on the glued surface

In the glued frame of a thin slide the middle family is the cores and the last one the thin
family, so all generators of this pair are cycles at generic paths.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.ThinTop`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.exists_cycle_thinTop`: regular paths at which they are, near
  any given one.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FarFloer.Based (AnalyticData NearlySymmetricData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Slide

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- **Every generator of the middle pair is a cycle** at regular paths as near any path of the
data as wanted: the cores of a slide and its thin family, each with the left circles pushed along
bands by small different slopes. -/
theorem exists_cycle_thinTop {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {K : Set (GluedSurface L H)} (hK : fixedSide L H ⊆ K)
    {B : SlideFrame (GluedSurface L H) H.genus K} {ν η : ℝ} (P : IsThinParam B ν η) {v v' : ℝ}
    (hv : |v| ≤ 1 / 2) (hne : v ≠ v') (hη : |v' - v| ≤ η / 2)
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v B.coreCurve)}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' (thinFamily B ν η))}
    {hxx : CurveFamily.Crosses (pushedWith L H GB v B.coreCurve)
      (pushedWith L H GB v' (thinFamily B ν η))}
    (hadm : (withCircles hd hd' hxx).IsAdmissible)
    (E : AnalyticData (withCircles hd hd' hxx)) (θ : (withCircles hd hd' hxx).Generator)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)} (hJ₀ : E.IsPath J₀)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))} (hO : O ∈ 𝓝 J₀) :
    ∃ J ∈ O, E.IsPath J ∧ IsRegularBothWays (withCircles hd hd' hxx) J ∧
      (withCircles hd hd' hxx).hatDifferential J (Finsupp.single θ 1) = 0 := by
  obtain ⟨B', P', hcore, hthin⟩ := exists_gluedFrame hGL hK (empty_subset K) le_rfl
    (fun _ _ _ => notMem_empty _) P hv hne (by linarith) hd
  revert E θ hJ₀
  revert hadm
  revert hd hd' hxx
  rw [← hcore, ← hthin]
  intro hd hd' hxx hadm E θ hJ₀
  have hw : range (gluedBased L H).w ⊆ range (gluedBased L H).w ∪ ∅ := subset_union_left
  obtain ⟨J, hJ, hp, hz, hr⟩ := E.toNearlySymmetricData.exists_generic_near
    (NearlySymmetricData.HoldsForGenericPath.and
      (holdsForGenericPath_hatDifferential_thin_eq_zero (D := gluedBased L H) P' hw hd hd' hxx
        hadm E) (holdsForGenericPath_isRegularBothWays E)) hJ₀ hO
  exact ⟨J, hJ, hp, hr, hz θ⟩

end FloerTheory.BorderedUniqueness.Slide

end FurtherProofs.ImmersedCurves
