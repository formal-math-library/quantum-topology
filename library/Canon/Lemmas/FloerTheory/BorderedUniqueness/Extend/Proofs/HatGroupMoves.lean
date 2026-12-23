/-
Isotopies and handleslides of based diagrams with one basepoint keep the hat groups.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideInvariance
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws

/-!
# Moves that keep the hat groups

Admissible based diagrams with one basepoint on one surface have the same hat groups when their
families are carried into one another by isotopies off the basepoint, or when the upper family is
carried by a handleslide off it and the lower one has the same circles.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Sections 7 and 9.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.hasSameHatGroups_of_isotopic`: isotopies.
* `FloerTheory.BorderedUniqueness.Extend.hasSameHatGroups_of_upperSlide`: handleslides.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FarFloer
open FarFloer.Based FarFloer.Based.Isotopy

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The moves of admissible based diagrams with one basepoint keep the hat groups. -/
theorem moves_hatGroups :
    IsMoveRelation (OneBasepoint HasSameHatGroups) ∧
      IsTranslateInvariant (OneBasepoint HasSameHatGroups) ∧
      IsFingerInvariant (OneBasepoint HasSameHatGroups) ∧
      IsSlideInvariant (OneBasepoint HasSameHatGroups) := by
  have hbase : ∀ {N : Based.MultiDiagram 3} (Δ : Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
      (by decide)
  have hR := isMoveRelation_hasSameHatGroups (hasSameHatGroups_of_isPointedDiffeomorphism
    (fun _ hP => hasSameHatGroups_self hP)
    fun _ _ F hD t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD)
  have htr := isTranslateInvariant_hasSameHatGroups hR (fun _ hP => hasHatSquareZero hP)
    fun _ _ => hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
        (by decide)
  have hfi := isFingerInvariant_hasSameHatGroups (fun _ hP => hasSameHatGroups_self hP)
    (fun _ hP => hasHatSquareZero hP) fun _ _ _ _ _ _ _ _ _ hQ hwit hG W =>
      hasHatFingerMaps_of_signedEnds hbase hasHatSignedEnds hQ hwit hG W
  exact ⟨hR.oneBasepoint, htr, hfi, isSlideInvariant_of_isotopy hbase hasHatSignedEnds hR htr hfi⟩

variable {D : BasedDiagram} {a c : Fin D.d → Circle → D.Surface}

/-- **Isotopic diagrams have the same hat groups.** -/
theorem hasSameHatGroups_of_isotopic (hk : D.k = 1) (hD : D.IsAdmissible)
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hP : (withCircles ha hc hx).IsAdmissible)
    (hl : IsSmoothCircleIsotopy (range D.w) D.lower a)
    (hu : IsSmoothCircleIsotopy (range D.w) D.upper c) :
    HasSameHatGroups D (withCircles ha hc hx) :=
  (moves_hatGroups.1.of_isotopic moves_hatGroups.2.1 moves_hatGroups.2.2.1 hD ha hc hx hP hl hu).2
    hk

/-- **A slide of an upper circle keeps the hat groups.** -/
theorem hasSameHatGroups_of_upperSlide (hk : D.k = 1) (hD : D.IsAdmissible)
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    (hP : (withCircles ha hc hx).IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ D.lower))
    (hu : IsSmoothHandleslide (range D.w) c D.upper) :
    HasSameHatGroups (withCircles ha hc hx) D :=
  (moves_hatGroups.1.of_upperSlide moves_hatGroups.2.1 moves_hatGroups.2.2.1 moves_hatGroups.2.2.2
    hD ha hc hx hP hl hu).2 hk

end FloerTheory.BorderedUniqueness.Extend

end
