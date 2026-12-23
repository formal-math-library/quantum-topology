/-
Lemmas only: thin slides relate inner pairs with their outer generators.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideInvariance
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.PairBridge
import Canon.Lemmas.FloerTheory.SuturedRefined.Dual.Proofs.Selected
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.OuterPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Slide
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.ThinSlide

/-!
# Thin slides and the outer generators of inner pairs

The signed triangle maps of thin slides exist.  Hence, once the classes of the crossings are kept
by small thin slides, that is when realised pairs and outer generators correspond under short
translations and classes depend on the curves only, the relation of inner pairs with their outer
generators holds across one thin slide of the upper circles, and, on the interchanged pairs, of
the lower circles.

## Main results

* `FarFloer.Sutured.hasThinSlideMaps`: the triangle maps of thin slides.
* `FarFloer.Sutured.Nodes.isInnerThinSlideInvariant_outerRelated`: slides of the upper circles.
* `FarFloer.Sutured.Nodes.isInnerThinSlideInvariant_swapRel_outerRelated`: of the lower circles.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy)
open FloerAnalysis.Isotopy (IsCircleWitness)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Sutured

open Based in
/-- **The signed triangle maps of thin slides exist.** -/
theorem hasThinSlideMaps : HasThinSlideMaps := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hsys := Signs.hasTamedTriangleSystems
  have hends := hasHatSignedEnds
  have hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P := fun _ hP =>
    hasSameHatGroups_self hP
  have hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P := fun _ hP =>
    hasHatSquareZero hP
  have hR := isMoveRelation_hasSameHatGroups (hasSameHatGroups_of_isPointedDiffeomorphism hsame
    fun _ _ F hD t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD)
  have hbase : ∀ {N : Based.MultiDiagram 3} (Δ : Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide)
  have htr := Isotopy.isTranslateInvariant_hasSameHatGroups hR hsq fun _ _ =>
    Isotopy.hasHatTranslateMaps_of_signedEnds hends fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide)
  have hfi := isFingerInvariant_hasSameHatGroups hsame hsq
    fun _ _ _ _ _ _ _ _ _ hQ hwit hG W =>
      hasHatFingerMaps_of_signedEnds hbase hends hQ hwit hG W
  exact hasThinSlideMaps_of_counts hbase hends (hasThinMiddleCycles_of_invariance hR htr hfi)
    hasThinSlideCounts

namespace Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {L : Set D.Surface}
  {C : D.Capping L} {hs : 0 < D.size} {S : DecomposingSurface γ}

/-- Thin families that avoid the set around the cap give inner pairs. -/
private theorem isInnerPair_thinFamily {K : Set C.Closed}
    {B : SlideFrame C.Closed D.size K} {a : Fin D.size → Circle → C.Closed} {T : Set C.Closed}
    (hXK : C.map.targetᶜ ⊆ K) (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, B.coreCurve))
    (hwit : ∀ c, IsDiagramFamily (cappedDiagram C hs) c → Disjoint K (circleSet c) →
      IsCircleWitness (range (cappedDiagram C hs).w) T a c)
    {ν η : ℝ} (P : IsThinParam B ν η)
    (hc : IsDiagramFamily (cappedDiagram C hs) (thinFamily B ν η))
    (hac : CurveFamily.Crosses a (thinFamily B ν η)) :
    IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, thinFamily B ν η) := by
  have hcK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  exact .of_witness hp.lower hc hac (disjoint_union_right.1 hp.disjoint).1 (hcK.mono_left hXK)
    (hwit _ hc hcK)

/-- **A thin slide of upper circles relates inner pairs**, once small ones whose arc misses the
other circles keep the realisations and the outer structures of nearby crossings. -/
theorem isInnerThinSlideInvariant_outerRelated
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (hclass : ∀ (K : Set C.Closed) (B : SlideFrame C.Closed D.size K)
      (a : Fin D.size → Circle → C.Closed), C.map.targetᶜ ⊆ K →
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, B.coreCurve),
        ∃ N : C.Closed → Set C.Closed,
          (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
          ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
            ∀ (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, thinFamily B ν η))
              (T : C.Closed → C.Closed),
              (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ N p) →
              ((∃ E, IsRealisedBy (C := C) (hs := hs) (a, B.coreCurve) E) ↔
                ∃ E, IsRealisedBy (C := C) (hs := hs) (a, thinFamily B ν η) E) ∧
              ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (OuterRelated S : CirclePair (cappedDiagram C hs) → _ → Prop) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  have hclosed := fun p (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) =>
    isClassClosed_pairOuter (S := S) hfield hp
  obtain ⟨N, hN, hsmall⟩ := hclass K B a hXK harc hp
  obtain ⟨ν, η, P, hc, hac, T', hcl, hnear, hpart⟩ := exists_thinSlide_selected
    (fun _ hP => Based.hasHatSquareZero hP) Based.hasThinSlidePairs hasThinSlideMaps B
    hp.lower hp.upper hp.crosses rfl (range_subset_iff.2 fun i => hXK (by
      rw [show (cappedDiagram C hs).w i = C.base from Matrix.cons_val_fin_one C.base _ i]
      exact C.base_notMem))
    hTK harc hcorners hthin hwit N hN hsmall
  have hq := isInnerPair_thinFamily hXK hp hwit P hc hac
  obtain ⟨hiff, hST⟩ := hcl P hq T' hnear
  exact ⟨ν, η, P, hq, hq, hp, hiff.symm, fun _ _ =>
    hpart _ _ (hclosed _ hq) (hclosed _ hp) hST⟩

/-- **A thin slide of lower circles relates inner pairs**, once small ones whose arc misses the
other circles keep the realisations and the outer structures of nearby crossings. -/
theorem isInnerThinSlideInvariant_swapRel_outerRelated
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (hclass : ∀ (K : Set C.Closed) (B : SlideFrame C.Closed D.size K)
      (a : Fin D.size → Circle → C.Closed), C.map.targetᶜ ⊆ K →
      Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (B.coreCurve, a),
        ∃ N : C.Closed → Set C.Closed,
          (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
          ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
            ∀ (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (thinFamily B ν η, a))
              (T : C.Closed → C.Closed),
              (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ N p) →
              ((∃ E, IsRealisedBy (C := C) (hs := hs) (B.coreCurve, a) E) ↔
                ∃ E, IsRealisedBy (C := C) (hs := hs) (thinFamily B ν η, a) E) ∧
              ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq)) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (swapRel (OuterRelated S : CirclePair (cappedDiagram C hs) → _ → Prop)) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  have hclosed := fun p (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) =>
    isClassClosed_pairOuter (S := S) hfield hp
  obtain ⟨N, hN, hsmall⟩ := hclass K B a hXK harc hp.swap
  obtain ⟨ν, η, P, hc, hac, T', hcl, hnear, hpart⟩ := exists_thinSlide_selected
    (fun _ hP => Based.hasHatSquareZero hP) Based.hasThinSlidePairs hasThinSlideMaps B
    hp.lower hp.upper hp.crosses rfl (range_subset_iff.2 fun i => hXK (by
      rw [show (cappedDiagram C hs).w i = C.base from Matrix.cons_val_fin_one C.base _ i]
      exact C.base_notMem))
    hTK harc hcorners hthin hwit N hN hsmall
  have hq := isInnerPair_thinFamily hXK hp hwit P hc hac
  obtain ⟨hiff, hST⟩ := hcl P hq.swap T' hnear
  refine ⟨ν, η, P, hq, hq.swap, hp.swap, hiff.symm, fun _ _ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hpart _ _ (hclosed _ hq.swap).swap (hclosed _ hp.swap).swap
    fun x v hxv => hST ((Signs.swapPoint _ _).symm x) ((Signs.swapPoint _ _).symm v) hxv
  exact ⟨hasSelectedPartners_of_dual (Based.hasHatSquareZero hq.admissible)
      (Based.hasHatSquareZero hp.swap.admissible) (hclosed _ hq.swap) (hclosed _ hp.swap) h₁,
    hasSelectedPartners_of_dual (Based.hasHatSquareZero hp.admissible)
      (Based.hasHatSquareZero hq.swap.admissible) (hclosed _ hp.swap) (hclosed _ hq.swap) h₂⟩

end Nodes

end FarFloer.Sutured

end
