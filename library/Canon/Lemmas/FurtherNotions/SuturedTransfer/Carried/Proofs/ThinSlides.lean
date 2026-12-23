/-
Thin slides keep the twisted groups of inner pairs.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.ThinSlides
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Shifts
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.ThinSlide

/-!
# Thin slides and the twisted groups of inner pairs

A small thin slide keeps the classes of crossings along short translations and the twisted groups.
Hence inner pairs before and after one thin slide of the upper circles, and on the interchanged
pairs of the lower circles, have the same twisted groups for every set of `Spin^c` structures.

## Main results

* `FurtherNotions.SuturedTransfer.isInnerThinSlideInvariant_twistRelatedIn`: slides of the upper
  circles.
* `FurtherNotions.SuturedTransfer.isInnerThinSlideInvariant_swapRel_twistRelatedIn`: of the lower
  circles.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured
open FarFloer.Sutured.Nodes FurtherTheory.SuturedGraded
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam)
open FloerAnalysis.Isotopy (IsCircleWitness)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {L : Set D.Surface}
  {C : D.Capping L} {hs : 0 < D.size} {O : Set γ.Spinc}

/-- **A thin slide of an inner pair** with neighbourhoods and small parameters of the caller. -/
theorem exists_innerThinSlide {K : Set C.Closed} {B : SlideFrame C.Closed D.size K}
    {a : Fin D.size → Circle → C.Closed} {T : Set C.Closed} (hXK : C.map.targetᶜ ⊆ K)
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, B.coreCurve)) (hTK : T ⊆ K)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcorners : Disjoint (FarFloer.Signs.thinCorners B) (circleSet a))
    (hthin : ∀ ν η, IsThinParam B ν η → IsDiagramFamily (cappedDiagram C hs) (thinFamily B ν η))
    (hwit : ∀ c, IsDiagramFamily (cappedDiagram C hs) c → Disjoint K (circleSet c) →
      IsCircleWitness (range (cappedDiagram C hs).w) T a c)
    (N : C.Closed → Set C.Closed)
    (hN : ∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) {Small : ℝ → ℝ → Prop}
    (hSmall : ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), Small ν η) :
    ∃ (ν η : ℝ) (_ : IsThinParam B ν η)
      (_ : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, thinFamily B ν η))
      (T' : C.Closed → C.Closed), Small ν η ∧
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T' p ∈ N p) ∧
      ShiftKeepsGroups (D := withCircles hp.lower hp.upper hp.crosses) (Character M) B.coreCurve
        (thinFamily B ν η) T' := by
  obtain ⟨ν, η, P, hc, hac, T', hcl, hnear, hkeep⟩ := exists_shiftKeepsGroups_thinSlide
    (Character M) (D := withCircles hp.lower hp.upper hp.crosses) B
    (isDiagramFamily_withCircles hp.upper) hp.crosses rfl (range_subset_iff.2 fun i => hXK (by
      rw [show (cappedDiagram C hs).w i = C.base from Matrix.cons_val_fin_one C.base _ i]
      exact C.base_notMem))
    hTK harc hcorners (fun ν η P => isDiagramFamily_withCircles (hthin ν η P))
    (fun c hc => hwit c ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩) N hN hSmall
  have hcK : Disjoint K (circleSet (thinFamily B ν η)) := disjoint_iUnion_right.2 fun l =>
    ((FarFloer.Signs.thinFamilyAt_spec P (right_mem_Icc.2 zero_le_one)).1 l).2.symm
  exact ⟨ν, η, P, .of_witness hp.lower (hthin ν η P) hac (disjoint_union_right.1 hp.disjoint).1
    (hcK.mono_left hXK) (hwit _ (hthin ν η P) hcK), T', hcl, hnear, hkeep⟩

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- **A thin slide of upper circles keeps the twisted groups of inner pairs** when small ones keep
the classes. -/
theorem isInnerThinSlideInvariant_twistRelatedIn (hu : HasUpperThinSlideClasses γ) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (TwistRelatedIn O : CirclePair (cappedDiagram C hs) → _ → Prop) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  obtain ⟨N, hN, ν₀, hν₀, hev⟩ := hu D L C hs K B a hXK harc hp
  obtain ⟨ν, η, P, hq, T', hcl, hnear, hkeep⟩ := exists_innerThinSlide hXK hp hTK harc hcorners
    hthin hwit N hN ⟨ν₀, hν₀, hev⟩
  have hk := hcl P hq T' hnear
  exact ⟨ν, η, P, hq, (twistRelatedIn_of_shift hfield hp hq hk.1 hkeep
    (mem_pairIn_iff_of_keepsClasses hp hq hk)).symm⟩

/-- **A thin slide of lower circles keeps the twisted groups of inner pairs** when small ones keep
the classes. -/
theorem isInnerThinSlideInvariant_swapRel_twistRelatedIn (hl : HasLowerThinSlideClasses γ) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (swapRel (TwistRelatedIn O : CirclePair (cappedDiagram C hs) → _ → Prop)) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  obtain ⟨N, hN, ν₀, hν₀, hev⟩ := hl D L C hs K B a hXK harc hp.swap
  obtain ⟨ν, η, P, hq, T', hcl, hnear, hkeep⟩ := exists_innerThinSlide hXK hp hTK harc hcorners
    hthin hwit N hN ⟨ν₀, hν₀, hev⟩
  have hk := hcl P hq.swap T' hnear
  exact ⟨ν, η, P, hq, (twistRelatedIn_of_shift_swap hfield hp.swap hq.swap hk.1 hkeep
    (mem_pairIn_iff_of_keepsClasses hp.swap hq.swap hk)).symm⟩

end FurtherNotions.SuturedTransfer

end
