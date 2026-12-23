/-
Lemmas only: thin slides relate inner pairs with their chosen generators.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Pairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.ThinClasses

/-!
# Thin slides and the chosen generators of inner pairs

A small thin slide keeps the classes of crossings along short translations, so the generators
with structures in a given set correspond.  Hence inner pairs before and after one thin slide of
the upper circles, and on the interchanged pairs of the lower circles, are related for every set
of `Spin^c` structures.

## Main results

* `FurtherTheory.SuturedGraded.isInnerThinSlideInvariant_relatedIn`: slides of the upper circles.
* `FurtherTheory.SuturedGraded.isInnerThinSlideInvariant_swapRel_relatedIn`: of the lower circles.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured
open FarFloer.Sutured.Nodes
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy)
open FloerAnalysis.Isotopy (IsCircleWitness)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {L : Set D.Surface}
  {C : D.Capping L} {hs : 0 < D.size} {O : Set γ.Spinc}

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

/-- **Kept classes give kept generators.** -/
theorem mem_pairIn_iff_of_keepsClasses {a : Fin D.size → Circle → C.Closed}
    {T : C.Closed → C.Closed} {p q : CirclePair (cappedDiagram C hs)}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
    (h : KeepsClassesUpToTranslation a T p q)
    (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
    (v : (withCircles hq.lower hq.upper hq.crosses).Generator)
    (hxv : IsTranslateBy a T x.1 v.1) : x ∈ pairIn O hp ↔ v ∈ pairIn O hq := by
  obtain ⟨hiff, hcl⟩ := h
  constructor
  · intro hx E' hE' r hr s hs'
    obtain ⟨E, hE⟩ := hiff.2 ⟨E', hE'⟩
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mk_surjective x.1
    obtain ⟨t, ht⟩ := exists_hasClassAt_pair hp hE x hl
    rw [hasClassAt_unique hs' (hcl E E' hE hE' l r (hl.symm ▸ x.2) (hr.symm ▸ v.2)
      (hl.symm ▸ hr.symm ▸ hxv) t ht)]
    exact hx E hE l hl t ht
  · intro hv E hE l hl s hs'
    obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
    obtain ⟨r, hr⟩ := SymmetricProductSpace.mk_surjective v.1
    exact hv E' hE' r hr s (hcl E E' hE hE' l r (hl.symm ▸ x.2) (hr.symm ▸ v.2)
      (hl.symm ▸ hr.symm ▸ hxv) s hs')

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- **A thin slide of upper circles relates inner pairs** when small ones keep the classes. -/
theorem isInnerThinSlideInvariant_relatedIn (hu : HasUpperThinSlideClasses γ) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (RelatedIn O : CirclePair (cappedDiagram C hs) → _ → Prop) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  have hclosed := fun p (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) =>
    isClassClosed_pairIn (O := O) hfield hp
  obtain ⟨N, hN, ν₀, hν₀, hev⟩ := hu D L C hs K B a hXK harc hp
  obtain ⟨ν, η, P, hc, hac, T', hcl, hnear, hpart⟩ := exists_thinSlide_selected
    (fun _ hP => Based.hasHatSquareZero hP) Based.hasThinSlidePairs hasThinSlideMaps B
    hp.lower hp.upper hp.crosses rfl (range_subset_iff.2 fun i => hXK (by
      rw [show (cappedDiagram C hs).w i = C.base from Matrix.cons_val_fin_one C.base _ i]
      exact C.base_notMem))
    hTK harc hcorners hthin hwit N hN ⟨ν₀, hν₀, hev⟩
  have hq := isInnerPair_thinFamily hXK hp hwit P hc hac
  have hk := hcl P hq T' hnear
  exact ⟨ν, η, P, hq, hq, hp, hk.1.symm, fun _ _ =>
    hpart _ _ (hclosed _ hq) (hclosed _ hp) (mem_pairIn_iff_of_keepsClasses hp hq hk)⟩

/-- **A thin slide of lower circles relates inner pairs** when small ones keep the classes. -/
theorem isInnerThinSlideInvariant_swapRel_relatedIn (hl : HasLowerThinSlideClasses γ) :
    IsInnerThinSlideInvariant C.map.targetᶜ
      (swapRel (RelatedIn O : CirclePair (cappedDiagram C hs) → _ → Prop)) := by
  intro K B a T hXK hp _ hTK harc hcorners hthin hwit
  have hclosed := fun p (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) =>
    isClassClosed_pairIn (O := O) hfield hp
  obtain ⟨N, hN, ν₀, hν₀, hev⟩ := hl D L C hs K B a hXK harc hp.swap
  obtain ⟨ν, η, P, hc, hac, T', hcl, hnear, hpart⟩ := exists_thinSlide_selected
    (fun _ hP => Based.hasHatSquareZero hP) Based.hasThinSlidePairs hasThinSlideMaps B
    hp.lower hp.upper hp.crosses rfl (range_subset_iff.2 fun i => hXK (by
      rw [show (cappedDiagram C hs).w i = C.base from Matrix.cons_val_fin_one C.base _ i]
      exact C.base_notMem))
    hTK harc hcorners hthin hwit N hN ⟨ν₀, hν₀, hev⟩
  have hq := isInnerPair_thinFamily hXK hp hwit P hc hac
  have hk := hcl P hq.swap T' hnear
  refine ⟨ν, η, P, hq, hq.swap, hp.swap, hk.1.symm, fun _ _ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hpart _ _ (hclosed _ hq.swap).swap (hclosed _ hp.swap).swap
    fun x v hxv => mem_pairIn_iff_of_keepsClasses hp.swap hq.swap hk
      ((Signs.swapPoint _ _).symm x) ((Signs.swapPoint _ _).symm v) hxv
  exact ⟨hasSelectedPartners_of_dual (Based.hasHatSquareZero hq.admissible)
      (Based.hasHatSquareZero hp.swap.admissible) (hclosed _ hq.swap) (hclosed _ hp.swap) h₁,
    hasSelectedPartners_of_dual (Based.hasHatSquareZero hp.admissible)
      (Based.hasHatSquareZero hq.swap.admissible) (hclosed _ hp.swap) (hclosed _ hq.swap) h₂⟩

end FurtherTheory.SuturedGraded

end
