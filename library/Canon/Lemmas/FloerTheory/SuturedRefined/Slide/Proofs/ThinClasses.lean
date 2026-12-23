/-
Lemmas only: from the classes of crossings across thin slides to outer generators, and reversal.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.PairBridge
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.OuterThinSlide
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.Lower
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.RealisedPairs

/-!
# Classes of crossings across thin slides

A thin slide keeps classes when, for short translations, the pairs before and after it are
realised together and translated crossings have one class in all realisations.  The circles that
slide are the lower ones or the upper ones, and reversal exchanges the two cases.  Kept classes
give kept outer generators, so the relation of inner pairs holds across thin slides.

## Main definitions

* `FarFloer.Sutured.Nodes.KeepsClassesUpToTranslation`: one change of a pair.
* `FarFloer.Sutured.Nodes.HasLowerThinSlideClasses`: thin slides of lower circles.
* `FarFloer.Sutured.Nodes.HasUpperThinSlideClasses`: thin slides of upper circles.

## Main results

* `FarFloer.Sutured.Nodes.mem_pairOuter_iff_of_keepsClasses`: outer generators are kept.
* `FarFloer.Sutured.Nodes.hasUpperThinSlideClasses_of_lower`: the upper circles by reversal.
* `FarFloer.Sutured.Nodes.isInnerThinSlideInvariant_of_classes`: thin slides of either family.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D : BalancedDiagram γ} {L : Set D.Surface}
  {C : D.Capping L} {hs : 0 < D.size}

/-- The pairs `p` and `q` are realised together, and a generator of `q` whose points are those of
one of `p` moved by `T` has in realisations the class of that one. -/
def KeepsClassesUpToTranslation (a : Fin D.size → Circle → C.Closed) (T : C.Closed → C.Closed)
    (p q : CirclePair (cappedDiagram C hs)) : Prop :=
  ((∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E) ∧
    ∀ E E', IsRealisedBy p E → IsRealisedBy q E' → ∀ x v : Fin D.size → C.Closed,
      (SymmetricProductSpace.mk x : SymmetricProductSpace C.Closed D.size) ∈
        torus (range ∘ p.1) ∩ torus (range ∘ p.2) →
      (SymmetricProductSpace.mk v : SymmetricProductSpace C.Closed D.size) ∈
        torus (range ∘ q.1) ∩ torus (range ∘ q.2) →
      IsTranslateBy a T (SymmetricProductSpace.mk x) (SymmetricProductSpace.mk v) →
      ∀ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ x)) s →
        E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ v)) s

/-- Small thin slides of the lower circles whose arc misses the upper ones keep the classes. -/
def HasLowerThinSlideClasses (γ : SuturedManifold o) : Prop :=
  ∀ (D : BalancedDiagram γ) (L : Set D.Surface) (C : D.Capping L) (hs : 0 < D.size)
    (K : Set C.Closed) (B : SlideFrame C.Closed D.size K) (a : Fin D.size → Circle → C.Closed),
    C.map.targetᶜ ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (B.coreCurve, a) →
    ∃ N : C.Closed → Set C.Closed,
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (thinFamily B ν η, a) →
        ∀ T : C.Closed → C.Closed, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ N p) →
          KeepsClassesUpToTranslation a T (p :=
            ((B.coreCurve, a) : CirclePair (cappedDiagram C hs)))
            (thinFamily B ν η, a)

/-- Small thin slides of the upper circles whose arc misses the lower ones keep the classes. -/
def HasUpperThinSlideClasses (γ : SuturedManifold o) : Prop :=
  ∀ (D : BalancedDiagram γ) (L : Set D.Surface) (C : D.Capping L) (hs : 0 < D.size)
    (K : Set C.Closed) (B : SlideFrame C.Closed D.size K) (a : Fin D.size → Circle → C.Closed),
    C.map.targetᶜ ⊆ K →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, B.coreCurve) →
    ∃ N : C.Closed → Set C.Closed,
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, thinFamily B ν η) →
        ∀ T : C.Closed → C.Closed, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, T p ∈ N p) →
          KeepsClassesUpToTranslation a T (p :=
            ((a, B.coreCurve) : CirclePair (cappedDiagram C hs)))
            (a, thinFamily B ν η)

variable {S : DecomposingSurface γ}

/-- **Kept classes give kept outer generators.** -/
theorem mem_pairOuter_iff_of_keepsClasses {a : Fin D.size → Circle → C.Closed}
    {T : C.Closed → C.Closed} {p q : CirclePair (cappedDiagram C hs)}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q)
    (h : KeepsClassesUpToTranslation a T p q)
    (x : (withCircles hp.lower hp.upper hp.crosses).Generator)
    (v : (withCircles hq.lower hq.upper hq.crosses).Generator)
    (hxv : IsTranslateBy a T x.1 v.1) : x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq := by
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

section Reversal

variable (hγ : γ.IsReversal γ')

/-- The classes of a diagram are those of the reversed one, reversed. -/
theorem hasClassAt_of_reversal {E : BalancedDiagram γ} {P : Set M} {t : γ'.Spinc}
    (h : (E.reversal hγ).HasClassAt P t) : E.HasClassAt P (spincReversal hγ.symm t) := by
  obtain ⟨x, p, hp, hP, hs⟩ := h
  exact ⟨⟨x.1, x.2.2, x.2.1⟩, p, hp, hP,
    isGeneratorSpinc_of_reversal hγ (x := ⟨x.1, x.2.2, x.2.1⟩) rfl hs⟩

end Reversal

/-- **The upper circles by reversal**: if thin slides of the lower circles keep the classes in
the reversed manifold, thin slides of the upper ones keep them. -/
theorem hasUpperThinSlideClasses_of_lower (hγ : γ.IsReversal γ')
    (h : HasLowerThinSlideClasses γ') : HasUpperThinSlideClasses γ := by
  intro D L C hs K B a hXK harc hp
  obtain ⟨N, hN, ν₀, hν₀, hev⟩ := h (D.reversal hγ) L (reversedCapping C hγ) hs K B a hXK harc
    ⟨⟨hp.upper.isSmoothEmbedding, hp.upper.disjoint, hp.upper.w_notMem, hp.upper.component⟩,
      ⟨hp.lower.isSmoothEmbedding, hp.lower.disjoint, hp.lower.w_notMem, hp.lower.component⟩,
      hp.swap.crosses, hp.swap.disjoint, hp.swap.admissible⟩
  refine ⟨N, hN, ν₀, hν₀, fun ν hν => ?_⟩
  filter_upwards [hev ν hν] with η hη P hq T hT
  obtain ⟨hiff, hcl⟩ := hη P
    ⟨⟨hq.upper.isSmoothEmbedding, hq.upper.disjoint, hq.upper.w_notMem, hq.upper.component⟩,
      ⟨hq.lower.isSmoothEmbedding, hq.lower.disjoint, hq.lower.w_notMem, hq.lower.component⟩,
      hq.swap.crosses, hq.swap.disjoint, hq.swap.admissible⟩ T hT
  have key : ∀ c : Fin D.size → Circle → C.Closed,
      (∃ E, IsRealisedBy (C := C) (hs := hs) (a, c) E) ↔
        ∃ E, IsRealisedBy (C := reversedCapping C hγ) (hs := hs) (c, a) E := fun c =>
    ⟨fun ⟨E, hE⟩ => ⟨E.reversal hγ, hE.range_inclusion, hE.upper, hE.lower⟩,
      fun ⟨E, hE⟩ => ⟨E.reversal hγ.symm, hE.range_inclusion, hE.upper, hE.lower⟩⟩
  refine ⟨(key _).trans (hiff.trans (key _).symm),
    fun E E' hE hE' x v hx hv hxv s hcls => ?_⟩
  have h' := hasClassAt_of_reversal hγ (hcl (E.reversal hγ) (E'.reversal hγ)
    ⟨hE.range_inclusion, hE.upper, hE.lower⟩ ⟨hE'.range_inclusion, hE'.upper, hE'.lower⟩ x v
    hx.symm hv.symm hxv _ (hasClassAt_reversal hγ hcls))
  rwa [spincReversal_spincReversal] at h'

/-- **Thin slides of either family relate inner pairs**, once thin slides of lower circles keep
classes, here and in the reversed manifold. -/
theorem isInnerThinSlideInvariant_of_classes
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (h : HasLowerThinSlideClasses γ) (h' : HasLowerThinSlideClasses γ.reversed) :
    IsInnerThinSlideInvariant C.map.targetᶜ
        (OuterRelated S : CirclePair (cappedDiagram C hs) → _ → Prop) ∧
      IsInnerThinSlideInvariant C.map.targetᶜ
        (swapRel (OuterRelated S : CirclePair (cappedDiagram C hs) → _ → Prop)) := by
  have hu := hasUpperThinSlideClasses_of_lower γ.isReversal_reversed h'
  refine ⟨isInnerThinSlideInvariant_outerRelated hfield fun K B a hXK harc hp => ?_,
    isInnerThinSlideInvariant_swapRel_outerRelated hfield fun K B a hXK harc hp => ?_⟩
  · obtain ⟨N, hN, ν₀, hν₀, hev⟩ := hu D L C hs K B a hXK harc hp
    refine ⟨N, hN, ν₀, hν₀, fun ν hν => (hev ν hν).mono fun η hη P hq T hT => ?_⟩
    exact ⟨(hη P hq T hT).1, mem_pairOuter_iff_of_keepsClasses hp hq (hη P hq T hT)⟩
  · obtain ⟨N, hN, ν₀, hν₀, hev⟩ := h D L C hs K B a hXK harc hp
    refine ⟨N, hN, ν₀, hν₀, fun ν hν => (hev ν hν).mono fun η hη P hq T hT => ?_⟩
    exact ⟨(hη P hq T hT).1, mem_pairOuter_iff_of_keepsClasses hp hq (hη P hq T hT)⟩

end FarFloer.Sutured.Nodes

end
