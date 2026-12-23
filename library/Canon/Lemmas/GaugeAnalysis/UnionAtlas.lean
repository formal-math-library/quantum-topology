/-
Bifold atlases and metrics on a disjoint union.
-/
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Bifolds on a disjoint union

The charts of two bifolds give one on their disjoint union, singular where the parts are.  No
change of charts joins the two parts, so metrics are given part by part.

## Main definitions

* `GaugeAnalysis.unionAtlas`, `GaugeAnalysis.unionMetric`: the atlas and the metrics of the union.

## Main results

* `GaugeAnalysis.isLift_left`, `isLift_right`, `isLift_union_right`: changes of charts.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology
open Set InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W W' : Type} [TopologicalSpace W]
  [ChartedSpace H W] [TopologicalSpace W'] [ChartedSpace H W'] {S : Set W} {S' : Set W'}

/-- The charts of both parts, for a singular set that is the singular set of each part in it. -/
abbrev unionAtlas (A : BifoldAtlas n I W S) (B : BifoldAtlas n I W' S') (T : Set (W ⊕ W'))
    (hl : ∀ p, Sum.inl p ∈ T ↔ p ∈ S) (hr : ∀ p, Sum.inr p ∈ T ↔ p ∈ S') :
    BifoldAtlas n I (W ⊕ W') T where
  Index := A.Index ⊕ B.Index
  axes := Sum.elim A.axes B.axes
  card_axes := Sum.rec A.card_axes B.card_axes
  domain := Sum.elim A.domain B.domain
  isOpen_domain := Sum.rec A.isOpen_domain B.isOpen_domain
  stable_domain := Sum.rec A.stable_domain B.stable_domain
  chart := Sum.elim (fun i => Sum.inl ∘ A.chart i) fun j => Sum.inr ∘ B.chart j
  continuousOn_chart := Sum.rec
    (fun i => continuous_inl.comp_continuousOn (A.continuousOn_chart i))
    fun j => continuous_inr.comp_continuousOn (B.continuousOn_chart j)
  isOpen_image := by
    rintro (i | j) U hU hs
    · rw [Sum.elim_inl, image_comp]
      exact isOpenMap_inl _ (A.isOpen_image i U hU hs)
    · rw [Sum.elim_inr, image_comp]
      exact isOpenMap_inr _ (B.isOpen_image j U hU hs)
  chart_eq_iff := by
    rintro (i | j) x hx y hy
    · exact Sum.inl_injective.eq_iff.trans (A.chart_eq_iff i x hx y hy)
    · exact Sum.inr_injective.eq_iff.trans (B.chart_eq_iff j x hx y hy)
  chart_mem_iff := by
    rintro (i | j) x hx
    · exact (hl _).trans (A.chart_mem_iff i x hx)
    · exact (hr _).trans (B.chart_mem_iff j x hx)
  exists_chart := by
    rintro (p | p)
    · obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
      exact ⟨Sum.inl i, x, hx, rfl⟩
    · obtain ⟨j, x, hx, rfl⟩ := B.exists_chart p
      exact ⟨Sum.inr j, x, hx, rfl⟩
  contMDiffAt_chart := by
    rintro (i | j) x hx hf
    · exact (ContMDiff.inl _).comp x (A.contMDiffAt_chart i x hx hf)
    · exact (ContMDiff.inr _).comp x (B.contMDiffAt_chart j x hx hf)
  bijective_mfderiv := by
    rintro (i | j) x hx hf
    · rw [Sum.elim_inl, Manifold.mfderiv_inl_comp]
      exact A.bijective_mfderiv i x hx hf
    · rw [Sum.elim_inr, Manifold.mfderiv_inr_comp]
      exact B.bijective_mfderiv j x hx hf
  exists_lift := by
    rintro (i | i) (j | j) x hx y hy h
    · obtain ⟨U, ψ, h1, h2, h3, h4, h5, h6, h7⟩ :=
        A.exists_lift i j x hx y hy (Sum.inl_injective h)
      exact ⟨U, ψ, h1, h2, h3, h4, h5, h6, fun r hr => congrArg Sum.inl (h7 r hr)⟩
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨U, ψ, h1, h2, h3, h4, h5, h6, h7⟩ :=
        B.exists_lift i j x hx y hy (Sum.inr_injective h)
      exact ⟨U, ψ, h1, h2, h3, h4, h5, h6, fun r hr => congrArg Sum.inr (h7 r hr)⟩

variable {A : BifoldAtlas n I W S} {B : BifoldAtlas n I W' S'} {T : Set (W ⊕ W')}
  {hl : ∀ p, Sum.inl p ∈ T ↔ p ∈ S} {hr : ∀ p, Sum.inr p ∈ T ↔ p ∈ S'}

/-- A change of charts of the first part of the union is one of that part. -/
theorem isLift_left {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (unionAtlas A B T hl hr).IsLift (Sum.inl i) (Sum.inl j) U ψ) : A.IsLift i j U ψ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => Sum.inl_injective (h.2.2.2.2 r hr)⟩

/-- A change of charts of the second part of the union is one of that part. -/
theorem isLift_right {i j : B.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (unionAtlas A B T hl hr).IsLift (Sum.inr i) (Sum.inr j) U ψ) : B.IsLift i j U ψ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => Sum.inr_injective (h.2.2.2.2 r hr)⟩

/-- A change of charts of the second part gives one of the union. -/
theorem isLift_union_right {i j : B.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : B.IsLift i j U ψ) : (unionAtlas A B T hl hr).IsLift (Sum.inr i) (Sum.inr j) U ψ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hx => congrArg Sum.inr (h.2.2.2.2 r hx)⟩

variable (hl hr) in
/-- Metrics of the parts give one of the union. -/
abbrev unionMetric (g : BifoldMetric A) (g' : BifoldMetric B) :
    BifoldMetric (unionAtlas A B T hl hr) where
  gram := Sum.elim g.gram g'.gram
  contDiffOn_gram := Sum.rec g.contDiffOn_gram g'.contDiffOn_gram
  posDef_gram := Sum.rec g.posDef_gram g'.posDef_gram
  gram_lift := by
    rintro (i | i) (j | j) U ψ h r hx
    · exact g.gram_lift i j U ψ (isLift_left h) r hx
    · exact absurd (h.2.2.2.2 r hx) Sum.inr_ne_inl
    · exact absurd (h.2.2.2.2 r hx) Sum.inl_ne_inr
    · exact g'.gram_lift i j U ψ (isLift_right h) r hx

end GaugeAnalysis

end
