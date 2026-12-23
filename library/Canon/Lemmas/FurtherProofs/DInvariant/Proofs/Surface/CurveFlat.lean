import Canon.Lemmas.MarkedSurface.Moves.Straighten
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.MarkedSurface.Bracelet.Cover
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.MarkedSurface.ResolutionCharts
import Canon.Surface.Curve

/-!
# Simple closed curves are locally flat

A simple closed curve is the image of a topological embedding of the circle, with no smoothness.
In a Hausdorff space every point of which has a planar chart, such a curve is nevertheless a
line in a suitable planar chart at each of its points.

* `FurtherProofs.DInvariant.Surface.IsSimpleClosedCurve.planarAt`: a simple closed curve is
  locally a line at each of its points.
* `FurtherProofs.DInvariant.Surface.IsMulticurve.planarAt`: so is a multicurve, a finite disjoint
  union of simple closed curves.

A short arc of the curve around the point lies in a chart. Its image is an arc of the plane with the
image of the point as an inner point, and an arc of the plane is locally a line at its inner points
(`MarkedSurface.planarAt_of_isArc`, by the Schoenflies theorem). Near the point the arc is the curve
seen in the chart, the rest of the curve being compact and missing the point
(`FurtherProofs.DInvariant.MarkedSurface.PlanarAt.of_inter_eq`), and the chart carries the local
shape back to the space
(`FurtherProofs.DInvariant.MarkedSurface.PlanarAt.map_openPartialHomeomorph`). -/

open Set Metric Topology

open scoped Real

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {X : Type*} [TopologicalSpace X]

/-- **A simple closed curve is locally flat.**  Let `X` be a Hausdorff space every point of which
lies in the source of a planar chart, and let `β` be a simple closed curve of `X`, the image of
a topological embedding of the circle.  Then at each of its points `β` is a line in a planar
chart: a chart at the point carries the part of `β` in its source onto the part of the real axis
in its target. -/
theorem IsSimpleClosedCurve.planarAt [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {β : Set X}
    (hβ : IsSimpleClosedCurve β) {p : X} (hp : p ∈ β) :
    MarkedSurface.PlanarAt β p {z | z.im = 0} := by
  obtain ⟨e₀, hpe⟩ := hX p
  obtain ⟨γ, hγ, rfl⟩ := hβ
  obtain ⟨ζ₀, rfl⟩ := hp
  obtain ⟨θ₀, -, hθ₀⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ ζ₀)
  -- the curve as a periodic map of the line, with the point at time `0`
  set g : ℝ → X := fun t => γ (Circle.exp (θ₀ + t)) with hg
  have hgc : Continuous g := hγ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hg0 : g 0 = γ ζ₀ := by simp [hg, hθ₀]
  -- `g` is injective on intervals shorter than a full turn
  have hginj : ∀ s t : ℝ, |s - t| < 2 * π → g s = g t → s = t := by
    intro s t hst h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ.injective h)
    have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
      have h2 : s - t = m * (2 * π) := by linarith
      rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hst
      linarith
    have h3 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    have h4 : m = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast h3
    rw [h4] at hm
    simpa using hm
  have hrange : range γ = g '' Icc (-π) π := by
    ext x
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨t, ht, hζ⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (ζ / Circle.exp θ₀))
      refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
      simp only [hg, Circle.exp_add, hζ]
      rw [mul_div_cancel]
    · rintro ⟨t, -, rfl⟩
      exact mem_range_self _
  -- a short parameter interval whose image lies in the chart
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hgc.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (hg0 ▸ hpe)))
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < ε :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hπ : (3 : ℝ) < π := Real.pi_gt_three
  have hsrc : ∀ t ∈ Icc (-δ) δ, g t ∈ e₀.source := fun t ht =>
    hball (mem_ball_zero_iff.2 (by
      rw [Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h0δ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hinjδ : InjOn (fun t => e₀ (g t)) (Icc (-δ) δ) := fun s hs t ht hst =>
    hginj s t (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
      (e₀.injOn (hsrc s hs) (hsrc t ht) hst)
  have ha : Jordan.IsArc ((fun t => e₀ (g t)) '' Icc (-δ) δ) (e₀ (g (-δ))) (e₀ (g δ)) :=
    Jordan.IsArc.of_Icc (by linarith)
      (e₀.continuousOn.comp hgc.continuousOn fun t ht => hsrc t ht) hinjδ
  -- the rest of the curve is compact and misses the point
  set R : Set X := g '' (Icc (-π) (-δ) ∪ Icc δ π) with hR
  have hRc : IsCompact R := (isCompact_Icc.union isCompact_Icc).image hgc
  have h0R : g 0 ∉ R := by
    rintro ⟨t, ht, h⟩
    have h1 : t = 0 := hginj t 0 (by
      rw [sub_zero, abs_lt]
      rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]) h
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  have hsplit : range γ = g '' Ioo (-δ) δ ∪ R := by
    rw [hrange, hR, ← image_union]
    congr 1
    ext t
    simp only [mem_Icc, mem_union, mem_Ioo]
    constructor
    · intro ht
      by_cases h1 : t ≤ -δ
      · exact Or.inr (Or.inl ⟨ht.1, h1⟩)
      · by_cases h2 : δ ≤ t
        · exact Or.inr (Or.inr ⟨h2, ht.2⟩)
        · exact Or.inl ⟨not_le.1 h1, not_le.1 h2⟩
    · rintro (h | h | h) <;> constructor <;> linarith [h.1, h.2]
  -- the arc is locally a line at the image of the point
  have h0a : e₀ (g 0) ∈ (fun t => e₀ (g t)) '' Icc (-δ) δ := ⟨0, h0δ, rfl⟩
  have h1 : MarkedSurface.PlanarAt ((fun t => e₀ (g t)) '' Icc (-δ) δ) (e₀ (g 0))
      {z | z.im = 0} := by
    refine MarkedSurface.planarAt_of_isArc ha h0a (fun h => ?_) fun h => ?_
    · have := hinjδ h0δ ⟨le_rfl, by linarith⟩ h
      linarith
    · have := hinjδ h0δ ⟨by linarith, le_rfl⟩ h
      linarith
  -- near the image of the point the arc is the curve seen in the chart
  have hUo : IsOpen (e₀.symm.source ∩ e₀.symm ⁻¹' Rᶜ) :=
    e₀.symm.isOpen_inter_preimage hRc.isClosed.isOpen_compl
  have hsrc0 : g 0 ∈ e₀.source := hsrc 0 h0δ
  have h0U : e₀ (g 0) ∈ e₀.symm.source ∩ e₀.symm ⁻¹' Rᶜ := by
    refine ⟨e₀.map_source hsrc0, ?_⟩
    change e₀.symm (e₀ (g 0)) ∉ R
    rwa [e₀.left_inv hsrc0]
  have h2 : MarkedSurface.PlanarAt (e₀ '' (range γ ∩ e₀.source)) (e₀ (g 0)) {z | z.im = 0} := by
    refine h1.of_inter_eq hUo h0U ?_
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzU⟩
      exact ⟨⟨g t, ⟨mem_range_self _, hsrc t ht⟩, rfl⟩, hzU⟩
    · rintro ⟨⟨x, ⟨hxβ, hxs⟩, rfl⟩, hzU⟩
      refine ⟨?_, hzU⟩
      have hxR : x ∉ R := by
        have := hzU.2
        change e₀.symm (e₀ x) ∉ R at this
        rwa [e₀.left_inv hxs] at this
      rw [hsplit] at hxβ
      rcases hxβ with ⟨t, ht, rfl⟩ | hxβ
      · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      · exact absurd hxβ hxR
  -- back to the space along the chart
  have h3 := MarkedSurface.PlanarAt.map_openPartialHomeomorph e₀.symm (K := range γ)
    (e₀.map_source hsrc0) (fun y hy => ?_) h2
  · rwa [e₀.left_inv hsrc0, hg0] at h3
  · constructor
    · intro h
      exact ⟨e₀.symm y, ⟨h, e₀.map_target hy⟩, e₀.right_inv hy⟩
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      rwa [e₀.left_inv hxs]

end FurtherProofs.DInvariant.Surface
