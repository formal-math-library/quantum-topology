/-
The closed seam of every chart of the one-holed torus with the star in its lower half.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.SeamLoop
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.SeamClass
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.StarMarking

/-!
# The closed seam of a chart

A chart of the pair of pants in the one-holed torus has both holes over the cut.  If the edges of
the star come from connected sets in the lower half of the pair of pants, then the segment between
the lowest points of the holes closes up to a loop which runs once along the first circle of the
torus, whatever the chart.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.exists_closedSeam`
-/

open scoped Manifold ContDiff
open Metric Set Function Surface.Planar BordismPresentation.OneHoledTorus
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- In the lower half of the pair of pants the second coordinate of the standard chart lies in the
upper half circle, and the first one on the same side as the point. -/
theorem chart_lowerHalf {z : ℂ} (hz : z ∈ lowerHalf) : 0 ≤ (chart z : ℂ × ℂ).2.im ∧
    (z.re ≤ 0 → (chart z : ℂ × ℂ).1.im ≤ 0) ∧ (0 ≤ z.re → 0 ≤ (chart z : ℂ × ℂ).1.im) := by
  obtain ⟨hz, hi⟩ := hz
  have hi : z.im ≤ 0 := hi
  have hs := spread_pos hz
  have h2 := (radial_bounds hz).1
  have h3 := Real.sqrt_nonneg 3
  refine ⟨?_, ?_⟩
  · have hw : 0 ≤ ((raw z).2 : ℂ).im := by
      rw [show ((raw z).2 : ℂ) = rawW z from congrArg Prod.snd (coords_raw hz)]
      exact div_nonneg (by nlinarith) hs.le
    rw [← coe_toTorus_snd, toTorus_chart hz]
    show 0 ≤ (moveW _ (raw z).2).im
    unfold moveW
    split_ifs
    exacts [hw, Real.sqrt_nonneg _]
  · rw [chart_fst hz]
    have h5 : 0 < spread z * √(radial z + 2) := mul_pos hs (Real.sqrt_pos.2 (by linarith))
    have h6 := Real.sqrt_nonneg (4 - radial z)
    constructor <;> intro h
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg h3 h6]) h5.le
    · exact div_nonneg (by positivity) h5.le

/-- An edge of the star lies in the lower half, on the side of its outer end. -/
theorem leg_subset {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) {z : ℂ}
    (hz : z ∈ segment ℝ starVertex p) :
    z ∈ lowerHalf ∧ (p.re ≤ 0 → z.re ≤ 0) ∧ (0 ≤ p.re → 0 ≤ z.re) := by
  have hp' : p.im ≤ 0 := by
    rw [PantsModel.vertices_eq] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [outerPoint, leftPoint, rightPoint]
  have hz' := (isStandardGraph_star.edge (mem_image_of_mem _ hp)).1 hz
  obtain ⟨s, t, hs, ht, -, rfl⟩ := hz
  have hv : starVertex.re = 0 ∧ starVertex.im = -(3 / 4) := by simp [starVertex]
  refine ⟨⟨hz', ?_⟩, fun h => ?_, fun h => ?_⟩
  · show (s • starVertex + t • p).im ≤ 0
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im, hv.2, smul_eq_mul, smul_eq_mul]
    nlinarith
  · rw [Complex.add_re, Complex.smul_re, Complex.smul_re, hv.1, smul_eq_mul, smul_eq_mul]
    nlinarith
  · rw [Complex.add_re, Complex.smul_re, Complex.smul_re, hv.1, smul_eq_mul, smul_eq_mul]
    nlinarith

/-- A point of the pair of pants lies inside or on one of the three circles. -/
theorem mem_open_or_circle {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    z ∈ openHoledDisc 2 pantsHoles ∨ z ∈ sphere (0 : ℂ) 2 ∨ z ∈ sphere (-1 : ℂ) (1 / 2) ∨
      z ∈ sphere (1 : ℂ) (1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := BordismPresentation.Markings.mem_closedPants.1 hz
  rw [mem_openHoledDisc_pants, mem_sphere_zero_iff_norm, mem_sphere_iff_norm, mem_sphere_iff_norm,
    sub_neg_eq_add]
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      exacts [.inl ⟨h0, h1, h2⟩, .inr (.inr (.inr h2.symm))]
    · exact .inr (.inr (.inl h1.symm))
  · exact .inr (.inl h0)

/-- **The closed seam of a chart** runs once along the first circle. -/
theorem exists_closedSeam {V : Set Body} {φ : ℂ → Body}
    (hφ : IsPieceChart eSurface {curve} V 2 pantsHoles φ) (hV : V ∩ curve ⊆ {basePoint})
    (hE : ∀ A ∈ starMarking.edges, ∃ s ⊆ lowerHalf, IsPreconnected s ∧ φ '' s = A)
    (hl : φ '' sphere (-1) (1 / 2) = curve) (hr : φ '' sphere 1 (1 / 2) = curve) :
    ∃ γ : C(Circle, Body), Injective γ ∧ range γ = φ '' segment ℝ leftPoint rightPoint ∧
      (torusClass γ = ![1, 0] ∨ torusClass γ = ![-1, 0]) := by
  have hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = curve := by
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl)
    exacts [hl, hr]
  obtain ⟨γ, hγ, hγr⟩ := BordismPresentation.Markings.isSimpleClosedCurve_longitude
    (mem_singleton curve) hφ hh (subsingleton_singleton.anti hV)
  refine ⟨⟨γ, hγ.continuous⟩, hγ.injective, hγr, ?_⟩
  have hv : ∀ {p}, p = outerPoint ∨ p = leftPoint ∨ p = rightPoint → p ∈ vertices 2 pantsHoles :=
    fun h => PantsModel.vertices_eq ▸ h
  choose! T hT hTc hTe using fun p (hp : p ∈ vertices 2 pantsHoles) =>
    hE (chart '' segment ℝ starVertex p) ⟨_, mem_image_of_mem _ hp, rfl⟩
  -- the inside of the pair of pants misses the cut and the boundary
  have hin : ∀ z ∈ openHoledDisc 2 pantsHoles, φ z ∉ curve ∧ φ z ∉ (𝓡∂ 2).boundary Body := by
    intro z hz
    obtain ⟨x, -, hU⟩ := hφ.2.2.1
    have := connectedComponentIn_subset _ _ (hU.subset (mem_image_of_mem φ hz))
    exact ⟨fun h => this (.inr ⟨curve, rfl, h⟩), fun h => this (.inl h)⟩
  -- the outer circle goes to the boundary
  have hout : φ '' sphere 0 2 ⊆ (𝓡∂ 2).boundary Body := by
    rcases (hφ.2.2.2.2.1 (sphere 0 2) (mem_insert _ _)).2 with h | ⟨x, -, h⟩
    · obtain ⟨z, hz, hzb⟩ := (hTe _ (hv (.inl rfl))).symm.subset
        (mem_image_of_mem chart (right_mem_segment ℝ starVertex outerPoint))
      have hb : φ z ∈ (𝓡∂ 2).boundary Body :=
        hzb ▸ image_chart_outer ▸ mem_image_of_mem _ (by simp [outerPoint])
      rcases mem_open_or_circle (hT _ (hv (.inl rfl)) hz).1 with h' | h' | h' | h'
      · exact absurd hb (hin z h').2
      · exact absurd hb (disjoint_left.1 disjoint_curve (h.subset (mem_image_of_mem φ h')))
      · exact absurd hb (disjoint_left.1 disjoint_curve (hl.subset (mem_image_of_mem φ h')))
      · exact absurd hb (disjoint_left.1 disjoint_curve (hr.subset (mem_image_of_mem φ h')))
    · exact h.subset.trans (connectedComponentIn_subset _ _)
  -- only the lowest points of the holes go to the point of the cut
  have hbase : ∀ z ∈ holedDisc 2 pantsHoles, φ z = basePoint → z = leftPoint ∨ z = rightPoint := by
    intro z hz hzb
    have hp : ∀ p, p = leftPoint ∨ p = rightPoint → φ p ∈ curve → φ p = basePoint := fun p hp hc =>
      hV ⟨hφ.2.2.2.2.2 (hv (.inr hp)), hc⟩
    rcases mem_open_or_circle hz with h | h | h | h
    · exact absurd (hzb ▸ mem_curve_basePoint) (hin z h).1
    · exact absurd (hout (mem_image_of_mem φ h))
        (disjoint_left.1 disjoint_curve (hzb ▸ mem_curve_basePoint))
    · have h' : leftPoint ∈ sphere (-1 : ℂ) (1 / 2) := by
        simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]
      exact .inl ((hφ.2.2.2.2.1 _ (.inr ⟨-1, by simp [pantsHoles], rfl⟩)).1 h h'
        (hzb.trans (hp _ (.inl rfl) (hl.subset (mem_image_of_mem φ h'))).symm))
    · have h' : rightPoint ∈ sphere (1 : ℂ) (1 / 2) := by simp [rightPoint]
      exact .inr ((hφ.2.2.2.2.1 _ (.inr ⟨1, by simp [pantsHoles], rfl⟩)).1 h h'
        (hzb.trans (hp _ (.inr rfl) (hr.subset (mem_image_of_mem φ h'))).symm))
  -- the vertex of the star comes from one point inside
  have hmem : ∀ p ∈ vertices 2 pantsHoles, ∃ z ∈ T p, φ z = chart starVertex := fun p hp =>
    (hTe p hp).symm.subset (mem_image_of_mem chart (left_mem_segment ℝ starVertex p))
  have hvert : chart starVertex ∉ curve ∧ chart starVertex ∉ (𝓡∂ 2).boundary Body := by
    have := image_chart_open.subset (mem_image_of_mem chart
      (FurtherTheory.vertex_mem isStandardGraph_star.1 norm_starVertex_lt starVertex_im_lt))
    exact ⟨fun h => this (.inr ⟨curve, rfl, h⟩), fun h => this (.inl h)⟩
  have hopen : ∀ z ∈ holedDisc 2 pantsHoles, φ z = chart starVertex →
      z ∈ openHoledDisc 2 pantsHoles := by
    intro z hz e
    rcases mem_open_or_circle hz with h | h | h | h
    · exact h
    · exact absurd (hout (mem_image_of_mem φ h)) (e ▸ hvert.2)
    · exact absurd (hl.subset (mem_image_of_mem φ h)) (e ▸ hvert.1)
    · exact absurd (hr.subset (mem_image_of_mem φ h)) (e ▸ hvert.1)
  have hL := hv (p := leftPoint) (.inr (.inl rfl))
  have hR := hv (p := rightPoint) (.inr (.inr rfl))
  obtain ⟨z₁, hz₁, e₁⟩ := hmem _ hL
  obtain ⟨z₂, hz₂, e₂⟩ := hmem _ hR
  obtain rfl : z₁ = z₂ := hφ.2.1 (hopen _ (hT _ hL hz₁).1 e₁) (hopen _ (hT _ hR hz₂).1 e₂)
    (e₁.trans e₂.symm)
  obtain ⟨q₁, hq₁, f₁⟩ := (hTe _ hL).symm.subset
    (mem_image_of_mem chart (right_mem_segment ℝ starVertex leftPoint))
  obtain ⟨q₂, hq₂, f₂⟩ := (hTe _ hR).symm.subset
    (mem_image_of_mem chart (right_mem_segment ℝ starVertex rightPoint))
  have f₁ := f₁.trans chart_ends.1
  have f₂ := f₂.trans chart_ends.2
  have hfrom : ∀ p ∈ vertices 2 pantsHoles, ∀ z ∈ T p,
      ∃ w ∈ segment ℝ starVertex p, chart w = φ z := fun p hp z hz =>
    (hTe p hp).subset (mem_image_of_mem φ hz)
  refine torusClass_of_arcs hφ.1 (hT _ hL) (hT _ hR) (hTc _ hL) (hTc _ hR) ?_ ?_ ?_ hz₁ hz₂ ?_ hq₁
    hq₂ f₁ f₂ (hbase _ (hT _ hL hq₁).1 f₁) (hbase _ (hT _ hR hq₂).1 f₂) hγ.injective hγr
  · intro z hz
    obtain ⟨w, hw, e⟩ := hfrom _ hL z hz
    have := leg_subset hL hw
    exact e ▸ (chart_lowerHalf this.1).2.1 (this.2.1 (by norm_num [leftPoint]))
  · intro z hz
    obtain ⟨w, hw, e⟩ := hfrom _ hR z hz
    have := leg_subset hR hw
    exact e ▸ (chart_lowerHalf this.1).2.2 (this.2.2 (by norm_num [rightPoint]))
  · rintro z (hz | hz)
    · obtain ⟨w, hw, e⟩ := hfrom _ hL z hz
      exact e ▸ (chart_lowerHalf (leg_subset hL hw).1).1
    · obtain ⟨w, hw, e⟩ := hfrom _ hR z hz
      exact e ▸ (chart_lowerHalf (leg_subset hR hw).1).1
  · have hre : starVertex.re = 0 := by simp [starVertex]
    have hw : 0 < weight starVertex := by
      unfold weight
      positivity
    have hs : spread starVertex = weight starVertex := by
      rw [spread, hre]
      simp [Real.sqrt_sq hw.le]
    have hrad : radial starVertex = 2 := by rw [radial, hs, mul_div_assoc, div_self hw.ne', mul_one]
    rw [e₁, chart_fst (leg_subset hL (left_mem_segment ℝ _ _)).1.1]
    apply Complex.ext <;> simp [rawU, hrad, hre]
    norm_num

end FurtherTheorems.MaximalMarkings.OneHoledTorus
