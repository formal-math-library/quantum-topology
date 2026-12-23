/-
Spaces whose distance is the path distance of a half-space atlas.
-/
import Canon.Lemmas.GeodesicBoundary.PathDistance
import Canon.Lemmas.GeodesicBoundary.Region
import Canon.Lemmas.Topology.Variation.LocalIsometry

/-!
# Metric spaces with half-space charts

Let `M` be a metric space whose distance is the path distance of an atlas of charts onto relatively
open subsets of closed half-spaces of hyperbolic space.

* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.isPathDistance_edist`: this is the case for the
  metric that the path distance defines on a connected Hausdorff space.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.edist_eq_iInf`: the distance of two points is the
  infimum of the lengths of the paths that join them.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.exists_path`: two points at distance less than `r`
  are joined by a path in the ball of radius `r`.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.hasPointsBetween`: the space has points between.
* `ComparisonTheorems.GeodesicBoundary.IsPathDistance.image_ball`: charts map small balls isometrically
  onto balls cut with half-spaces.
-/

open Set Filter Topology unitInterval Hyperbolic Metric
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

namespace IsPathDistance

/-- The metric defined by the path distance of an atlas has this distance. -/
theorem isPathDistance_edist {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    {A : Set (PartialHomeomorph M UpperHalfSpace)} {d : M → M → ℝ≥0∞} (hA : IsHalfSpaceAtlas A)
    (hd : IsPathDistance A d) :
    letI := hd.metricSpace hA
    (fun x y : M => edist x y) = d := by
  let := hd.metricSpace hA
  funext x y
  rw [edist_dist]
  exact ENNReal.ofReal_toReal (hd.ne_top hA x y)

variable {M : Type*} [MetricSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)}
  (hA : IsHalfSpaceAtlas A) (hd : IsPathDistance A fun x y => edist x y)

include hA hd

/-- The charts preserve distances on small balls. -/
theorem dist_eq {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hk : φ.target ⊆ k '' side) {p : UpperHalfSpace} {r : ℝ}
    (hr : closedBall p (3 * r) ∩ k '' side ⊆ φ.target) {y z : M} (hy : y ∈ φ.source)
    (hyr : φ y ∈ ball p r) (hz : z ∈ φ.source) (hzr : φ z ∈ ball p r) :
    dist (φ y) (φ z) = dist y z := by
  have h : edist y z = edist (φ y) (φ z) := hd.eq_edist hA hφ hk hr hy hyr hz hzr
  rw [dist_edist, dist_edist, h]

/-- The small balls about a point are the sets over the balls in a chart. -/
theorem ball_eq {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hk : φ.target ⊆ k '' side) {x : M} (hx : x ∈ φ.source)
    {r : ℝ} (hr : closedBall (φ x) (3 * r) ∩ k '' side ⊆ φ.target) :
    ball x r = φ.source ∩ φ ⁻¹' ball (φ x) r := by
  ext y
  rcases le_or_gt r 0 with h0 | h0
  · simp [ball_eq_empty.2 h0]
  have h := hd.lt_ofReal_iff hA hφ hk hx hr (y := y)
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff h0, dist_comm] at h

/-- The charts map small balls onto balls of hyperbolic space cut with half-spaces. -/
theorem image_ball {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A)
    {k : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hk : φ.target ⊆ k '' side) {x : M} (hx : x ∈ φ.source)
    {r : ℝ} (hr : closedBall (φ x) (3 * r) ∩ k '' side ⊆ φ.target) :
    φ '' ball x r = k '' side ∩ ball (φ x) r := by
  rw [hd.ball_eq hA hφ hk hx hr]
  ext p
  constructor
  · rintro ⟨y, ⟨hy, hyr⟩, rfl⟩
    exact ⟨hk (φ.map_source hy), hyr⟩
  · rintro ⟨hpk, hpr⟩
    have hp : p ∈ φ.target := hr ⟨by
      rw [mem_ball] at hpr
      rw [mem_closedBall]
      linarith [dist_nonneg (x := p) (y := φ x)], hpk⟩
    exact ⟨φ.symm p, ⟨φ.map_target hp, by rwa [mem_preimage, φ.right_inv hp]⟩, φ.right_inv hp⟩

/-- **The distance of two points is the infimum of the lengths of the paths that join them.** -/
theorem edist_eq_iInf (x y : M) : edist x y = ⨅ γ : Path x y, eVariationOn γ univ := by
  refine le_antisymm (le_iInf fun γ => ?_) ?_
  · have := eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ 1)
    rwa [γ.source, γ.target] at this
  refine hd.greatest (fun x y => ⨅ γ : Path x y, eVariationOn γ univ) (fun x y z => ?_)
    (fun φ hφ x hx => ?_) x y
  · simp only [ENNReal.iInf_add, ENNReal.add_iInf]
    exact le_iInf fun γ' => le_iInf fun γ =>
      (iInf_le _ (γ.trans γ')).trans (Path.eVariationOn_trans_le γ γ')
  · obtain ⟨k, hk, r, hr, hrk⟩ := hA.exists_closedBall_subset hφ (φ.map_source hx)
    have hc : ContinuousAt φ x := φ.continuousOn.continuousAt ((hA.isOpen_source φ hφ).mem_nhds hx)
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, inter_mem ((hA.isOpen_source φ hφ).mem_nhds hx)
      (hc.preimage_mem_nhds (ball_mem_nhds _ hr)), fun y hy z hz => ?_⟩
    obtain ⟨c, hcs, hle⟩ := exists_path_of_segment hy.1 hz.1 fun w hw =>
      mem_target_of_dist_add_eq hk hrk (φ.map_source hy.1) hy.2 (φ.map_source hz.1) hz.2 hw
    refine iInf_le_of_le c (le_trans ?_ hle)
    refine eVariationOn_univ_le_of_eventually_edist_le fun t => ?_
    obtain ⟨W, hW, hWle⟩ := hd.isLocallyLE φ hφ (c t) (hcs t)
    exact ⟨_, c.continuous.continuousAt.preimage_mem_nhds hW, fun s hs s' hs' => hWle _ hs _ hs'⟩

/-- Two points at distance less than `r` are joined by a path of length less than `r`. -/
theorem exists_path {x y : M} {r : ℝ} (h : dist x y < r) :
    ∃ γ : Path x y, eVariationOn γ univ < ENNReal.ofReal r := by
  have h1 : edist x y < ENNReal.ofReal r := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)).2 h
  rw [hd.edist_eq_iInf hA] at h1
  exact iInf_lt_iff.1 h1

/-- Two points at distance less than `r` are joined by a path in the ball of radius `r` about the
first of them. -/
theorem exists_path_mem_ball {x y : M} {r : ℝ} (h : dist x y < r) :
    ∃ γ : Path x y, ∀ t, γ t ∈ ball x r := by
  obtain ⟨γ, hγ⟩ := hd.exists_path hA h
  refine ⟨γ, fun t => ?_⟩
  have h1 := (eVariationOn.edist_le γ (mem_univ t) (mem_univ (0 : I))).trans_lt hγ
  rw [γ.source, edist_dist, ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt h)] at h1
  exact h1

/-- The space has points between. -/
theorem hasPointsBetween : HasPointsBetween M := by
  intro x y s t hs ht hst
  rcases lt_or_ge (dist x y) s with hlt | hge
  · exact ⟨y, hlt, by rwa [dist_self]⟩
  obtain ⟨γ, hγ⟩ := hd.exists_path hA hst
  -- a number `s' < s` such that the rest of a path of length less than `s + t` is shorter than `t`
  set L := (eVariationOn γ univ).toReal
  have hL : eVariationOn γ univ = ENNReal.ofReal L := (ENNReal.ofReal_toReal hγ.ne_top).symm
  have hLst : L < s + t := by
    rw [hL, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at hγ
    exact hγ
  obtain ⟨s', hs', hs's⟩ := exists_between (max_lt hs (show L - t < s by linarith))
  have hs'0 : 0 < s' := (le_max_left _ _).trans_lt hs'
  have hs't : L - t < s' := (le_max_right _ _).trans_lt hs'
  obtain ⟨τ, hτ⟩ : ∃ τ : I, dist x (γ τ) = s' := by
    have hc : Continuous fun τ : I => dist x (γ τ) := continuous_const.dist γ.continuous
    refine mem_range_of_exists_le_of_exists_ge hc ⟨0, ?_⟩ ⟨1, ?_⟩
    · rw [γ.source, dist_self]
      exact hs'0.le
    · rw [γ.target]
      linarith
  refine ⟨γ τ, by rw [hτ]; exact hs's, ?_⟩
  have h1 := γ.edist_add_edist_le_eVariationOn τ
  rw [hL, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hτ] at h1
  linarith

/-- A map to hyperbolic space that is near each point a chart followed by an isometry maps small
balls isometrically onto balls cut with half-spaces. -/
theorem isLocalSide {f : M → UpperHalfSpace}
    (hf : ∀ x, ∃ φ ∈ A, x ∈ φ.source ∧ ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ᶠ y in 𝓝 x, f y = g (φ y)) : IsLocalSide f := by
  intro x
  obtain ⟨φ, hφ, hx, g, hg⟩ := hf x
  obtain ⟨k, hk, r, hr, hrk⟩ := hA.exists_closedBall_subset hφ (φ.map_source hx)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hg
  have hrk' : closedBall (φ x) (3 * min r ε) ∩ k '' side ⊆ φ.target :=
    (inter_subset_inter_left _ (closedBall_subset_closedBall
      (by linarith [min_le_left r ε]))).trans hrk
  have hball := hd.ball_eq hA hφ hk hx hrk'
  have hfg : ∀ y ∈ ball x (min r ε), f y = g (φ y) :=
    fun y hy => hsub (ball_subset_ball (min_le_right _ _) hy)
  refine ⟨min r ε, lt_min hr hε, fun a ha b hb => ?_, k.trans g, ?_⟩
  · rw [hfg a ha, hfg b hb, g.dist_eq]
    rw [hball] at ha hb
    exact hd.dist_eq hA hφ hk hrk' ha.1 ha.2 hb.1 hb.2
  · have h1 : f '' ball x (min r ε) = g '' (φ '' ball x (min r ε)) := by
      rw [image_image]
      exact image_congr hfg
    rw [h1, hd.image_ball hA hφ hk hx hrk', image_inter g.injective, image_image, g.image_ball,
      hfg x (mem_ball_self (lt_min hr hε))]
    rfl

end IsPathDistance

end ComparisonTheorems.GeodesicBoundary
