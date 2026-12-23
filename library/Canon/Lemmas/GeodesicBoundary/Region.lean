/-
Complete spaces that develop into hyperbolic 3-space by local isometries onto half-balls.
-/
import Canon.Lemmas.GeodesicBoundary.Planes
import Canon.Lemmas.GeodesicBoundary.Proper
import Canon.Lemmas.Geometry.CATZero.Segments
import Canon.Lemmas.Hyperbolic.HalfSpaceLocalGeodesic
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Developing maps of complete spaces with totally geodesic boundary

Let `E` be a complete metric space whose distance is the infimum of the lengths of paths, and let
`dev : E → H³` map a ball about each point isometrically onto a ball of hyperbolic 3-space cut with
a closed half-space.  Then `dev` is an isometry onto a closed convex region whose frontier is made
of totally geodesic planes.

By the theorem of Hopf and Rinow two points of `E` are joined by a shortest path.  Half-spaces are
convex, so `dev` maps it to a local geodesic of hyperbolic space, and this is a geodesic.

* `ComparisonTheorems.GeodesicBoundary.IsLocalSide`: the hypothesis on `dev`.
* `ComparisonTheorems.GeodesicBoundary.IsLocalSide.isometry`: `dev` preserves distances.
* `ComparisonTheorems.GeodesicBoundary.IsLocalSide.isClosed_range`,
  `ComparisonTheorems.GeodesicBoundary.IsLocalSide.convex_range`,
  `ComparisonTheorems.GeodesicBoundary.IsLocalSide.interior_range_nonempty`,
  `ComparisonTheorems.GeodesicBoundary.IsLocalSide.exists_plane`: the region.
* `ComparisonTheorems.GeodesicBoundary.IsLocalSide.mem_frontier_iff`: the points over its frontier.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary

variable {E : Type*} [MetricSpace E] {dev : E → UpperHalfSpace}

/-- The map `dev` maps a ball about each point isometrically onto the ball of the same radius about
the image of the point, cut with a closed half-space of hyperbolic 3-space. -/
def IsLocalSide (dev : E → UpperHalfSpace) : Prop :=
  ∀ x, ∃ r > 0, (∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (dev a) (dev b) = dist a b) ∧
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, dev '' ball x r = g '' side ∩ ball (dev x) r

namespace IsLocalSide

/-- A complete space with such a map is locally compact. -/
theorem weaklyLocallyCompactSpace [CompleteSpace E] (h : IsLocalSide dev) :
    WeaklyLocallyCompactSpace E := by
  refine ⟨fun x => ?_⟩
  obtain ⟨r, hr, hdist, -⟩ := h x
  refine ⟨closedBall x (r / 2), ?_, closedBall_mem_nhds x (half_pos hr)⟩
  have hsub : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have : CompleteSpace (closedBall x (r / 2)) := isClosed_closedBall.completeSpace_coe
  have hf : Isometry fun y : closedBall x (r / 2) => dev y := Isometry.of_dist_eq fun a b =>
    hdist a (hsub a.2) b (hsub b.2)
  have hc := hf.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (dev x) (r / 2))
  have huniv : (fun y : closedBall x (r / 2) => dev y) ⁻¹' closedBall (dev x) (r / 2) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rw [mem_preimage, mem_closedBall, hdist y (hsub y.2) x (mem_ball_self hr)]
    exact y.2
  rw [huniv] at hc
  exact isCompact_iff_isCompact_univ.2 hc

/-- Over a shortest path lies a geodesic line of hyperbolic space: two points `x` and `y` at
distance `L` are mapped to the points with parameters `0` and `L` of a geodesic line, and the points
between them lie in the image of `dev`. -/
theorem exists_line [CompleteSpace E] (hE : HasPointsBetween E) (h : IsLocalSide dev) (x y : E) :
    ∃ c : ℝ → UpperHalfSpace, Isometry c ∧ c 0 = dev x ∧ c (dist x y) = dev y ∧
      ∀ s ∈ Icc 0 (dist x y), c s ∈ range dev := by
  have := h.weaklyLocallyCompactSpace
  have := hE.properSpace
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨c, hc, h0, -⟩ := exists_isometry_geodesic (dev x) (dev x)
    refine ⟨c, hc, h0, by rw [dist_self, h0], fun s hs => ?_⟩
    rw [dist_self, Icc_self, mem_singleton_iff] at hs
    exact ⟨x, by rw [hs, h0]⟩
  obtain ⟨γ, h0, h1, hγ⟩ := Metric.hasGeodesics_of_approx
    (fun y z ε hε => hE.exists_approx_midpoint y z hε) x y
  set L := dist x y
  have hL : 0 < L := dist_pos.2 hxy
  choose r hr hdist hg using h
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall x L)
    (fun z => isOpen_ball (x := z) (ε := r z)) fun z _ => mem_iUnion.2 ⟨z, mem_ball_self (hr z)⟩
  have hI : ∀ u ∈ Icc (0 : ℝ) L, u / L ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg hu.1 hL.le, (div_le_one hL).2 hu.2⟩
  have hγd : ∀ u ∈ Icc (0 : ℝ) L, ∀ v ∈ Icc (0 : ℝ) L,
      dist (γ (u / L)) (γ (v / L)) = |u - v| := by
    intro u hu v hv
    rw [hγ _ (hI u hu) _ (hI v hv), ← sub_div, abs_div, abs_of_pos hL, mul_div_cancel₀ _ hL.ne']
  have h0L : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  obtain ⟨c, hc, heq⟩ := Geodesic.exists_isometry_eqOn_of_local (J := Icc 0 L) ordConnected_Icc
    (q := fun u => dev (γ (u / L))) hδ fun u hu v hv huv => by
      have hmem : γ (u / L) ∈ closedBall x L := by
        rw [mem_closedBall, dist_comm, ← h0]
        have := hγd 0 h0L u hu
        rw [zero_div, zero_sub, abs_neg, abs_of_nonneg hu.1] at this
        rw [this]
        exact hu.2
      obtain ⟨z, hz⟩ := hleb _ hmem
      show dist (dev (γ (u / L))) (dev (γ (v / L))) = |u - v|
      rw [hdist z _ (hz (mem_ball_self hδ)) _ (hz ?_), hγd u hu v hv]
      rw [mem_ball, dist_comm, hγd u hu v hv]
      exact huv
  refine ⟨c, hc, ?_, ?_, fun s hs => ⟨γ (s / L), heq hs⟩⟩
  · rw [← heq h0L]
    simp only [zero_div, h0]
  · rw [← heq hLL]
    simp only [div_self hL.ne', h1]

/-- The part of the image of an isometry in a ball about an image point is the image of a ball. -/
theorem range_inter_ball (hdev : Isometry dev) (x : E) (r : ℝ) :
    range dev ∩ ball (dev x) r = dev '' ball x r := by
  ext p
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨y, by rwa [mem_ball, hdev.dist_eq] at hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_range_self y, by rwa [mem_ball, hdev.dist_eq]⟩

variable [CompleteSpace E] (hE : HasPointsBetween E) (h : IsLocalSide dev)

include hE h

/-- **The developing map of a complete space with totally geodesic boundary** preserves
distances. -/
theorem isometry : Isometry dev := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨c, hc, h0, h1, -⟩ := exists_line hE h x y
  rw [← h0, ← h1, hc.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]

/-- The developed image of a complete space is closed. -/
theorem isClosed_range : IsClosed (range dev) :=
  (isometry hE h).isClosedEmbedding.isClosed_range

/-- The developed image contains the geodesic segment of two of its points. -/
theorem convex_range : ∀ p ∈ range dev, ∀ q ∈ range dev, ∀ x,
    dist p x + dist x q = dist p q → x ∈ range dev := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x hx
  rcases eq_or_ne a b with rfl | hab
  · rw [dist_self, dist_comm x, ← two_mul] at hx
    exact ⟨a, dist_eq_zero.1 (by linarith)⟩
  obtain ⟨c, hc, h0, h1, hrange⟩ := exists_line hE h a b
  have hL : dist (dev a) (dev b) = dist a b := (isometry hE h).dist_eq a b
  set s := dist (dev a) x
  have hs : s ∈ Icc 0 (dist a b) := ⟨dist_nonneg, by
    linarith [dist_nonneg (x := x) (y := dev b)]⟩
  have : x = c s := eq_of_dist_eq_of_isometry hc (s := 0) (s' := dist a b) (dist_pos.2 hab).ne
    (by rw [h0, dist_comm, ← h0, hc.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs.1, h0])
    (by rw [h1, ← h1, hc.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2]),
      h1]; linarith)
  rw [this]
  exact hrange s hs

/-- Near each of its points the developed image is a closed half-space. -/
theorem exists_inter_ball_eq : ∀ p ∈ range dev, ∃ r > 0,
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, range dev ∩ ball p r = g '' side ∩ ball p r := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, hr, -, g, hg⟩ := h x
  exact ⟨r, hr, g, by rw [← hg, range_inter_ball (isometry hE h)]⟩

/-- **The frontier of the developed image is made of planes**, and the image lies on one side of
each of them. -/
theorem exists_plane {p : UpperHalfSpace} (hp : p ∈ frontier (range dev)) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, p ∈ g '' verticalPlane ∧ range dev ⊆ g '' side ∧
      g '' verticalPlane ⊆ frontier (range dev) :=
  exists_plane_subset_frontier (isClosed_range hE h) (convex_range hE h)
    (exists_inter_ball_eq hE h) hp

/-- The developed image has interior points. -/
theorem interior_range_nonempty [Nonempty E] : (interior (range dev)).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty E›
  obtain ⟨r, hr, g, hD⟩ := exists_inter_ball_eq hE h (dev x) (mem_range_self x)
  exact (interior_image_side_inter_ball_nonempty g
    (hD.subset ⟨mem_range_self x, mem_ball_self hr⟩).1 hr).mono
    (interior_mono (hD.superset.trans inter_subset_left))

/-- A point lies over the frontier of the developed image exactly when it lies over the plane that
bounds the image near it. -/
theorem mem_frontier_iff {x : E} {r : ℝ} (hr : 0 < r) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : dev '' ball x r = g '' side ∩ ball (dev x) r) :
    dev x ∈ frontier (range dev) ↔ dev x ∈ g '' verticalPlane := by
  rw [← range_inter_ball (isometry hE h)] at hg
  have hx : dev x ∈ g '' side := (hg.subset ⟨mem_range_self x, mem_ball_self hr⟩).1
  rw [(isClosed_range hE h).frontier_eq, Set.mem_sdiff, mem_interior_iff_mem_nhds]
  refine ⟨fun hfr => ?_, fun hpl => ⟨mem_range_self x, fun hint => ?_⟩⟩
  · by_contra hpl
    exact hfr.2 (mem_of_superset (inter_mem (image_side_mem_nhds hx hpl)
      (isOpen_ball.mem_nhds (mem_ball_self hr))) (hg.superset.trans inter_subset_left))
  · obtain ⟨q, hq, hqx⟩ := hpl
    have h1 : g '' side ∈ 𝓝 (g q) := by
      rw [hqx]
      exact mem_of_superset (inter_mem hint (isOpen_ball.mem_nhds (mem_ball_self hr)))
        (hg.subset.trans inter_subset_left)
    have h2 := g.continuous.continuousAt.preimage_mem_nhds h1
    rw [preimage_image_eq _ g.injective] at h2
    exact side_notMem_nhds hq h2

end IsLocalSide

end ComparisonTheorems.GeodesicBoundary
