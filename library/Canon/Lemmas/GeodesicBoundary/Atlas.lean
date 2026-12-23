/-
The half-space atlas of the orbit space of a region bounded by planes.
-/
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Lemmas.GeodesicBoundary.Chart

/-!
# The half-space atlas of an orbit space

Let `M` be identified with the orbit space of a closed convex region `D` of hyperbolic 3-space `H³`,
bounded by totally geodesic planes, under a group `Γ` of isometries that acts freely and properly
discontinuously.  Then `M` has an atlas of charts onto relatively open subsets of closed half-spaces
whose transition maps are restrictions of isometries, and the points that its charts send to the
bounding planes are the images of the frontier points of `D`.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

/-- A relatively open subset of a closed half-space lies in the closure of its interior. -/
theorem inter_image_side_subset_closure_interior {U : Set UpperHalfSpace} (hU : IsOpen U)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    U ∩ g '' side ⊆ closure (interior (U ∩ g '' side)) := by
  rintro _ ⟨hy, y, hy', rfl⟩
  refine mem_closure_iff.2 fun V hV hyV => ?_
  -- a point of the half-space off its plane, close to the given point
  obtain ⟨z, hz, hpos⟩ : ∃ z ∈ g ⁻¹' (U ∩ V), 0 < z.z.re := by
    rcases (show (0 : ℝ) ≤ y.z.re from hy').eq_or_lt with h0 | h0
    · exact (exists_re_lt_and_gt_mem h0.symm ((hU.inter hV).preimage g.continuous) ⟨hy, hyV⟩).2
    · exact ⟨y, ⟨hy, hyV⟩, h0⟩
  refine ⟨g z, hz.2, mem_interior_iff_mem_nhds.2 (inter_mem (hU.mem_nhds hz.1) ?_)⟩
  exact g.toHomeomorph.isOpenMap.image_mem_nhds (side_mem_nhds hpos)

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- **The half-space atlas of an orbit space.**  The manifold has an atlas of charts onto relatively
open subsets of closed half-spaces, any two of which differ by one isometry, such that the inclusion
of the region into hyperbolic space develops the projection onto the manifold. -/
theorem exists_atlas : ∃ A : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace M,
    (∀ φ ∈ A.atlas, ∃ U : Set UpperHalfSpace, IsOpen U ∧
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, φ.target = U ∩ g '' side) ∧
    (∀ φ ∈ A.atlas, ∀ ψ ∈ A.atlas, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ x ∈ φ.source ∩ ψ.source, ψ x = g (φ x)) ∧
    A.IsDevelopingMap (proj S) Subtype.val := by
  obtain ⟨A, hopen, htarget, hcover, hdev, htrans⟩ := exists_charts S
  refine ⟨⟨A, hopen, fun φ hφ => ?_, hcover, fun φ hφ ψ hψ x hx => ?_⟩, htarget,
    fun φ hφ ψ hψ => (htrans φ hφ ψ hψ).imp fun g h => h.2, fun p φ hφ hp => ?_⟩
  · obtain ⟨U, hU, g, h⟩ := htarget φ hφ
    rw [h]
    exact inter_image_side_subset_closure_interior hU g
  · obtain ⟨g, -, hg⟩ := htrans φ hφ ψ hψ
    exact ⟨g, eventually_of_mem (((hopen φ hφ).inter (hopen ψ hψ)).mem_nhds hx) hg⟩
  · obtain ⟨g, -, hg⟩ := hdev φ hφ p hp
    exact ⟨g, hg⟩

/-- A chart sends the projection of a point `p` of the region to the plane that bounds its image
exactly when `p` is a frontier point. -/
theorem mem_frontier_iff_of_isDevelopingMap
    {A : GXStructure (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace M}
    (hA : A.IsDevelopingMap (proj S) Subtype.val) {φ : PartialHomeomorph M UpperHalfSpace}
    (hφ : φ ∈ A.atlas) {U : Set UpperHalfSpace} (hU : IsOpen U)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ht : φ.target = U ∩ g '' side) {p : S.domain}
    (hp : proj S p ∈ φ.source) :
    (p : UpperHalfSpace) ∈ frontier S.domain ↔ φ (proj S p) ∈ g '' verticalPlane := by
  let := S.domainAction
  have hq := isQuotientCoveringMap_proj S
  obtain ⟨h, hh⟩ := hA p φ hφ hp
  set w := φ (proj S p)
  have hw : w ∈ φ.target := φ.map_source hp
  have hpw : (p : UpperHalfSpace) = h w := hh.self_of_nhds
  -- near the image of the point the half-space of the chart is the region, moved by an isometry
  have h1 : ∀ᶠ y in 𝓝 w, h y ∈ S.domain → y ∈ g '' side := by
    have : ∀ᶠ q : S.domain in 𝓝 p, h.symm q ∈ g '' side := by
      filter_upwards [hh, hq.continuous.continuousAt.preimage_mem_nhds
        ((A.isOpen_source φ hφ).mem_nhds hp)] with q hq hqs
      rw [hq]
      change h.symm (h (φ (proj S q))) ∈ _
      rw [h.symm_apply_apply]
      exact (ht.subset (φ.map_source hqs)).2
    rw [nhds_subtype_eq_comap, eventually_comap] at this
    rw [hpw] at this
    filter_upwards [h.continuous.continuousAt.eventually this] with y hy hyD
    simpa using hy ⟨h y, hyD⟩ rfl
  have h2 : ∀ᶠ y in 𝓝 w, y ∈ g '' side → h y ∈ S.domain := by
    have hN := hq.isOpenQuotientMap.isOpenMap.image_mem_nhds hh
    have hc := φ.continuousOn_symm w hw
    rw [ContinuousWithinAt, φ.left_inv hp] at hc
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.eventually hN),
      hU.mem_nhds (ht.subset hw).1] with y hy hyU hyg
    have hyt : y ∈ φ.target := ht.superset ⟨hyU, hyg⟩
    obtain ⟨q, hq, hqy⟩ := hy hyt
    have hq : (q : UpperHalfSpace) = h (φ (proj S q)) := hq
    rw [hqy, φ.right_inv hyt] at hq
    exact hq ▸ q.2
  constructor
  · intro hpf
    by_contra hne
    refine hpf.2 (mem_interior_iff_mem_nhds.2 ?_)
    have h3 : h ⁻¹' S.domain ∈ 𝓝 w := by
      filter_upwards [h2, image_side_mem_nhds (ht.subset hw).2 hne] with y hy hy'
      exact hy hy'
    have := h.toHomeomorph.isOpenMap.image_mem_nhds h3
    rw [hpw]
    exact mem_of_superset this (image_preimage_subset h S.domain)
  · rintro ⟨a, ha, haw⟩
    refine ⟨subset_closure p.2, fun hint => side_notMem_nhds ha ?_⟩
    rw [hpw, mem_interior_iff_mem_nhds] at hint
    have h3 : g '' side ∈ 𝓝 (g a) := by
      rw [haw]
      filter_upwards [h1, h.continuous.continuousAt.preimage_mem_nhds hint] with y hy hy'
      exact hy hy'
    have := g.continuous.continuousAt.preimage_mem_nhds h3
    rwa [preimage_image_eq _ g.injective] at this

end ComparisonTheorems.GeodesicBoundary
