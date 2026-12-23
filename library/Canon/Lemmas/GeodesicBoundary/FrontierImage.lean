/-
The frontier of the region of a quotient structure lies over the boundary of the manifold.
-/
import Canon.Lemmas.GeodesicBoundary.TopologicalBoundary
import Canon.Lemmas.Hyperbolic.GeodesicBoundaryHalfSpace

/-!
# The frontier of the region and the boundary of the manifold

Let `M` be the orbit space of a region `D` of hyperbolic 3-space, with an atlas of charts onto open
parts of closed half-spaces, such that the projection `D → M` is near each point an isometry in the
charts.  Then the frontier of `D` is mapped onto the boundary of the manifold `M`.

* `ComparisonTheorems.GeodesicBoundary.mem_frontier_iff_mem_boundary`: the points over the boundary.
* `ComparisonTheorems.GeodesicBoundary.image_frontier_eq_boundary`: the image of the frontier.
-/

open Set Topology Filter Hyperbolic Hyperbolic.UpperHalfSpace
open scoped Manifold

namespace ComparisonTheorems.GeodesicBoundary

variable {M : Type*} [TopologicalSpace M]

/-- The projection of the region of a quotient structure onto the space is an open map. -/
theorem isOpenMap_proj (Q : GeodesicBoundaryStructure M) :
    IsOpenMap fun x : Q.domain => Q.homeomorph.symm (Quot.mk _ x) := by
  let := Q.domainAction
  exact Q.homeomorph.symm.isOpenMap.comp Q.isQuotientCoveringMap_mk.isCoveringMap.isOpenMap

/-- A point of the region lies on its frontier exactly when it lies over the boundary of the
manifold. -/
theorem mem_frontier_iff_mem_boundary (Q : GeodesicBoundaryStructure M) {x : Q.domain}
    {φ : PartialHomeomorph M UpperHalfSpace} (hs : IsOpen φ.source) {U : Set UpperHalfSpace}
    (hU : IsOpen U) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hφ : φ.target = U ∩ g '' side)
    (hx : Q.homeomorph.symm (Quot.mk _ x) ∈ φ.source) {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hdev : ∀ᶠ y in 𝓝 x, φ (Q.homeomorph.symm (Quot.mk _ y)) = h y) :
    (x : UpperHalfSpace) ∈ frontier Q.domain ↔
      Q.homeomorph.symm (Quot.mk _ x) ∈ TopManifold.boundary 3 M := by
  set p : Q.domain → M := fun x => Q.homeomorph.symm (Quot.mk _ x) with hp
  have hpc : Continuous p := Q.homeomorph.symm.continuous.comp continuous_quot_mk
  have hhx : φ (p x) = h x := hdev.self_of_nhds
  rw [mem_boundary_iff hs hU hφ hx, Q.isClosed.frontier_eq, Set.mem_sdiff,
    and_iff_right x.2, mem_interior_iff_mem_nhds,
    show Q.homeomorph.symm (Quot.mk _ x) = p x from rfl, hhx]
  -- the points near `x` where the projection is `h` in the chart
  have hW : {y | φ (p y) = h y ∧ p y ∈ φ.source} ∈ 𝓝 x :=
    hdev.and (hpc.continuousAt.preimage_mem_nhds (hs.mem_nhds hx))
  constructor
  · intro hint
    by_contra hpl
    have hxs : h x ∈ φ.target := hhx ▸ φ.map_source hx
    have hT : φ.target ∈ 𝓝 (h x) := by
      rw [hφ] at hxs ⊢
      exact inter_mem (hU.mem_nhds hxs.1) (image_side_mem_nhds hxs.2 hpl)
    -- the image of the region under `h` contains the points near `h x`
    have hback : φ.symm ⁻¹' (p '' {y | φ (p y) = h y ∧ p y ∈ φ.source}) ∈ 𝓝 (h x) := by
      have hc := (φ.continuousOn_symm (h x) hxs).continuousAt hT
      refine hc.preimage_mem_nhds ?_
      rw [← hhx, φ.left_inv hx]
      exact (isOpenMap_proj Q).image_mem_nhds hW
    have hD : h ⁻¹' (h '' Q.domain) ∈ 𝓝 (x : UpperHalfSpace) := by
      refine h.continuous.continuousAt.preimage_mem_nhds (mem_of_superset (inter_mem hT hback) ?_)
      rintro y ⟨hy, w, ⟨hw, -⟩, e⟩
      exact ⟨w, w.2, by rw [← hw, e, φ.right_inv hy]⟩
    rw [preimage_image_eq _ h.injective] at hD
    exact hint hD
  · rintro ⟨q, hq, hqx⟩ hint
    have h1 : Subtype.val '' {y | φ (p y) = h y ∧ p y ∈ φ.source} ∈ 𝓝 (x : UpperHalfSpace) := by
      rw [← nhdsWithin_eq_nhds.2 hint, nhdsWithin_eq_map_subtype_coe x.2]
      exact image_mem_map hW
    have h2 : g '' side ∈ 𝓝 (g q) := by
      rw [hqx]
      refine mem_of_superset (h.toHomeomorph.isOpenMap.image_mem_nhds h1) ?_
      rintro _ ⟨_, ⟨y, ⟨hy, hys⟩, rfl⟩, rfl⟩
      exact (hφ.subset (show h y ∈ φ.target from hy ▸ φ.map_source hys)).2
    have h3 := g.continuous.continuousAt.preimage_mem_nhds h2
    rw [preimage_image_eq _ g.injective] at h3
    exact side_notMem_nhds hq h3

/-- **The frontier of the region is mapped onto the boundary of the manifold**: let the projection
of the region of a quotient structure be near each point an isometry in the charts of an atlas,
whose charts map onto open parts of closed half-spaces. -/
theorem image_frontier_eq_boundary [ChartedSpace (EuclideanHalfSpace 3) M]
    {A : Set (PartialHomeomorph M UpperHalfSpace)} (ho : ∀ φ ∈ A, IsOpen φ.source)
    (ht : ∀ φ ∈ A, ∃ (U : Set UpperHalfSpace) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      IsOpen U ∧ φ.target = U ∩ g '' side)
    (hc : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source) (Q : GeodesicBoundaryStructure M)
    (hdev : ∀ x : Q.domain, ∀ φ ∈ A, Q.homeomorph.symm (Quot.mk _ x) ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ y in 𝓝 x, φ (Q.homeomorph.symm (Quot.mk _ y)) = g y) :
    (fun x : Q.domain => Q.homeomorph.symm (Quot.mk _ x)) ''
      {x | (x : UpperHalfSpace) ∈ frontier Q.domain} = (𝓡∂ 3).boundary M := by
  have key : ∀ x : Q.domain, (x : UpperHalfSpace) ∈ frontier Q.domain ↔
      Q.homeomorph.symm (Quot.mk _ x) ∈ (𝓡∂ 3).boundary M := fun x => by
    obtain ⟨φ, hφ, hx⟩ := hc (Q.homeomorph.symm (Quot.mk _ x))
    obtain ⟨U, g, hU, htφ⟩ := ht φ hφ
    obtain ⟨h, hh⟩ := hdev x φ hφ hx
    rw [mem_frontier_iff_mem_boundary Q (ho φ hφ) hU htφ hx hh,
      TopManifold.Charts.boundary_eq_modelBoundary]
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).1 hx
  · intro hm
    obtain ⟨x, hx⟩ := Quot.mk_surjective (Q.homeomorph m)
    have e : Q.homeomorph.symm (Quot.mk _ x) = m := by rw [hx, Q.homeomorph.symm_apply_apply]
    exact ⟨x, (key x).2 (by rwa [e]), e⟩

end ComparisonTheorems.GeodesicBoundary
