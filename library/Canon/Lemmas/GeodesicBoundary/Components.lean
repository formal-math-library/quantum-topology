/-
The components of the boundary of a manifold with totally geodesic boundary.
-/
import Canon.Lemmas.GeodesicBoundary.Orbit

/-!
# Boundary components and boundary planes

Let `M` be identified with the orbit space of a closed convex region `D` of hyperbolic 3-space,
bounded by totally geodesic planes, under a group of isometries.  The boundary of `M` is the image
of the frontier of `D`.  Each plane in the frontier is a lift of a boundary component: it is mapped
onto a connected component of the boundary, and it is a connected component of the part of `D` over
this boundary component.

* `ComparisonTheorems.GeodesicBoundary.connectedComponentIn_frontier`: the components of the frontier of
  the region are the boundary planes.
* `ComparisonTheorems.GeodesicBoundary.connectedComponentIn_image_frontier`: the components of the
  boundary are the images of the boundary planes.
* `ComparisonTheorems.GeodesicBoundary.connectedComponentIn_preimage`: the boundary planes are the
  components of the parts of the region over the boundary components.
* `ComparisonTheorems.GeodesicBoundary.exists_planes`: the same in a covering space that a developing map
  identifies with the region.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace Checks.GeodesicBoundaryPlanes

namespace ComparisonTheorems.GeodesicBoundary

/-- If a set is the union of disjoint connected subsets that are relatively open, these are its
connected components. -/
theorem connectedComponentIn_eq_of_pairwiseDisjoint {X : Type*} [TopologicalSpace X] {B : Set X}
    {𝒞 : Set (Set X)} (hsub : ∀ C ∈ 𝒞, C ⊆ B) (hconn : ∀ C ∈ 𝒞, IsPreconnected C)
    (hdisj : 𝒞.PairwiseDisjoint id) (hnhds : ∀ x ∈ B, ∃ C ∈ 𝒞, x ∈ C ∧ C ∈ 𝓝[B] x)
    {C : Set X} (hC : C ∈ 𝒞) {x : X} (hx : x ∈ C) : connectedComponentIn B x = C := by
  have hxB : x ∈ B := hsub C hC hx
  refine Subset.antisymm (fun y hy => ?_) ((hconn C hC).subset_connectedComponentIn hx (hsub C hC))
  obtain ⟨C', hC', hx', hy'⟩ := isPreconnected_connectedComponentIn.induction₂
    (fun y z => ∃ C ∈ 𝒞, y ∈ C ∧ z ∈ C) (fun y hy => by
      obtain ⟨C, hC, hyC, hmem⟩ := hnhds y (connectedComponentIn_subset B x hy)
      exact mem_of_superset (nhdsWithin_mono y (connectedComponentIn_subset B x) hmem)
        fun z hz => ⟨C, hC, hyC, hz⟩)
    (fun y z w _ _ _ ⟨C, hC, hyC, hzC⟩ ⟨C', hC', hzC', hwC'⟩ =>
      ⟨C, hC, hyC, by rwa [hdisj.elim_set hC hC' z hzC hzC']⟩)
    (fun y z _ _ ⟨C, hC, hyC, hzC⟩ => ⟨C, hC, hzC, hyC⟩) (mem_connectedComponentIn hxB) hy
  rwa [hdisj.elim_set hC hC' x hx hx']

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- The boundary planes are relatively open in the frontier of the region. -/
theorem exists_mem_planes_mem_nhdsWithin {x : UpperHalfSpace} (hx : x ∈ frontier S.domain) :
    ∃ P ∈ planes S, x ∈ P ∧ P ∈ 𝓝[frontier S.domain] x := by
  obtain ⟨g, hgx, hplane, hside, hnear⟩ := exists_halfSpace_of_mem_frontier S hx
  refine ⟨g '' verticalPlane, ⟨?_, g, rfl⟩, ⟨g.symm x, hgx, g.apply_symm_apply x⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hplane (g y) (by rwa [g.symm_apply_apply])
  · filter_upwards [nhdsWithin_le_nhds hnear.eventually_nhds, self_mem_nhdsWithin] with y hy hyf
    exact ⟨g.symm y, (mem_frontier_iff_of_eventually S hplane hside hy).1 hyf,
      g.apply_symm_apply y⟩

/-- **The components of the frontier of the region are the boundary planes.** -/
theorem connectedComponentIn_frontier {P : Set UpperHalfSpace} (hP : P ∈ planes S)
    {x : UpperHalfSpace} (hx : x ∈ P) : connectedComponentIn (frontier S.domain) x = P := by
  refine connectedComponentIn_eq_of_pairwiseDisjoint (fun P hP => hP.1) ?_
    (pairwiseDisjoint_planes S) (fun x hx => exists_mem_planes_mem_nhdsWithin S hx) hP hx
  rintro _ ⟨-, g, rfl⟩
  exact isPreconnected_verticalPlane.image g g.continuous.continuousOn

/-- The image of a boundary plane under an element of the group is a boundary plane. -/
theorem image_mem_planes {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    {P : Set UpperHalfSpace} (hP : P ∈ planes S) : g '' P ∈ planes S := by
  obtain ⟨hsub, h, rfl⟩ := hP
  refine ⟨?_, h.trans g, image_image g h verticalPlane⟩
  have := g.toHomeomorph.image_frontier S.domain
  rw [g.coe_toHomeomorph, S.image_domain g hg] at this
  rw [← this]
  exact image_mono hsub

/-- An element of the group maps frontier points of the region to frontier points. -/
theorem apply_mem_frontier {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    {x : UpperHalfSpace} (hx : x ∈ frontier S.domain) : g x ∈ frontier S.domain := by
  obtain ⟨P, hP, hxP, -⟩ := exists_mem_planes_mem_nhdsWithin S hx
  exact (image_mem_planes S hg hP).1 (mem_image_of_mem g hxP)

/-- A point of the region lies over the image of the frontier exactly when it is a frontier
point. -/
theorem proj_mem_image_frontier_iff {x : S.domain} :
    proj S x ∈ proj S '' (Subtype.val ⁻¹' frontier S.domain) ↔
      (x : UpperHalfSpace) ∈ frontier S.domain := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨g, hg, e⟩ := (proj_eq_proj_iff S).1 h
  rw [← e]
  exact apply_mem_frontier S hg hy

/-- The image of a boundary plane in the manifold is connected. -/
theorem isPreconnected_image_plane {P : Set UpperHalfSpace} (hP : P ∈ planes S) :
    IsPreconnected (proj S '' (Subtype.val ⁻¹' P)) := by
  let := S.domainAction
  refine IsPreconnected.image ?_ _ (isQuotientCoveringMap_proj S).continuous.continuousOn
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right (hP.1.trans S.isClosed.frontier_subset)]
  obtain ⟨-, g, rfl⟩ := hP
  exact isPreconnected_verticalPlane.image g g.continuous.continuousOn

/-- **The components of the boundary are the images of the boundary planes.** -/
theorem connectedComponentIn_image_frontier {P : Set UpperHalfSpace} (hP : P ∈ planes S)
    {x : S.domain} (hx : (x : UpperHalfSpace) ∈ P) :
    connectedComponentIn (proj S '' (Subtype.val ⁻¹' frontier S.domain)) (proj S x) =
      proj S '' (Subtype.val ⁻¹' P) := by
  let := S.domainAction
  refine connectedComponentIn_eq_of_pairwiseDisjoint
    (𝒞 := {C | ∃ P ∈ planes S, C = proj S '' (Subtype.val ⁻¹' P)}) ?_ ?_ ?_ ?_
    ⟨P, hP, rfl⟩ ⟨x, hx, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact image_mono (preimage_mono hP.1)
  · rintro _ ⟨P, hP, rfl⟩
    exact isPreconnected_image_plane S hP
  · -- planes whose images meet belong to one orbit
    have key : ∀ P ∈ planes S, ∀ Q ∈ planes S, ∀ a b : S.domain, (a : UpperHalfSpace) ∈ P →
        (b : UpperHalfSpace) ∈ Q → proj S a = proj S b →
        proj S '' (Subtype.val ⁻¹' P) ⊆ proj S '' (Subtype.val ⁻¹' Q) := by
      intro P hP Q hQ a b ha hb hab
      obtain ⟨g, hg, e⟩ := (proj_eq_proj_iff S).1 hab
      have hPQ : g '' P = Q := (pairwiseDisjoint_planes S).elim_set (image_mem_planes S hg hP) hQ b
        (e ▸ mem_image_of_mem g ha) hb
      rintro _ ⟨c, hc, rfl⟩
      have hgc : g c ∈ Q := hPQ ▸ mem_image_of_mem g hc
      exact ⟨⟨g c, S.isClosed.frontier_subset (hQ.1 hgc)⟩, hgc,
        ((proj_eq_proj_iff S).2 ⟨g, hg, rfl⟩).symm⟩
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hne ((key P hP Q hQ a b ha hb hab.symm).antisymm (key Q hQ P hP b a hb ha hab))
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨P, hP, hyP, hmem⟩ := exists_mem_planes_mem_nhdsWithin S hy
    refine ⟨_, ⟨P, hP, rfl⟩, ⟨y, hyP, rfl⟩, ?_⟩
    rw [mem_nhdsWithin] at hmem ⊢
    obtain ⟨U, hU, hyU, hUP⟩ := hmem
    have hopen := (isQuotientCoveringMap_proj S).isOpenQuotientMap.isOpenMap
    refine ⟨proj S '' (Subtype.val ⁻¹' U), hopen _ (hU.preimage continuous_subtype_val),
      ⟨y, hyU, rfl⟩, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hzf⟩
    exact ⟨z, hUP ⟨hz, (proj_mem_image_frontier_iff S).1 hzf⟩, rfl⟩

/-- **The boundary planes are lifts of the boundary components**: each boundary plane is a connected
component of the part of the region over its image. -/
theorem connectedComponentIn_preimage {P : Set UpperHalfSpace} (hP : P ∈ planes S)
    {x : S.domain} (hx : (x : UpperHalfSpace) ∈ P) :
    connectedComponentIn (proj S ⁻¹' (proj S '' (Subtype.val ⁻¹' P))) x = Subtype.val ⁻¹' P := by
  have hPD : P ⊆ S.domain := hP.1.trans S.isClosed.frontier_subset
  have himg : ∀ Q : Set UpperHalfSpace, Q ⊆ S.domain →
      (Subtype.val '' (Subtype.val ⁻¹' Q : Set S.domain)) = Q := fun Q hQ => by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hQ]
  refine Subset.antisymm (fun y hy => ?_) (IsPreconnected.subset_connectedComponentIn ?_ hx
    (subset_preimage_image _ _))
  · -- the component lies in a component of the frontier
    have h1 : IsPreconnected (Subtype.val ''
        connectedComponentIn (proj S ⁻¹' (proj S '' (Subtype.val ⁻¹' P))) x) :=
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
    have h2 := h1.subset_connectedComponentIn (F := frontier S.domain) (x := (x : UpperHalfSpace))
      ⟨x, mem_connectedComponentIn (subset_preimage_image _ _ hx), rfl⟩ (by
        rintro _ ⟨z, hz, rfl⟩
        have hz' : proj S z ∈ proj S '' (Subtype.val ⁻¹' P) := connectedComponentIn_subset _ x hz
        exact (proj_mem_image_frontier_iff S).1 (image_mono (preimage_mono hP.1) hz'))
    rw [connectedComponentIn_frontier S hP hx] at h2
    exact h2 ⟨y, hy, rfl⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image, himg P hPD]
    obtain ⟨-, g, rfl⟩ := hP
    exact isPreconnected_verticalPlane.image g g.continuous.continuousOn

/-- **The boundary planes as lifts of the boundary components to a covering space.**  Let the map
`dev` identify a space `E` over the manifold with the region.  Then each boundary plane is, as a
subset of `E`, a connected component of the preimage of a component of the boundary, and it is
mapped onto this component. -/
theorem exists_planes {E : Type*} [TopologicalSpace E] {p : E → M} {dev : E → UpperHalfSpace}
    (hdev : IsEmbedding dev) (hS : S.domain = range dev)
    (hp : ∀ x, ∃ h, proj S ⟨dev x, h⟩ = p x) {B : Set M}
    (hB : B = proj S '' (Subtype.val ⁻¹' frontier S.domain)) :
    ∃ W : Set (Set UpperHalfSpace), ⋃₀ W = frontier (range dev) ∧ W.PairwiseDisjoint id ∧
      ∀ P ∈ W, (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, P = g '' verticalPlane) ∧ ∃ x, p x ∈ B ∧
        dev ⁻¹' P = connectedComponentIn (p ⁻¹' connectedComponentIn B (p x)) x ∧
        p '' (dev ⁻¹' P) = connectedComponentIn B (p x) := by
  let h : E ≃ₜ S.domain := hdev.toHomeomorph.trans (Homeomorph.setCongr hS.symm)
  obtain rfl : proj S ∘ h = p := funext fun x => (hp x).2
  refine ⟨planes S, hS ▸ (frontier_eq_sUnion S).symm, pairwiseDisjoint_planes S, fun P hP =>
    ⟨hP.2, ?_⟩⟩
  obtain ⟨g, hg⟩ := hP.2
  obtain ⟨y, hy⟩ : P.Nonempty := hg ▸ ⟨_, mem_image_of_mem g (show mk 0 1 one_pos ∈ _ from rfl)⟩
  obtain ⟨x, rfl⟩ := hS.subset (S.isClosed.frontier_subset (hP.1 hy))
  have h1 := connectedComponentIn_image_frontier S hP (x := h x) hy
  rw [← hB] at h1
  refine ⟨x, hB ▸ ⟨h x, hP.1 hy, rfl⟩, ?_, ?_⟩
  · have h2 := h.image_connectedComponentIn (x := x)
      (s := h ⁻¹' (proj S ⁻¹' (proj S '' (Subtype.val ⁻¹' P)))) ⟨h x, hy, rfl⟩
    rw [h.image_preimage, connectedComponentIn_preimage S hP hy] at h2
    rw [Function.comp_apply, h1]
    exact (congrArg (h ⁻¹' ·) h2).symm.trans (h.preimage_image _)
  · rw [Function.comp_apply, h1, image_comp]
    exact congrArg _ (h.image_preimage (Subtype.val ⁻¹' P))

end ComparisonTheorems.GeodesicBoundary
