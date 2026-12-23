/-
Complete half-space atlases come from regions bounded by planes.
-/
import Canon.Lemmas.GeodesicBoundary.CoverDeveloping
import Canon.Lemmas.GeodesicBoundary.LiftAtlas
import Canon.Lemmas.GeodesicBoundary.Uniformise

/-!
# The developing map of a complete half-space atlas

Let `A` be an atlas of a connected space `M` by charts onto relatively open subsets of closed
half-spaces of hyperbolic 3-space `H³`, and let `M` be complete for the path distance of `A`.  Let
`p : E → M` be the universal covering, with its path distance, and `dev : E → H³` a developing map.
Then `dev` is an isometry onto a closed convex region bounded by planes, and it identifies `M` with
the orbit space of this region by the holonomy group.

* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.isometry`: the developing map preserves distances.
* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.range_mem_nhds_iff`: the points over the interior.
* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.exists_structure`: the orbit space.
-/

open Set Filter Topology Hyperbolic Metric
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

/-- A chart onto an open piece of a closed half-space maps onto a neighbourhood of the image of a
point exactly when this image does not lie on the bounding plane. -/
theorem target_mem_nhds_iff {V : Set UpperHalfSpace} (hV : IsOpen V)
    (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) {q : UpperHalfSpace} (hq : q ∈ V ∩ k '' side) :
    V ∩ k '' side ∈ 𝓝 q ↔ q ∉ k '' verticalPlane := by
  constructor
  · rintro h ⟨a, ha, rfl⟩
    have h1 := k.continuous.continuousAt.preimage_mem_nhds (mem_of_superset h inter_subset_right)
    rw [preimage_image_eq _ k.injective] at h1
    exact side_notMem_nhds ha h1
  · exact fun h => inter_mem (hV.mem_nhds hq.1) (image_side_mem_nhds hq.2 h)

/-- A partial homeomorphism with open domain maps the neighbourhoods of a point to the
neighbourhoods of its image in the range. -/
theorem map_nhds_eq_of_isOpen_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : PartialHomeomorph X Y} (hφ : IsOpen φ.source) {x : X} (hx : x ∈ φ.source) :
    map φ (𝓝 x) = 𝓝[φ.target] (φ x) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨φ.continuousOn.continuousAt (hφ.mem_nhds hx),
    mem_of_superset (hφ.mem_nhds hx) fun y hy => φ.map_source hy⟩) fun s hs => ?_
  have h1 := φ.continuousOn_symm (φ x) (φ.map_source hx)
  rw [ContinuousWithinAt, φ.left_inv hx] at h1
  filter_upwards [h1 hs, self_mem_nhdsWithin] with y hy hyt
  rwa [mem_preimage, mem_preimage, φ.right_inv hyt] at hy

namespace IsDeveloping

variable {M E : Type*} [MetricSpace E] {p : E → M} {dev : E → UpperHalfSpace}

section Topology

variable [TopologicalSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- A developing map maps small balls isometrically onto balls cut with half-spaces. -/
theorem isLocalSide (h : IsDeveloping A p dev) (hA : IsHalfSpaceAtlas A) (hp : IsLocalHomeomorph p)
    (hd : IsPathDistance (liftAtlas A p) fun x y => edist x y) : IsLocalSide dev := by
  refine hd.isLocalSide (hA.liftAtlas hp) fun e => ?_
  obtain ⟨φ, hφ, he⟩ := hA.exists_mem_source (p e)
  obtain ⟨ψ, hψ, heψ, hψφ⟩ := hA.exists_mem_liftAtlas hp hφ he
  obtain ⟨g, hg⟩ := h φ hφ e he
  refine ⟨ψ, hψ, heψ, g, ?_⟩
  filter_upwards [hg, hψ.1.1.mem_nhds heψ] with q hq hqψ
  rw [hq, (hψφ q hqψ).2]

end Topology

variable [MetricSpace M] [CompleteSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)}
  (h : IsDeveloping A p dev) (hA : IsHalfSpaceAtlas A) (hp : IsCoveringMap p)
  (hd : IsPathDistance A fun x y => edist x y)
  (hd' : IsPathDistance (liftAtlas A p) fun x y => edist x y)

include h hA hp hd hd'

/-- **The developing map of a complete atlas preserves distances.** -/
theorem isometry : Isometry dev :=
  have := hd.completeSpace_of_isCoveringMap hA hp hd'
  IsLocalSide.isometry (hd'.hasPointsBetween (hA.liftAtlas hp.isLocalHomeomorph))
    (h.isLocalSide hA hp.isLocalHomeomorph hd')

/-- The developed image is a neighbourhood of the image of a point exactly when the chart maps onto
a neighbourhood of the image of the point below. -/
theorem range_mem_nhds_iff {φ : PartialHomeomorph M UpperHalfSpace} (hφ : φ ∈ A) {e : E}
    (he : p e ∈ φ.source) : range dev ∈ 𝓝 (dev e) ↔ φ.target ∈ 𝓝 (φ (p e)) := by
  obtain ⟨g, hg⟩ := h φ hφ e he
  have h1 : 𝓝[range dev] (dev e) = map g (𝓝[φ.target] (φ (p e))) := by
    rw [← map_nhds_eq_of_isOpen_source (hA.isOpen_source φ hφ) he,
      ← hp.isLocalHomeomorph.map_nhds_eq, map_map, map_map,
      ← (h.isometry hA hp hd hd').isEmbedding.map_nhds_eq]
    exact map_congr hg
  have h2 : 𝓝 (dev e) = map g (𝓝 (φ (p e))) := by
    rw [hg.self_of_nhds]
    exact (g.toHomeomorph.map_nhds_eq _).symm
  rw [← nhdsWithin_eq_nhds, h1, h2, (map_injective g.injective).eq_iff, nhdsWithin_eq_nhds]

/-- **A complete space with totally geodesic boundary is an orbit space.** The region is the image
of the developing map of the universal covering, the group is the holonomy group, and the developing
map covers the identification of the space with the orbit space. -/
theorem exists_structure [ConnectedSpace M] [SimplyConnectedSpace E]
    {hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hhol : ∀ (T : deckTransformations p) (e : E), dev ((T : E ≃ₜ E) e) = hol T (dev e))
    (hbd : ∃ φ ∈ A, ∃ x ∈ φ.source, φ.target ∉ 𝓝 (φ x)) :
    ∃ S : GeodesicBoundaryStructure M, S.domain = range dev ∧ S.Γ = hol.range ∧
      ∀ (e : E) (he : dev e ∈ S.domain), S.homeomorph (p e) = Quot.mk _ ⟨dev e, he⟩ := by
  have hcov := hA.exists_mem_source
  have := hd.completeSpace_of_isCoveringMap hA hp hd'
  have hq := isQuotientCoveringMap_deck hp hA.isSideChart hcov
  refine IsLocalSide.exists_structure (hd'.hasPointsBetween (hA.liftAtlas hp.isLocalHomeomorph))
    (h.isLocalSide hA hp.isLocalHomeomorph hd') hq hhol ?_
  obtain ⟨φ, hφ, x, hx, hφx⟩ := hbd
  obtain ⟨e, rfl⟩ := hq.surjective x
  refine ⟨dev e, subset_closure (mem_range_self e), fun hint => hφx ?_⟩
  exact (h.range_mem_nhds_iff hA hp hd hd' hφ hx).1 (mem_interior_iff_mem_nhds.1 hint)

end IsDeveloping

end ComparisonTheorems.GeodesicBoundary
