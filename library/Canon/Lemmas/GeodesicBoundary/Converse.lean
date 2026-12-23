/-
The orbit space of a convex region of hyperbolic space as a hyperbolic manifold with boundary.
-/
import Canon.Hyperbolic.GeodesicBoundary.PathMetric
import Canon.Lemmas.GeodesicBoundary.GXStructure
import Canon.Lemmas.GeodesicBoundary.Length
import Canon.Lemmas.GeodesicBoundary.UniversalCovering

/-!
# Orbit spaces of convex regions are complete hyperbolic manifolds with boundary

Let `M` be the orbit space of a convex region `D` of hyperbolic 3-space `H³` that is bounded by
planes.  It has an atlas of half-space charts for which the inclusion of `D` is a development.
Every such atlas is complete, and its boundary is the image of the frontier of `D`.

## Main results

* `ComparisonTheorems.GeodesicBoundary.exists_atlas_isDevelopment`: the atlas.
* `ComparisonTheorems.GeodesicBoundary.boundary_eq_image_frontier`: its boundary.
* `ComparisonTheorems.GeodesicBoundary.isComplete_of_isDevelopment`: it is complete.
-/

open Set Filter Topology Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

/-- The frontier of a closed half-space is the plane that bounds it. -/
theorem frontier_image_side (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    frontier (g '' side) = g '' verticalPlane := by
  rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier, isClosed_side.frontier_eq]
  refine congrArg _ (Subset.antisymm (fun p hp => ?_) fun p hp => ?_)
  · by_contra hne
    exact hp.2 (mem_interior_iff_mem_nhds.2 (side_mem_nhds (lt_of_le_of_ne hp.1 (Ne.symm hne))))
  · exact ⟨verticalPlane_subset_side hp,
      fun h => side_notMem_nhds hp (mem_interior_iff_mem_nhds.1 h)⟩

variable {M : Type*} [TopologicalSpace M] (T : GeodesicBoundaryStructure M)

/-- **The half-space atlas of an orbit space.**  The manifold has an atlas of half-space charts, any
two of which differ by one isometry, such that the inclusion of the region is a development. -/
theorem exists_atlas_isDevelopment : ∃ S : Atlas M,
    S.IsDevelopment (regionProj T) Subtype.val ∧
    ∀ φ ∈ S.atlas, ∀ ψ ∈ S.atlas, ∃ g : H3 ≃ᵢ H3, ∀ x ∈ φ.source ∩ ψ.source, ψ x = g (φ x) := by
  obtain ⟨A, hA, htrans, hdev⟩ := exists_atlas T
  refine ⟨.ofGXStructure A fun φ hφ => ?_, Atlas.isDevelopment_ofGXStructure.2 hdev,
    forall_mem_image.2 fun φ hφ => forall_mem_image.2 (htrans φ hφ)⟩
  obtain ⟨U, hU, g, h⟩ := hA φ hφ
  exact ⟨g '' side, ⟨g, rfl⟩, U, hU, h⟩

variable {T} {S : Atlas M}

/-- Let a development along `p : E → M` be a homeomorphism onto the region of a presentation of
`M` as an orbit space, and let it carry `p` to the projection from the region.  Then the inclusion
of the region is a development. -/
theorem isDevelopment_regionProj {E : Type*} [TopologicalSpace E] {p : C(E, M)} {dev : E → H3}
    (hdev : S.IsDevelopment p dev) (hind : IsInducing dev) (hT : region T = range dev)
    (hp : ∀ x, ∃ h, regionProj T ⟨dev x, h⟩ = p x) :
    S.IsDevelopment (regionProj T) Subtype.val := by
  rintro ⟨_, ha⟩ φ hφ hx
  obtain ⟨x, rfl⟩ := hT.subset ha
  obtain ⟨_, hpx⟩ := hp x
  obtain ⟨g, hg⟩ := hdev x φ hφ (hpx ▸ hx)
  rw [hind.nhds_eq_comap, eventually_comap] at hg
  refine ⟨g, (continuous_subtype_val.continuousAt.eventually hg).mono ?_⟩
  rintro ⟨_, hb⟩ h
  obtain ⟨y, rfl⟩ := hT.subset hb
  obtain ⟨_, hpy⟩ := hp y
  rw [hpy]
  exact h y rfl

variable (h : S.IsDevelopment (regionProj T) Subtype.val)
include h

/-- The boundary of an orbit space is the image of the frontier of the region. -/
theorem boundary_eq_image_frontier :
    S.boundary = regionProj T '' (Subtype.val ⁻¹' frontier (region T)) := by
  have key {φ U g p} (hφ : φ ∈ S.atlas) := mem_frontier_iff_of_isDevelopingMap T
    (Atlas.isDevelopingMap_toGXStructure.2 h) (U := U) (g := g) (p := p) (φ := S.chart hφ) hφ
  ext x
  constructor
  · rintro ⟨φ, hφ, hx, _, ⟨g, rfl⟩, ⟨U, hU, ht⟩, hf⟩
    obtain ⟨p, rfl⟩ := surjective_proj T x
    exact ⟨p, (key hφ hU ht hx).2 ((frontier_image_side g).subset hf), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source (regionProj T p)
    obtain ⟨_, ⟨g, rfl⟩, U, hU, ht⟩ := S.exists_halfSpace φ hφ
    exact ⟨φ, hφ, hx, _, ⟨g, rfl⟩, ⟨U, hU, ht⟩, (frontier_image_side g).superset
      ((key hφ hU ht hx).1 hp)⟩

/-- The boundary of an orbit space is not empty. -/
theorem boundary_nonempty : S.boundary.Nonempty := by
  rw [boundary_eq_image_frontier h]
  obtain ⟨p, hp⟩ := T.frontier_nonempty
  exact ⟨_, ⟨p, T.isClosed.frontier_subset hp⟩, hp, rfl⟩

/-- An orbit space has a complete metric whose distance is the path distance and the distance of the
fibres of the projection. -/
theorem exists_metricSpace_pathEDist : ∃ m : MetricSpace M,
    @CompleteSpace M m.toUniformSpace ∧ (∀ x y, edist x y = S.pathEDist (.id M) x y) ∧
    (∀ a b, edist (proj T a) (proj T b) ≤ edist a b) ∧
    ∀ x y, ∃ a b, proj T a = x ∧ proj T b = y ∧ edist x y = edist a b := by
  obtain ⟨m, -, hcomp, hle, hex, hdist⟩ :=
    exists_metricSpace_iInf_eVariationOn T (Atlas.isDevelopingMap_toGXStructure.2 h)
  exact ⟨m, hcomp, fun x y => (hdist x y).trans <| iInf_congr fun γ => iInf_congr fun δ =>
    iInf_congr_Prop (Atlas.isDevelopingMap_toGXStructure (p := γ.toContinuousMap)) fun _ => rfl,
    hle, hex⟩

/-- The hyperbolic structure of an orbit space is complete. -/
theorem isComplete_of_isDevelopment : S.IsComplete :=
  have ⟨m, hcomp, hdist, _⟩ := exists_metricSpace_pathEDist h
  ⟨m.toEMetricSpace, hdist, hcomp⟩

/-- The distance of two points of an orbit space is the distance of the orbits over them. -/
theorem pathEDist_id_eq_orbitEDist (a b : region T) :
    S.pathEDist (.id M) (regionProj T a) (regionProj T b) = orbitEDist T.Γ a b := by
  obtain ⟨m, -, hdist, hle, hex⟩ := exists_metricSpace_pathEDist h
  refine (hdist _ _).symm.trans (le_antisymm (le_iInf fun g => ?_) ?_)
  · have hg : g.1 a ∈ T.domain := T.image_domain g g.2 ▸ mem_image_of_mem _ a.2
    have := hle ⟨g.1 a, hg⟩ b
    rwa [← (proj_eq_proj_iff T).2 ⟨g.1, g.2, rfl⟩] at this
  · obtain ⟨p, q, hp, hq, hpq⟩ := hex (regionProj T a) (regionProj T b)
    obtain ⟨g, hg, hgp⟩ := (proj_eq_proj_iff T).1 hp.symm
    obtain ⟨k, hk, hkq⟩ := (proj_eq_proj_iff T).1 hq
    refine (iInf_le _ ⟨k * g, mul_mem hk hg⟩).trans_eq (Eq.trans ?_ hpq.symm)
    change edist (k (g a)) (b : UpperHalfSpace) = edist (p : UpperHalfSpace) (q : UpperHalfSpace)
    rw [hgp, ← hkq, k.edist_eq]

omit h in
variable (T) in
/-- **An orbit space is a complete hyperbolic manifold with totally geodesic boundary.** -/
theorem exists_hyperbolicManifold : ∃ S : HyperbolicManifold M,
    S.IsDevelopingMap (regionProj T) Subtype.val ∧
    (∀ φ ∈ S.atlas, ∀ ψ ∈ S.atlas, ∃ g : H3 ≃ᵢ H3, ∀ x ∈ φ.source ∩ ψ.source, ψ x = g (φ x)) ∧
    S.IsComplete ∧ S.boundary = regionProj T '' (Subtype.val ⁻¹' frontier (region T)) := by
  obtain ⟨S, h, htrans⟩ := exists_atlas_isDevelopment T
  have := pathConnectedSpace_of_structure T
  exact ⟨⟨S, inferInstance, t2Space_of_structure T, secondCountableTopology_of_structure T,
    boundary_nonempty h⟩, isDevelopingMap_regionProj h, htrans, isComplete_of_isDevelopment h,
    boundary_eq_image_frontier h⟩

end ComparisonTheorems.GeodesicBoundary
