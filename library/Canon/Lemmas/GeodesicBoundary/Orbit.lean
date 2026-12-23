/-
The metric of a manifold with totally geodesic boundary that is given as an orbit space.
-/
import Canon.Lemmas.GeodesicBoundary.Domain
import Canon.Lemmas.Geometry.Metric.HypConvex.Displacement
import Canon.Lemmas.Hyperbolic.ConvexRegionMetric
import Canon.Lemmas.Hyperbolic.GeodesicBoundaryHalfSpace
import Canon.Lemmas.Topology.OrbitMetric

/-!
# The orbit space of a region bounded by planes

Let `M` be identified with the orbit space of a closed convex region `D` of hyperbolic 3-space `H³`,
bounded by totally geodesic planes, under a group `Γ` of isometries that acts freely and properly
discontinuously.  Then `M` is a metric space for the least distance between points of `D` over two
given points.  This metric gives the topology of `M`, its closed balls are compact, and the
projection `D → M` preserves the distances of the points of small balls.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.proj S`: the projection `D → M`.

## Main results

* `ComparisonTheorems.GeodesicBoundary.exists_metricSpace`: the metric of `M`.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- The projection of the region of a structure with totally geodesic boundary onto the manifold. -/
def proj (p : S.domain) : M :=
  S.homeomorph.symm (Quot.mk _ p)

/-- The projection is a covering map, with the group of the structure as group of covering
transformations. -/
theorem isQuotientCoveringMap_proj :
    letI := S.domainAction
    IsQuotientCoveringMap (proj S) S.Γ :=
  let := S.domainAction
  S.isQuotientCoveringMap_mk.homeomorph_comp S.homeomorph.symm

/-- Every point of the manifold is the projection of a point of the region. -/
theorem surjective_proj : Function.Surjective (proj S) :=
  let := S.domainAction
  (isQuotientCoveringMap_proj S).surjective

/-- Two points of the region have the same projection exactly when an element of the group maps the
first to the second. -/
theorem proj_eq_proj_iff {p q : S.domain} :
    proj S p = proj S q ↔ ∃ g ∈ S.Γ, g (p : UpperHalfSpace) = q := by
  let := S.domainAction
  rw [eq_comm, (isQuotientCoveringMap_proj S).apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, g.2, congrArg Subtype.val h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, Subtype.ext h⟩

/-- The manifold is homeomorphic to the orbit space of the action of the group on the region, with
the projection as orbit map. -/
theorem exists_homeomorph_orbitRel :
    letI := S.domainAction
    ∃ h : M ≃ₜ MulAction.orbitRel.Quotient S.Γ S.domain,
      ∀ p, h.symm (Quotient.mk _ p) = proj S p := by
  let := S.domainAction
  have hq := isQuotientCoveringMap_proj S
  have hker : ∀ p q : S.domain, (MulAction.orbitRel S.Γ S.domain) p q ↔ proj S p = proj S q :=
    fun p q => hq.apply_eq_iff_mem_orbit.symm
  have hcont : Continuous (Quotient.lift (proj S) fun p q h => (hker p q).1 h) :=
    hq.continuous.quotient_lift _
  let e : MulAction.orbitRel.Quotient S.Γ S.domain ≃ M :=
    Equiv.ofBijective (Quotient.lift (proj S) fun p q h => (hker p q).1 h)
      ⟨fun a b => Quotient.inductionOn₂ a b fun p q h => Quotient.sound ((hker p q).2 h),
        fun x => by
          obtain ⟨p, rfl⟩ := surjective_proj S x
          exact ⟨Quotient.mk _ p, rfl⟩⟩
  have hopen : IsOpenMap e := fun U hU => by
    have : e '' U = proj S '' (Quotient.mk _ ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨p, rfl⟩ := Quotient.exists_rep a
        exact ⟨p, ha, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quotient.mk _ p, hp, rfl⟩
    rw [this]
    exact hq.isOpenQuotientMap.isOpenMap _ (hU.preimage continuous_quotient_mk')
  exact ⟨(e.toHomeomorphOfContinuousOpen hcont hopen).symm, fun p => rfl⟩

/-- Two points of the region are joined in it by a path whose length is their distance. -/
theorem exists_path_eVariationOn_le (p q : S.domain) :
    ∃ γ : Path p q, eVariationOn γ univ ≤ edist p q := by
  obtain ⟨c, hc⟩ := HypConvex.exists_segment_of_forall
    (fun x r hr => UpperHalfSpace.isHypBall x hr) (p : UpperHalfSpace) (q : UpperHalfSpace)
  refine exists_path_of_isSegment isometry_subtype_coe hc fun t ht => ?_
  rw [Subtype.range_coe]
  refine S.convex p p.2 q q.2 _ ?_
  rw [hc.dist_left ht, hc.dist_right ht]
  ring

/-- **The metric of the orbit space.** The manifold carries a metric that gives its topology and
whose closed balls are compact. The distance of two points is the least distance of two points of
the region over them, and near each point of the region the projection preserves distances, mapping
balls onto balls. -/
theorem exists_metricSpace :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› ∧
      @ProperSpace M m.toPseudoMetricSpace ∧
      (∀ p q : S.domain, @dist M m.toDist (proj S p) (proj S q) ≤ dist p q) ∧
      (∀ x y : M, ∃ p q : S.domain, proj S p = x ∧ proj S q = y ∧ @dist M m.toDist x y = dist p q) ∧
      ∀ p : S.domain, ∃ r > 0,
        (∀ q ∈ ball p r, ∀ q' ∈ ball p r, @dist M m.toDist (proj S q) (proj S q') = dist q q') ∧
        proj S '' ball p r = @ball M m.toPseudoMetricSpace (proj S p) r := by
  let := S.domainAction
  have : IsIsometricSMul S.Γ S.domain :=
    ⟨fun g => Isometry.of_dist_eq fun p q => g.1.dist_eq p.1 q.1⟩
  have : ProperSpace S.domain := ProperSpace.of_isClosed S.isClosed
  obtain ⟨h, hh⟩ := exists_homeomorph_orbitRel S
  have hfin : ∀ (c : S.domain) (r : ℝ),
      {g : S.Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
    refine fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset ?_
    rintro g ⟨_, ⟨q, hq, rfl⟩, hgq⟩
    exact ⟨g.2, g.1 q, ⟨q, hq, rfl⟩, hgq⟩
  have hfree : ∀ (g : S.Γ) (p : S.domain), g • p = p → g = 1 := fun g p hp =>
    Subtype.ext (S.free g g.2 p (congrArg Subtype.val hp))
  obtain ⟨m, htop, hproper, -, hdist, hball⟩ :=
    OrbitMetric.exists_metricSpace_of_homeomorph hfin hfree h
  simp only [hh] at hdist hball
  have hle : ∀ p q : S.domain, @dist M m.toDist (proj S p) (proj S q) ≤ dist p q :=
    fun p q => (hdist p q).trans_le (OrbitMetric.orbitDist_le_dist (G := S.Γ) p q)
  refine ⟨m, htop, hproper, hle, fun x y => ?_, hball⟩
  obtain ⟨p, rfl⟩ := surjective_proj S x
  obtain ⟨q, rfl⟩ := surjective_proj S y
  obtain ⟨g, hg⟩ := OrbitMetric.exists_orbitDist_eq hfin p q
  exact ⟨g • p, q, (isQuotientCoveringMap_proj S).map_smul g, rfl, (hdist p q).trans hg⟩

include S in
/-- A space with a structure with totally geodesic boundary is a Hausdorff space. -/
theorem t2Space_of_structure : T2Space M := by
  obtain ⟨m, rfl, -⟩ := exists_metricSpace S
  infer_instance

include S in
/-- The topology of a space with a structure with totally geodesic boundary has a countable
basis. -/
theorem secondCountableTopology_of_structure : SecondCountableTopology M := by
  obtain ⟨m, rfl, hm, -⟩ := exists_metricSpace S
  infer_instance

include S in
/-- A space with a structure with totally geodesic boundary is path connected. -/
theorem pathConnectedSpace_of_structure : PathConnectedSpace M := by
  let := S.domainAction
  have : PathConnectedSpace S.domain := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_of_convex (S.interior_nonempty.mono interior_subset) S.convex)
  exact (surjective_proj S).pathConnectedSpace (isQuotientCoveringMap_proj S).continuous

end ComparisonTheorems.GeodesicBoundary
