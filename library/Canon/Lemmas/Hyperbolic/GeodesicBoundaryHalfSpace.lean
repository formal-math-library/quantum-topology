/-
The volume of hyperbolic structures with totally geodesic boundary on simply connected spaces.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Lemmas.Hyperbolic.ConvexRegionVolume
import Mathlib.Topology.Covering.Quotient

/-!
# Structures with totally geodesic boundary on simply connected spaces

The projection of the region of a structure with totally geodesic boundary to the orbit space is a
covering map, and the region is path connected. So on a simply connected space the group is
trivial, and the volume of every structure is that of its region, which is infinite: a convex
region of `H³` that contains a plane and has an interior point contains the segments from that
point to the plane, and these fill a set of infinite volume.

## Main results

* `Hyperbolic.GeodesicBoundaryStructure.isQuotientCoveringMap_mk`: the projection of the region
  to the orbit space is a covering map.
* `Hyperbolic.GeodesicBoundaryStructure.group_eq_bot`: on a simply connected space the group is
  trivial.
* `Hyperbolic.GeodesicBoundaryStructure.volume_domain`: the region has infinite volume.
* `Hyperbolic.geodesicBoundaryVolume_of_simplyConnectedSpace` and
  `Hyperbolic.geodesicBoundaryVolume_re_le`: the volume of a simply connected space, in particular
  of the closed half-space, is infinite.
-/

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Hyperbolic

namespace GeodesicBoundaryStructure

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- An element of the group maps a point of the region into the region. -/
theorem apply_mem_domain {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    {p : UpperHalfSpace} (hp : p ∈ S.domain) : g p ∈ S.domain :=
  (S.image_domain g hg).subset ⟨p, hp, rfl⟩

/-- The action of the group on the region. -/
@[implicit_reducible]
def domainAction : MulAction S.Γ S.domain where
  smul g x := ⟨g.1 x.1, S.apply_mem_domain g.2 x.2⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- The projection of the region to the orbit space is a covering map. -/
theorem isQuotientCoveringMap_mk :
    letI := S.domainAction
    IsQuotientCoveringMap (Quot.mk fun x y : S.domain =>
      ∃ g ∈ S.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace)) S.Γ := by
  let := S.domainAction
  set rel := fun x y : S.domain => ∃ g ∈ S.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace)
  have hequiv : Equivalence rel := by
    refine ⟨fun x => ⟨1, one_mem _, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg, h⟩
      exact ⟨g⁻¹, inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
    · rintro x y z ⟨g, hg, h⟩ ⟨k, hk, h'⟩
      exact ⟨k * g, mul_mem hk hg, by rw [IsometryEquiv.mul_apply, h, h']⟩
  have : ContinuousConstSMul S.Γ S.domain :=
    ⟨fun g => (g.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨isQuotientMap_quot_mk, inferInstance, fun {x y} => ?_, fun x => ?_⟩
  · constructor
    · intro hxy
      obtain ⟨g, hg, h⟩ := hequiv.eqvGen_iff.1 (Quot.eqvGen_exact hxy.symm)
      exact ⟨⟨g, hg⟩, Subtype.ext h⟩
    · rintro ⟨g, rfl⟩
      exact (Quot.sound ⟨g.1, g.2, rfl⟩).symm
  · set F := {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ S.Γ ∧ (g '' Metric.closedBall x.1 1 ∩ Metric.closedBall x.1 1).Nonempty} \ {1}
    have hFfin : F.Finite := (S.properlyDiscontinuous x.1 1).sdiff
    obtain ⟨δ, hδ, hδF⟩ : ∃ δ > (0 : ℝ), ∀ g ∈ F, δ ≤ dist (g x.1) x.1 := by
      rcases F.eq_empty_or_nonempty with hE | hne
      · exact ⟨1, one_pos, fun g hg => absurd (hE ▸ hg) (notMem_empty g)⟩
      · obtain ⟨g, hg, hmin⟩ := F.exists_min_image (fun g => dist (g x.1) x.1) hFfin hne
        exact ⟨_, dist_pos.2 fun h => hg.2 (S.free g hg.1.1 x.1 h), hmin⟩
    refine ⟨Metric.ball x (min 1 (δ / 2)),
      Metric.ball_mem_nhds _ (lt_min one_pos (half_pos hδ)), ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    rw [Metric.mem_ball, Subtype.dist_eq, lt_min_iff] at hy hgy
    by_contra hne
    have hgF : g.1 ∈ F := ⟨⟨g.2, g.1 y.1, ⟨y.1, Metric.mem_closedBall.2 hy.1.le, rfl⟩,
      Metric.mem_closedBall.2 hgy.1.le⟩, fun h => hne (Subtype.ext h)⟩
    have h1 := dist_triangle (g.1 x.1) (g.1 y.1) x.1
    rw [g.1.dist_eq, dist_comm x.1 y.1] at h1
    have h2 : dist (g.1 y.1) x.1 < δ / 2 := hgy.2
    linarith [hδF g.1 hgF, hy.2]

/-- On a simply connected space the group of a structure is trivial. -/
theorem group_eq_bot [SimplyConnectedSpace M] : S.Γ = ⊥ := by
  let := S.domainAction
  obtain ⟨p, hp⟩ := S.interior_nonempty
  have : PathConnectedSpace S.domain := isPathConnected_iff_pathConnectedSpace.1
    (UpperHalfSpace.isPathConnected_of_convex ⟨p, interior_subset hp⟩ S.convex)
  have := S.homeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hinj := S.isQuotientCoveringMap_mk.isCoveringMap.injective_of_simplyConnectedSpace
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => S.free g hg p ?_
  exact congrArg Subtype.val (hinj (Quot.sound (r := fun x y : S.domain =>
    ∃ g ∈ S.Γ, g (x : UpperHalfSpace) = (y : UpperHalfSpace))
    (a := ⟨p, interior_subset hp⟩) (b := ⟨g p, S.apply_mem_domain hg (interior_subset hp)⟩)
    ⟨g, hg, rfl⟩)).symm

/-- The region of a structure has infinite volume. -/
theorem volume_domain : MeasureTheory.volume S.domain = ⊤ := by
  obtain ⟨p, hp⟩ := S.frontier_nonempty
  obtain ⟨g, -, hg⟩ := S.exists_plane p hp
  rw [← (UpperHalfSpace.measurePreserving_isometryEquiv g).measure_preimage
    S.isClosed.measurableSet.nullMeasurableSet]
  refine UpperHalfSpace.volume_eq_top_of_convex (fun a ha b hb x h => ?_)
    (fun x hx => S.isClosed.frontier_subset (hg ⟨x, hx, rfl⟩)) ?_
  · exact S.convex _ ha _ hb (g x) (by rw [g.dist_eq, g.dist_eq, g.dist_eq, h])
  · obtain ⟨q, hq⟩ := S.interior_nonempty
    refine ⟨g.symm q, preimage_interior_subset_interior_preimage g.continuous ?_⟩
    rwa [mem_preimage, g.apply_symm_apply]

/-- On a simply connected space every structure has infinite volume. -/
theorem volume_eq_top [SimplyConnectedSpace M] : S.volume = ⊤ := by
  refine top_unique ?_
  rw [← S.volume_domain]
  refine le_iSup₂_of_le S.domain ⟨S.isClosed.measurableSet, subset_rfl, fun g hg hne => ?_⟩ le_rfl
  rw [S.group_eq_bot, Subgroup.mem_bot] at hg
  exact absurd hg hne

end GeodesicBoundaryStructure

/-- The volume of a simply connected space as a manifold with totally geodesic boundary is
infinite: each of its structures has infinite volume. -/
theorem geodesicBoundaryVolume_of_simplyConnectedSpace (M : Type*) [TopologicalSpace M]
    [SimplyConnectedSpace M] : Hyperbolic.geodesicBoundaryVolume M = ⊤ :=
  iInf_eq_top.2 fun S => S.volume_eq_top

/-- The closed half-space `Re z ≤ c` has infinite volume as a manifold with totally geodesic
boundary, equal to the volume of each of its structures. -/
theorem geodesicBoundaryVolume_re_le (c : ℝ)
    (S : GeodesicBoundaryStructure {p : UpperHalfSpace | p.z.re ≤ c}) :
    Hyperbolic.geodesicBoundaryVolume {p : UpperHalfSpace | p.z.re ≤ c} = S.volume ∧
      S.volume = ⊤ := by
  have := UpperHalfSpace.simplyConnectedSpace_re_le c
  exact ⟨by rw [geodesicBoundaryVolume_of_simplyConnectedSpace, S.volume_eq_top], S.volume_eq_top⟩

end Hyperbolic
