import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Construct
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.LimitSet
import Canon.Lemmas.SurfaceSubgroups.Walls.Jordan

/-!
# The limit set of a free group in Klein coordinates

The proofs about free groups of isometries of hyperbolic 3-space take as limit set the points of the
unit sphere adherent to the Klein coordinates of an orbit, `LowDimensionalTopology.Polyhedron.limitSet`.  The
official limit set `Hyperbolic.limitSet` of a group of isometries is a subset of `ℂ ∪ {∞}`.

## Main results

* `image_limitSet_eq`: stereographic projection takes the official limit set of the image of the
  free group to the other one, whatever orbit is taken.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Set Filter Topology

namespace Published2.Links.FreeGroupLimitSet

/-- The Klein coordinate of a point is its point in the projective model. -/
theorem klein_eq_ballPoint (p : UpperHalfSpace) : LowDimensionalTopology.klein p = ballPoint p := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [LowDimensionalTopology.klein, ballPoint, div_eq_inv_mul]

/-- Stereographic projection takes the official limit set of the group of isometries by which a free
group acts on hyperbolic 3-space to the set of points of the unit sphere adherent to the Klein
coordinates of an orbit, for every action and every orbit. -/
theorem image_limitSet_eq {α : Type*} (φ : FreeGroup α →* UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (o : UpperHalfSpace) :
    (fun w => (toIdealSphere w : EuclideanSpace ℝ (Fin 3))) '' Hyperbolic.limitSet φ.range =
      LowDimensionalTopology.Polyhedron.limitSet φ o := by
  have hk : LowDimensionalTopology.klein = ballPoint := funext klein_eq_ballPoint
  -- adherence to one orbit is adherence to the other
  have hmove : ∀ (p q : UpperHalfSpace) (u : EuclideanSpace ℝ (Fin 3)), ‖u‖ = 1 →
      u ∈ closure (LowDimensionalTopology.klein '' range fun g => φ g p) →
        u ∈ closure (LowDimensionalTopology.klein '' range fun g => φ g q) := fun p q u hu h =>
    LowDimensionalTopology.Polyhedron.mem_closure_of_forall_exists_dist_le (d := dist p q) hu h (by
      rintro _ ⟨g, rfl⟩
      exact ⟨φ g q, ⟨g, rfl⟩, ((φ g).dist_eq p q).le⟩)
  have hmem : ∀ w, w ∈ Hyperbolic.limitSet φ.range ↔
      (toIdealSphere w : EuclideanSpace ℝ (Fin 3)) ∈
        closure (LowDimensionalTopology.klein '' range fun g => φ g basePoint) := fun w => by
    rw [SurfaceSubgroups.Walls.mem_limitSet_iff_ballPoint, mem_closure_iff_seq_limit, hk]
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨_, fun n => ⟨_, (hγ n).imp fun g hg => congrArg (· basePoint) hg, rfl⟩, h⟩
    · rintro ⟨x, hx, h⟩
      have : ∀ n, ∃ g, ballPoint (φ g basePoint) = x n := fun n => by
        obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hx n
        exact ⟨g, hg⟩
      choose g hg using this
      exact ⟨fun n => φ (g n), fun n => ⟨g n, rfl⟩, by simpa only [hg] using h⟩
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hu := mem_sphere_zero_iff_norm.1 (toIdealSphere w).2
    exact ⟨hmove _ _ _ hu ((hmem w).1 hw), (toIdealSphere w).2⟩
  · rintro ⟨hu, hs⟩
    obtain ⟨w, hw⟩ := toIdealSphere.surjective ⟨u, hs⟩
    have hw' : (toIdealSphere w : EuclideanSpace ℝ (Fin 3)) = u := congrArg Subtype.val hw
    refine ⟨w, (hmem w).2 ?_, hw'⟩
    rw [hw']
    exact hmove _ _ _ (mem_sphere_zero_iff_norm.1 hs) hu

end Published2.Links.FreeGroupLimitSet
