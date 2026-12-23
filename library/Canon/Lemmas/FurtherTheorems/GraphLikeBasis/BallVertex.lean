/-
The plane retracts onto a single vertex.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Ball
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlaneTrees
import Canon.Lemmas.Skein.TwoPointGraph

/-!
# The plane and a single vertex

The ball is a handlebody over the plane with a single vertex in it, since the plane retracts by
deformation onto the disc of the vertex.

## Main result

* `FurtherTheorems.GraphLikeBasis.Ball.isDeformationRetract_dot`: the retraction.
-/

open Set

namespace FurtherTheorems.GraphLikeBasis.Ball

/-- The plane retracts by deformation onto a single vertex. -/
theorem isDeformationRetract_dot (c : EuclideanSpace ℝ (Fin 2)) :
    Topology.IsDeformationRetract (dot c).support := by
  have h : Topology.IsDeformationRetract {x : EuclideanSpace ℝ (Fin 2) | 2 * ‖x‖ ≤ 1} :=
    isDeformationRetract_le_one (by fun_prop) fun t ht x => by
      rw [norm_smul, Real.norm_of_nonneg ht]
      ring
  convert h.image (Homeomorph.addRight c)
  ext x
  simp only [Skein.StripGraph.support, dot, iUnion_const, iUnion_of_empty, union_empty,
    Homeomorph.coe_addRight, image_add_right, mem_preimage, mem_closedBall_iff_norm]
  rw [← sub_eq_add_neg]
  change ‖x - c‖ ≤ 1 / 2 ↔ 2 * ‖x - c‖ ≤ 1
  constructor <;> intro h <;> linarith

end FurtherTheorems.GraphLikeBasis.Ball
