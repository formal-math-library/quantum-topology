import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.LineEnds
import Canon.Published2.Penner.Horocycle

/-!
# The depth of a point in the horocycle of a vector

The depth of a point of the upper half-plane in the horocycle of a vector of the plane is the pairing
of the point with the light-like vector of this horocycle.

## Main results

* `Published3.Links.HorocycleFunction.depth_eq`
* `Published3.Links.HorocycleFunction.mem_horocycle_iff`
-/

namespace Published3.Links.HorocycleFunction

open LowDimensionalTopology.Lerf

/-- **The depth of a point in the horocycle of a vector** is its pairing with the light-like vector.
-/
theorem depth_eq (z : UpperHalfPlane) (v : ℝ × ℝ) :
    PlaneVec.depth z v = Published2.Penner.conePairing ![v.1, v.2] z := by
  rw [PlaneVec.depth, Published2.Penner.conePairing, Complex.normSq_apply]
  congr 1
  simp [PlaneVec.height]
  ring

/-- The points of depth one are those of the horocycle. -/
theorem mem_horocycle_iff (z : UpperHalfPlane) (v : ℝ × ℝ) :
    z ∈ Published2.Penner.horocycle ![v.1, v.2] ↔ PlaneVec.depth z v = 1 := by
  rw [depth_eq]
  rfl

end Published3.Links.HorocycleFunction
