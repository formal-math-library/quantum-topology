/-
The circles of the standard pair of pants.
-/
import Canon.Published2.PlanarSurface

/-!
# The circles of the pair of pants

The proofs give the standard pair of pants by its three boundary circles.  The domain that they
bound, with the orientation of the plane, is the official pair of pants.

## Main results

* `Published2.Links.PlanarSurface.mem_pants`: the domain bounded by the circles.
* `Published2.Links.PlanarSurface.orientation_pants`: its orientation.
-/

open Surface

namespace Published2.Links.PlanarSurface

/-- The domain bounded by the three circles is the closed disc of radius `2` about `0` without the
open discs of radius `1/2` about `-1` and `1`. -/
theorem mem_pants {z : ℂ} :
    z ∈ PantsModel.pants.carrier ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  rw [PantsModel.carrier_eq]
  simp [Planar.holedDisc, Planar.pantsHoles, dist_eq_norm]

/-- **The pair of pants.**  The official pair of pants is the domain bounded by the three circles,
with its orientation as a domain of the plane. -/
theorem orientation_pants :
    PantsModel.pants.orientation = Published2.PlanarSurface.pairOfPants.orientation := rfl

end Published2.Links.PlanarSurface
