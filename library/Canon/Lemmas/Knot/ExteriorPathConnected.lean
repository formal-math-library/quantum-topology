/-
The exterior of a tube of a link is path connected.
-/
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# Path connectedness of link exteriors

The exterior of a tube is a retract of the link complement, so it is path connected when the
complement is (`Knot.Tube.pathConnectedSpace_exterior`).
-/

open scoped Manifold

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The exterior of a tube of a link is path connected when the complement of the link is: the
complement retracts onto it. -/
theorem pathConnectedSpace_exterior (N : Tube L) [PathConnectedSpace ↥L.complement] :
    PathConnectedSpace ↥N.exterior :=
  Function.Surjective.pathConnectedSpace
    (fun y => ⟨N.exteriorInclusion y, N.exteriorRetraction_exteriorInclusion y⟩)
    N.exteriorRetraction.continuous

end Knot.Tube
