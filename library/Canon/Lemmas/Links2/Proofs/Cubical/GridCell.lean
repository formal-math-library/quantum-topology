import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Cells
import Canon.Published3.Topology.ElementaryCube

/-!
# The cells of the integer grid are the elementary cubes

## Main results

* `Published2.Links.Cubical.gridCell_eq`: a closed cell of the integer grid of three-dimensional
  space, as the proofs use it, is the official elementary cube.
-/

namespace Published2.Links.Cubical

open Canon.Smoothing (gridCell)
open Published3 (ElementaryCube)

/-- The closed cell of the grid with lowest vertex `c` and directions `S` is the elementary cube
with the same lowest vertex and directions, in dimension three, for all `c` and `S`. The points of
the cell are vectors of the Euclidean space, those of the cube their coordinates. -/
theorem gridCell_eq (c : Fin 3 → ℤ) (S : Finset (Fin 3)) :
    gridCell c S = WithLp.ofLp ⁻¹' ElementaryCube.toSet ⟨c, S⟩ := by
  ext x
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi]

end Published2.Links.Cubical
