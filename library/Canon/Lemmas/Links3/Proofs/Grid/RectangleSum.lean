import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.Weight.Universal
import Canon.Published3.Grid.RectangleDifferential

/-!
# The sum of all empty rectangles

The proofs about grid diagrams use the sum of all empty rectangles of a given grid number as a
differential.  It is that of the official grid complex, of any grid diagram, with one in the place
of all variables.
-/

namespace Published3.Links.RectangleSum

/-- The sum of all empty rectangles is the official differential for the values one. -/
theorem rectSum_eq {n : ℕ} (G : Grid.Diagram n) :
    Grid.rectSum n = Published3.Grid.rectangleDifferential G (1 : Fin n → ZMod 2) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, Grid.rectSum_single,
    Published3.Grid.rectangleDifferential, Finsupp.linearCombination_single, one_smul,
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide), Grid.Diagram.differential,
    Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.mapRange_single]
  simp

end Published3.Links.RectangleSum
