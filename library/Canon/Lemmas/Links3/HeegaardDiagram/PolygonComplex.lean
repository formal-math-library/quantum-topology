/-
The matrix entries of the differential that counts empty embedded bigons and squares.
-/
import Canon.Published3.HeegaardDiagram.PolygonComplex

/-!
# The combinatorial complex of a Heegaard diagram

The matrix entries of the differential that counts empty embedded bigons and squares are the
numbers of these polygons.

## Main results

* `Published3.HeegaardDiagram.polygonBoundary_single_apply`: the matrix entries.
-/

open FloerAnalysis HeegaardFloer

noncomputable section

namespace Published3.HeegaardDiagram

/-- The matrix entries of the differential. -/
theorem polygonBoundary_single_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d k : ℕ}
    {a b : Fin d → Set S} {w : Fin k → S} [Finite ↥(torus a ∩ torus b)]
    (x y : ↥(torus a ∩ torus b)) :
    polygonBoundary a b w (Finsupp.single x 1) y = polygonCount a b w x.1 y.1 := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus b)
  rw [polygonBoundary, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · exact Finsupp.single_eq_same
  · exact fun z _ hz => Finsupp.single_eq_of_ne hz.symm
  · exact fun h => absurd (Finset.mem_univ y) h

end Published3.HeegaardDiagram
