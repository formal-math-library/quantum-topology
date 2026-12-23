import Canon.FloerAnalysis.Domain

/-!
# Periodic domains and the two ends of a class

The point measures add in the domain.  By the index formula and the additivity of the Maslov
index a periodic domain has the same point measure at two tuples that are joined by a class, so
its Euler measure plus twice the point measure depends only on what the classes join.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.pointMeasure_add`: the point measures add.
-/

open Set HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

/-- The point measure at a point adds in the domain. -/
theorem pointMeasureAt_add {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (f g : S → ℤ) (p : S) :
    pointMeasureAt a b (f + g) p = pointMeasureAt a b f p + pointMeasureAt a b g p := by
  unfold pointMeasureAt
  split_ifs with hp
  · simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_div]
  · rw [add_zero]

/-- The point measure at a tuple adds in the domain. -/
theorem pointMeasure_add {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (f g : S → ℤ) (x : SymmetricProductSpace S d) :
    pointMeasure a b (f + g) x = pointMeasure a b f x + pointMeasure a b g x := by
  simp only [pointMeasure, pointMeasureAt_add, Multiset.sum_map_add]

end FurtherProofs.DInvariant.FloerAnalysis

end
