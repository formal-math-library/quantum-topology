import Canon.Lemmas.FloerAnalysis.NICE.WedgeDomination
import Canon.Published2.PointedSpace.FatWedge

/-!
# The wedge of circles inside a torus

The proof that a punctured surface is dominated by a wedge of circles takes this wedge inside a
torus, as the set of the points with at most one coordinate different from `1`. This is the wedge
sum of the circles, pointed at `1`.

## Main results

* `Published2.Links.PointedSpace.mem_fatWedge_one_iff`
-/

namespace Published2.Links.PointedSpace

/-- **Wedges of circles agree.** A point of a torus lies in the wedge sum of the circles, pointed at
`1`, exactly when it lies in the wedge of the proofs. -/
theorem mem_fatWedge_one_iff (n : ℕ) (a : Fin n → Circle) :
    a ∈ PointedSpace.fatWedge (fun _ : Fin n => (1 : Circle)) 1 ↔
      a ∈ Set.range (Subtype.val : FloerAnalysis.Wedge.Space n → Fin n → Circle) := by
  rw [Subtype.range_coe_subtype]
  exact (Set.ncard_le_one).trans ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

end Published2.Links.PointedSpace
