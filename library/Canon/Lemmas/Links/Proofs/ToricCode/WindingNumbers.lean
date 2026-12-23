import Canon.Lemmas.Links.Proofs.ToricCode.TorusLattice
import Canon.Lemmas.ToricCode.Nishimori
import Canon.Published.ToricCode.HomologicalDecoding

/-!
# The winding numbers of a chain of edges on the torus

`TorusChain.wind` and `Published.ToricCode.windingNumbers` both count, modulo 2, the edges of a
chain of the `L × L` square lattice on the torus that cross one cut in each of the two directions.
The cuts are the same, so the two agree for all chains, with or without boundary.

## Main results

* `Published.Links.WindingNumbers.windingNumbers_eq`: the winding numbers agree.
-/

open TorusChain

namespace Published.Links.WindingNumbers

variable {L : ℕ} [NeZero L]

/-- **The winding numbers agree.** The winding numbers `Published.ToricCode.windingNumbers L z` of a
chain `z` of edges are the numbers `TorusChain.wind` of the two directions, the vertical one first,
for every chain, once the edge `(x, y, i)` is written `((x, y), i)`. -/
theorem windingNumbers_eq (z : ToricCode.EdgeChain L) :
    ToricCode.windingNumbers L z =
      (wind (z ∘ TorusLattice.edgeEquiv L) 1, wind (z ∘ TorusLattice.edgeEquiv L) 0) := by
  rw [wind, wind, seam_pairing, seam_pairing]
  simp [ToricCode.windingNumbers, place, TorusLattice.edgeEquiv]

end Published.Links.WindingNumbers
