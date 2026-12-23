/-
Braid isotopy in the proofs on closed braids.
-/
import Canon.Lemmas.Braid.ClosedBraid.BraidedMoves
import Canon.Published3.Braid.BraidIsotopy

/-!
# Braid isotopy

The proofs on closed braids join two links through braided links, after a renumbering of the
components.  This is the official braid isotopy.

## Main results

* `Published3.Links.braidIsotopic_iff_isBraidIsotopic`: the two relations agree.
-/

open scoped Manifold

namespace Published3.Links

variable {m : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Braid isotopy** in the proofs is the official relation. -/
theorem braidIsotopic_iff_isBraidIsotopic : Braid.BraidIsotopic L L' ↔ IsBraidIsotopic L L' :=
  Iff.rfl

end Published3.Links
