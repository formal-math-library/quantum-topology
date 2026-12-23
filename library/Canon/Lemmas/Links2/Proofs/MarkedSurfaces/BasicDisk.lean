import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.Marked
import Canon.Published2.MarkedSurfaces.BasicDisk

/-!
# The basic discs of marked surfaces in the proofs

The proofs on the factorization homology of marked surfaces cut the unions of discs into the plane
with its origin marked and the plane with no mark.  These are the official basic discs.

## Main results

* `Published2.Links.MarkedSurfaces.markedPiece_eq`
-/

universe u

namespace Published2.Links.MarkedSurfaces

open Published2.MarkedSurfaces

/-- **The marked and the unmarked plane** in the proofs are the official basic discs. -/
theorem markedPiece_eq : FactorizationHomology.Bridge.markedPiece.{u} = basicDisk :=
  funext fun m => by cases m <;> rfl

end Published2.Links.MarkedSurfaces
