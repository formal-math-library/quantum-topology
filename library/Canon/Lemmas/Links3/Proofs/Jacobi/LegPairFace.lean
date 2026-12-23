import Canon.Lemmas.Jacobi.Invariance.STUFaces
import Canon.Lemmas.Links3.Proofs.Jacobi.KnotFace
import Canon.Published3.Jacobi.PrincipalFace

/-!
# The face where two neighbouring points on the knot meet

The faces of the proofs where two neighbouring points on the knot run together are the official
ones.  The proofs name the two points by the second one.

## Main result

* `Published3.Links.LegPairFace.equiv_legPair`
-/

open Jacobi.Invariance

namespace Published3.Links.LegPairFace

/-- **Two neighbouring points on the knot.** -/
theorem equiv_legPair {t m : ℕ} (q : Fin (m + 2)) :
    KnotFace.equiv (Face.legPair q) = Published3.KnotFace.legPair t (by omega) (q - 1) := by
  simp only [Published3.KnotFace.legPair, sub_add_cancel]
  rfl

end Published3.Links.LegPairFace
