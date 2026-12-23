import Canon.Lemmas.Jacobi.Invariance.STUFaces
import Canon.Lemmas.Links3.Proofs.Jacobi.KnotFace
import Canon.Published3.Jacobi.PrincipalFace

/-!
# The faces where a free point meets the knot

## Main results

* `Published3.Links.LegVertexFace.equiv_legVertex`: the faces of the proofs are the official ones.
-/

open Jacobi.Invariance

namespace Published3.Links.LegVertexFace

variable {t m : ℕ}

/-- **A free point meets the knot.**  The face of the proofs has the same colliding vertices and the
same anchor as the official one. -/
theorem equiv_legVertex (v : Fin (t + 1)) (l : Fin (m + 1)) :
    KnotFace.equiv (Face.legVertex v l) = Published3.KnotFace.legVertex v l :=
  rfl

end Published3.Links.LegVertexFace
