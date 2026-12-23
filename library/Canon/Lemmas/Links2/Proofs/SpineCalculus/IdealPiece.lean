import Canon.Lemmas.Links2.Proofs.SpineCalculus.CutTetrahedron
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeHomeomorph

/-!
# The tetrahedra of an ideal triangulation

The tetrahedron truncated at its four corners, in the version of the proofs about moves of ideal
triangulations, is the official truncated tetrahedron with all four corners marked.

## Main results

* `Published2.Links.SpineCalculus.idealPiece_eq_iff`: the two agree when all corners are marked,
  and only then.
-/

namespace Published2.Links.SpineCalculus

/-- **The tetrahedron `SpineCalculus.IdealPiece` is the official truncated tetrahedron** with the
marked corners `I` exactly when all four corners are marked. -/
theorem idealPiece_eq_iff (I : Fin 4 → Prop) :
    SpineCalculus.IdealPiece = truncatedTetrahedron I ↔ ∀ k, I k := by
  have h : SpineCalculus.IdealPiece = SpineCalculus.cutTetrahedron :=
    ((cutTetrahedron_eq_iff fun _ => True).2 fun _ => trivial).symm
  rw [h, cutTetrahedron_eq_iff]

end Published2.Links.SpineCalculus
