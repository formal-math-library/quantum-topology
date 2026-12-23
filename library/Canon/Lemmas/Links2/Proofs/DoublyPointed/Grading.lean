/-
The gradings of doubly pointed diagrams in the proofs and the official gradings.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain

/-!
# Gradings of doubly pointed diagrams

The official gradings of a Heegaard Floer complex, `HeegaardFloer.IsGrading`, are for any number of
pairs of basepoints, lying on the components of a link.  The proofs use them for knots with one pair
of basepoints, as `FloerAnalysis.DoublyPointed.IsKnotGrading`.

## Main statement

* `Published2.Links.DoublyPointed.isKnotGrading_iff`: for one pair of basepoints, the gradings of
  the proofs are the official ones.
-/

open Set

namespace Published2.Links.DoublyPointed

/-- **The gradings of a doubly pointed diagram are the official ones.**  For a diagram of the proofs
with the basepoint `w` and the further point `z`, the functions `M` and `A` are a grading in the
sense of the proofs exactly when they are the official Maslov and Alexander gradings of the same
circles for the single pair `(w, z)`, on the only component of a knot. -/
theorem isKnotGrading_iff (P : FloerAnalysis.DoublyPointed) (J : P.Path)
    (M : P.D.Generator → ℤ) (A : P.D.Generator → Fin 1 → ℚ) {w z : Fin 1 → P.D.Surface}
    (hw : w 0 = P.D.w P.m) (hz : z 0 = P.z) (comp : Fin 1 → Fin 1) :
    P.IsKnotGrading J M A ↔
      HeegaardFloer.IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) w z J comp M A := by
  obtain rfl : w = fun _ => P.D.w P.m := funext fun i => by rw [Subsingleton.elim i 0, hw]
  obtain rfl : z = fun _ => P.z := funext fun i => by rw [Subsingleton.elim i 0, hz]
  rw [Subsingleton.elim comp id]

end Published2.Links.DoublyPointed
