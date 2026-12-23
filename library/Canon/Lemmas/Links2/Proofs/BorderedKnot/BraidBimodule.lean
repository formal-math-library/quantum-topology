import Canon.Lemmas.BorderedKnot.Invariance.CrossingWord
import Canon.Lemmas.Links2.Proofs.BorderedKnot.IdentityBimodule
import Canon.Published2.DABimodule.Braid

/-!
# Words of crossings

The invariance proofs assign a type DA bimodule to a word of crossings: the box tensor product of
the bimodules of its letters over the straight bimodule.  It is the bimodule of the braid.

## Main results

* `Published2.Links.BorderedKnot.crossingWord_eq`: the two agree, with the upward points of the line
  below.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

/-- **The bimodule of a braid.**  For every word of crossings the proofs and the official definition
give the same line below the braid and the same type DA bimodule: the same generators with the same
gradings and the same operations. -/
theorem crossingWord_eq (m k : ℕ) (S : Finset ℕ) (w : List (Bool × ℕ)) :
    (⟨upwardBelow w S, crossingWord m k S w⟩ : Σ T, DAOperations m k T m k S) =
      ⟨DABimodule.upwardPoints S w, DABimodule.braidBimodule m k S w⟩ := by
  induction w with
  | nil => exact congrArg (Sigma.mk S) (straight_eq m k S)
  | cons x w ih =>
    obtain ⟨_ | _, i⟩ := x
    · exact congrArg (fun p : Σ T, DAOperations m k T m k S =>
        (⟨p.1.image (Equiv.swap i (i + 1)), (negativeCrossing m k p.1 i).box p.2⟩ :
          Σ T, DAOperations m k T m k S)) ih
    · exact congrArg (fun p : Σ T, DAOperations m k T m k S =>
        (⟨p.1.image (Equiv.swap i (i + 1)), (positiveCrossing m k p.1 i).box p.2⟩ :
          Σ T, DAOperations m k T m k S)) ih

end Published2.Links.BorderedKnot
