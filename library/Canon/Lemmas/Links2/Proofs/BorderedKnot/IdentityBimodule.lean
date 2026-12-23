import Canon.Lemmas.BorderedKnot.Invariance.Identity
import Canon.Published2.DABimodule.Identity

/-!
# The bimodule of a slice in which nothing happens

The invariance proofs assign to a slice without crossings and extrema a type DA bimodule that
returns its one input.  It is the identity bimodule of the algebra of the slice.

## Main results

* `Published2.Links.BorderedKnot.straight_eq`: the two are equal.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

/-- **The identity bimodule.**  The bimodule of the proofs is the official identity bimodule, for
every algebra `B(m, k, S)` of a slice. -/
theorem straight_eq (m k : ℕ) (S : Finset ℕ) :
    straight m k S = DABimodule.identityBimodule m k S := by
  have h : (straight m k S).op = (DABimodule.identityBimodule m k S).op := by
    funext x as y
    match as with
    | [] => rfl
    | [_] => exact if_congr Iff.rfl rfl rfl
    | _ :: _ :: _ => rfl
  exact congrArg (fun f => { DABimodule.identityBimodule m k S with op := f }) h

end Published2.Links.BorderedKnot
