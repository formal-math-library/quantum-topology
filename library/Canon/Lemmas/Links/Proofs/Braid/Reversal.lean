/-
The reversal of braids and of positive braids.
-/
import Canon.Lemmas.Braid.Dehornoy.Arena
import Canon.Lemmas.Burau.Transposed
import Canon.Published.Braid.Reversal

/-!
# The reversal of braids

The reversal of braids fixes the Artin generators and reverses the order of products. As a
homomorphism to the opposite monoid it is `Braid.BraidGroup.reverse`, and
`Braid.PositiveBraidMonoid.rev` for positive braids; as an isomorphism to the opposite monoid it is
`Published.Braid.reversal`, and `Published.Braid.positiveReversal` for positive braids.

## Main results

* `reversal`, `positiveReversal`: the homomorphisms are the isomorphisms, as homomorphisms.
-/

namespace Published.Links.Reversal

/-- **Reversal of braids.** The homomorphism `Braid.BraidGroup.reverse` is the isomorphism
`Published.Braid.reversal`. -/
theorem reversal (n : ℕ) :
    Braid.BraidGroup.reverse n = (Published.Braid.reversal n).toMonoidHom :=
  Braid.BraidGroup.hom_ext fun i => by simp [Published.Braid.reversal]

/-- **Reversal of positive braids.** The homomorphism `Braid.PositiveBraidMonoid.rev` is the
isomorphism `Published.Braid.positiveReversal`. -/
theorem positiveReversal (n : ℕ) :
    Braid.PositiveBraidMonoid.rev n = (Published.Braid.positiveReversal n).toMonoidHom :=
  Braid.PositiveBraidMonoid.hom_ext fun i => by simp [Published.Braid.positiveReversal]

end Published.Links.Reversal
