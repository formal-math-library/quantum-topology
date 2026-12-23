import Canon.Lemmas.Knot.KeyChainRound

/-!
# The round key chain

The proofs compute with a key chain of round circles of the 3-sphere. It is the official key chain
up to isotopy.

## Main statements

* `Published2.Links.Knot.isotopicB_keyChain_roundChain`
-/

namespace Published2.Links.Knot

/-- The key chain of the proofs is isotopic to the official one, for every number of keys, as an
oriented link with ordered components. -/
theorem isotopicB_keyChain_roundChain (n : ℕ) :
    (_root_.Knot.keyChain n).IsotopicB (_root_.Knot.KeyChainRound.roundChain n) :=
  _root_.Knot.KeyChainRound.isotopicB_roundChain n

end Published2.Links.Knot
