import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CharacteristicTerms
import Canon.Published2.KirbyMelvin.BracketVariable

/-!
# The bracket variable of the invariant `τ₄`

The proofs on the invariant `τ₄` of Kirby and Melvin and the Rokhlin invariant take the Kauffman
bracket at the number `-exp(πi/8)`.

## Main results

* `Published2.Links.KirbyMelvin.kirbyMelvinFourRoot_eq`: this is the official bracket variable at
  the level four.
-/

namespace Published2.Links.KirbyMelvin

/-- The number `Canon.kirbyMelvinFourRoot` of the proofs is the official bracket variable of Kirby
and Melvin at the level four. -/
theorem kirbyMelvinFourRoot_eq :
    Canon.kirbyMelvinFourRoot = Published2.KirbyMelvin.bracketVariable 4 :=
  Units.ext rfl

end Published2.Links.KirbyMelvin
