/-
The idempotent of a matching in the arc algebra.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Published3.Khovanov.ArcIdempotent

/-!
# The idempotent of a matching in the arc algebra

The proof's basis vector of a matching closed by its mirror image, with the label `1` on every
circle, is the idempotent of the arc algebra at that matching.
-/

open KhovanovArc

namespace Published3.Links.MatchingIdempotent

/-- The two idempotents of a matching are equal. -/
theorem matchingIdempotent_eq {n : ℕ} (a : Matching n) : matchingIdempotent a = arcIdempotent a :=
  rfl

end Published3.Links.MatchingIdempotent
