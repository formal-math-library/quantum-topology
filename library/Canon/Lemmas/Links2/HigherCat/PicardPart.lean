/-
The Picard part of a functor.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.Published2.PicardPart

/-!
# The Picard part of a functor

## Main statement

* `Published2.picardPart_map`: on functors, passing to the Picard part is the restriction to the
  Picard subgroupoids.
-/

open CategoryTheory HigherCat

namespace Published2

universe u

/-- On functors, passing to the Picard part is the restriction to the Picard subgroupoids. -/
theorem picardPart_map {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ B) :
    (picardPart n).map f = picardSubgroupoid.map f := rfl

end Published2
