/-
The inclusion of pairs of the excision theorem.
-/
import Canon.Models.SingularExcision
import Canon.Published2.LocalHomology.PairMap

/-!
# The inclusion of pairs of the excision theorem

For subsets `A` and `B` of a space `X`, `SingularExcision.pairIncl` is the inclusion of pairs
`(B, A ∩ B) → (X, A)` whose map on homology is an isomorphism by excision.  It is the map of pairs
`Published2.LocalHomology.pairMap` given by the inclusion of `B` in `X`.
-/

universe u

open CategoryTheory Published2.LocalHomology SingularExcision

namespace Published2.Links.LocalHomology

/-- The excision inclusion `(B, A ∩ B) → (X, A)` is the map of pairs given by the inclusion
of `B`. -/
theorem forget_map_pairIncl (X : TopCat.{u}) (A B : Set X) :
    (MorphismProperty.Arrow.forget _ _ _).map (pairIncl X A B) =
      pairMap (A := {x : TopCat.of B | x.1 ∈ A}) (subspaceι B) fun _ h => h :=
  rfl

end Published2.Links.LocalHomology
