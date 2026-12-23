import Canon.Knot.Ambient
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Equivalence of subsets by a homeomorphism of the space

`Canon.AreHomeoEquivalent`, by which the theorems on knots and their complements compare two subsets
of a space, is the official coarse equivalence `Knot.CoarseEquivalent`.
-/

namespace Published2.Links.CoarseEquivalence

variable {X : Type*} [TopologicalSpace X]

/-- For all subsets `A` and `B` of every topological space, some homeomorphism of the space carries
`A` onto `B` in the sense of the proofs if and only if `A` and `B` are coarsely equivalent in the
official sense. -/
theorem areHomeoEquivalent_iff {A B : Set X} :
    Canon.AreHomeoEquivalent A B ↔ Knot.CoarseEquivalent A B :=
  Iff.rfl

end Published2.Links.CoarseEquivalence
