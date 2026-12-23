/-
Equivalence of subsets by a homeomorphism of the space, in the port, is coarse equivalence.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Port.Notions.Manifold.Isotopy

/-!
# Equivalence of subsets by a homeomorphism of the space

`Port.AreHomeoEquivalent` says that some homeomorphism of the space carries the first of two subsets
onto the second.  It is the official coarse equivalence `Knot.CoarseEquivalent`.
-/

namespace Published2.Links.CoarseEquivalence

variable {X : Type*} [TopologicalSpace X]

/-- For all subsets `A` and `B` of every topological space, some homeomorphism of the space carries
`A` onto `B`, in the sense of `Port.AreHomeoEquivalent`, if and only if `A` and `B` are coarsely
equivalent in the official sense. -/
theorem port_areHomeoEquivalent_iff {A B : Set X} :
    Port.AreHomeoEquivalent A B ↔ Knot.CoarseEquivalent A B :=
  Iff.rfl

end Published2.Links.CoarseEquivalence
