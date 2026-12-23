import Canon.Lemmas.GroupTheory.MilnorCongruence.Quotient
import Canon.Published2.MilnorPresentation

/-!
# The relations of Milnor's presentation

The normal subgroup of relations of the proofs is the official one.

## Main results

* `Published2.Links.MilnorPresentation.milnorRelations_eq`
-/

namespace Published2.Links.MilnorPresentation

/-- **The two normal subgroups of relations of Milnor's presentation are equal**, for every family
of words and every term of the lower central series. -/
theorem milnorRelations_eq {ι : Type*} (w : ι → FreeGroup ι) (n : ℕ) :
    FreeGroup.milnorRelations w n = Published2.MilnorPresentation.relations w n :=
  rfl

end Published2.Links.MilnorPresentation
