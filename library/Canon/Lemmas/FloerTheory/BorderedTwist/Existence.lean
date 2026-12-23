/-
Generic type D structures of provincially admissible diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedExamples.GenericModules
import Canon.Lemmas.FloerTheory.BorderedTwist.Generic

/-!
# Existence of type D structures

On a provincially admissible diagram the generic structures have type A modules, hence type D
structures.

## Main results

* `FloerTheory.BorderedTwist.holdsForGenericStructure_isTypeDStructure`: generic existence.
-/

open scoped Manifold

namespace FloerTheory.BorderedTwist

open BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Generic type D structures.**  On a provincially admissible diagram a generic structure has a
type D structure. -/
theorem holdsForGenericStructure_isTypeDStructure (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N :=
  exists_typeD_of_generic (BorderedExamples.holdsForGenericStructure_isTypeAModule hH)

end FloerTheory.BorderedTwist
