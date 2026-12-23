/-
The action of a transformation group on rational cohomology.
-/
import Canon.Lemmas.CassonGordon.Signature.ClassRepresentation
import Canon.Published3.AlgebraicTopology.CohomologyRepresentation

/-!
# Transformation groups and rational cohomology

The signatures of Casson and Gordon are computed from a group which acts on a manifold and on its
rational cohomology.  That representation is the official one for rational coefficients.

## Main result

* `Published3.Links.CohomologyRep.cohomologyRep_eq`
-/

namespace Published3.Links.CohomologyRep

variable (G M : Type) [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]

/-- **The representation** on rational cohomology is the official one. -/
theorem cohomologyRep_eq (k : ℕ) :
    AlgebraicTopology.cohomologyRep G M k = singularCohomologyRep ℚ G M ℚ k :=
  rfl

end Published3.Links.CohomologyRep
