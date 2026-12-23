import Canon.FloerAnalysis.RelativeClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ComplRestrict
import Canon.Lemmas.SingularCohomology.FreeRank
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Have

/-!
# The second Betti number of a filling

When the rational classes of degree two of a compact four-manifold lift uniquely relative to the
boundary, the rational classes relative to the boundary form a space whose dimension is the rank
of the second integral cohomology: the intersection form is a form in `b₂` variables.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.finite_relativeCohomology_boundary`
* `FurtherProofs.DInvariant.FloerAnalysis.finrank_relativeCohomology_boundary`
-/

open scoped Manifold ContDiff

open AlgebraicTopology Module

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The classes relative to the boundary form a space of finite dimension when they are those of
the manifold. -/
theorem finite_relativeCohomology_boundary
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    Module.Finite ℚ (relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) X
  have := hN.finite_singularCohomologyB_rat 2
  exact Module.Finite.of_injective _ hb.1

/-- The classes relative to the boundary form a space of dimension `b₂`, the rank of the second
integral cohomology, when they are those of the manifold. -/
theorem finrank_relativeCohomology_boundary
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    finrank ℚ (relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) =
      finrank ℤ (singularCohomologyB ℤ X ℤ 2) := by
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq]
  exact (finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) X 1).symm

end FurtherProofs.DInvariant.FloerAnalysis
