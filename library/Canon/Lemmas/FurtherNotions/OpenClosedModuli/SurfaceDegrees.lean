/-
The degrees of the chains of families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Sections
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Classes

/-!
# The degrees of the chains of families of surfaces

## Main results

* `FurtherNotions.OpenClosedModuli.surfaceChain_mem_degree`
-/

open AlgebraicTopology ChainFactorization Module Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open SurfaceChains (ofDegree)

variable {L K : Type u} [CommRing K] {d e : ℤ} {n : ℕ} {α β : OpenClosedBoundary L}

/-- The determinant lines over a family have the degree given by the Betti numbers of its surfaces
and the number of outgoing open boundaries. -/
theorem degree_eq_finrank (X : OpenClosedFamily α β n) :
    X.degree = finrank ℤ (relativeCohomology ℤ X.carrier ℤ ∅ 0) -
      finrank ℤ (relativeCohomology ℤ X.carrier ℤ ∅ 1) - β.numOpen := by
  have h : ∀ i < 2, finrank ℤ (relativeCohomology ℤ (ExtendedSimplex n × X.carrier) ℤ ∅ i) =
      finrank ℤ (relativeCohomology ℤ X.carrier ℤ ∅ i) := fun i hi =>
    (LinearEquiv.ofBijective _ (bijective_map_of_isQuis (OpenClosedFamily.isQuis_fibreMap_empty
      (Classical.arbitrary _) (mapsTo_empty _ _)) i hi)).finrank_eq
  rw [OpenClosedFamily.degree, h 0 two_pos, h 1 one_lt_two]

/-- The degree of the chain of a family. -/
theorem surfaceChain_mem_degree (x : TwistedSimplex (det K d α β) n e) :
    surfaceChain x ∈ ofDegree (det K d α β) (n + d * x.1.degree) := by
  by_cases he : e = d * x.1.degree
  · exact Submodule.subset_span ⟨n, e, x, congrArg ((n : ℤ) + ·) he, rfl⟩
  · obtain ⟨X, s⟩ := x
    obtain rfl : s = 0 := Subtype.ext ((s : X.detSections K d e).2 he)
    rw [TwistedSimplex.surfaceChain_zero]
    exact zero_mem _

end FurtherNotions.OpenClosedModuli

end
