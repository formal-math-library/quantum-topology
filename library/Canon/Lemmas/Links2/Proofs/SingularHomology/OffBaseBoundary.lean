import Canon.Lemmas.Links2.Proofs.SingularHomology.OffBase

/-!
# The differential of the singular chains off the base point

The proofs define the boundary of a combination of singular simplices that are not constant at `x₀`
by forgetting the constant simplices in the usual boundary.  It is the differential of the official
complex of singular chains of the pair `(X, {x₀})`.

## Main results

* `Published2.Links.SingularChains.offBaseEquiv_offBaseBoundary`: the two notions agree.
-/

noncomputable section

namespace Published2.Links.SingularChains

variable {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ)

/-- **The boundary off the base point.**  For every space, base point and degree, the isomorphism
from the free group on the simplices that are not constant at `x₀` to the official singular chains
of the pair carries the boundary of the proofs to the official differential. -/
theorem offBaseEquiv_offBaseBoundary (y : Canon.OffBase x₀ (n + 1) →₀ ℤ) :
    offBaseEquiv x₀ n (Canon.offBaseBoundary x₀ n y) =
      ((TopPair.singularChainComplex ℤ (subsetPair ({x₀} : Set X))).d (n + 1) n).hom
        (offBaseEquiv x₀ (n + 1) y) := by
  rw [← offBaseEquiv_d, Canon.ElementComplex.ofBasis_d]

end Published2.Links.SingularChains

end
