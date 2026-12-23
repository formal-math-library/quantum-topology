/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Seeds
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.XPart

/-!
# Theta functions on the cluster Poisson variety

The proofs about Donaldson–Thomas transformations have a formula for the theta functions on the
cluster Poisson variety, as Laurent polynomials in the coordinates of a seed. The library has a
predicate for them. The two agree.

## Main results

* `Published2.Links.PoissonTheta.isXThetaFunction_iff`
-/

open Cluster GarsideBaxter GarsideBaxter.DonaldsonThomas

namespace Published2.Links.PoissonTheta

variable {J : Type*} [Fintype J] [DecidableEq J] {η : Matrix J J ℤ} {ex : Finset J}

/-- **The theta functions on the cluster Poisson variety agree.** Let the matrix `η` be
skew-symmetric on the pairs with an exchangeable index, and let the theta functions of the seed be
finite sums. Then for every label `n` the Laurent polynomial
`GarsideBaxter.DonaldsonThomas.xThetaPoly` is the theta function of `n` as
`GarsideBaxter.IsXThetaFunction` defines it, and no other Laurent polynomial is. -/
theorem isXThetaFunction_iff (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    (n : J → ℤ) (θ : (J → ℤ) →₀ ℚ) : IsXThetaFunction η ex n θ ↔ θ = xThetaPoly η ex n := by
  rw [IsXThetaFunction, isThetaFunction_iff hη hfin, ← mapDomain_xThetaPoly hfin n]
  exact (Finsupp.mapDomain_injective (principalLift_injective η)).eq_iff

end Published2.Links.PoissonTheta
