import Canon.Aarhus.Proofs.RationalSurgery.ChainNumbers
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Links2.HopfChain.ClosedFormula
import Canon.Lemmas.Links2.Proofs.Aarhus.HopfChain

/-!
# The value of a chain is a formal Gaussian integral over a Hopf chain

The proofs write the integral over a framed Hopf chain with the corners of the inverse of its
linking matrix.  In official terms it is the formal Gaussian integral of the integrand of surgery on
the chain, times the constant factor of the formula of Bar-Natan and Lawrence.

## Main result

* `Published2.Links.HopfChain.chainValue_eq`
-/

open Aarhus Jacobi Published2.HopfChain

namespace Published2.Links.HopfChain

/-- **The value of a chain in the proofs** is

`⟨Ω, Ω⟩ ^ (-(m + 2)) · exp (-θ ∑ a_i / 48) · ∫ exp (½ ∑ l_ij x_i x_j) Ω_{x_0} Ω_{x_m} dx_0 ⋯ dx_m`,

where `a 0, …, a m` are the framings, `l` is the official linking matrix of the Hopf chain, the
integrand is the official one and `∫` is the official formal Gaussian integral. -/
theorem chainValue_eq {m : ℕ} (a : Fin (m + 1) → ℤ) :
    chainValue (wheelsPairing ℂ) a =
      Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) ^ (m + 2) *
        thetaExp (-(∑ i, (a i : ℂ)) / 48) *
        gaussianIntegral (linkingMatrix fun i => (a i : ℂ)) (integrand fun i => (a i : ℂ)) := by
  rw [chainValue, seriesPairing_wheels_wheels, gaussianIntegral_integrand, complexChain_eq]
  simp only [neg_add, add_div, thetaExp_add, mul_assoc]

end Published2.Links.HopfChain
