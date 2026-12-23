import Canon.Aarhus.Proofs.RationalSurgery.ChainOmega
import Canon.Published2.HopfChain

/-!
# The series of a Hopf chain

The proofs of the rational surgery formula attach to a chain of Hopf links with integral framings
the series `Aarhus.openChainSeries a`: the exponential of half the linking form, times a wheels
element for the first and one for the last component.  It is the official integrand of surgery on
the chain, over the complex numbers.

## Main results

* `Published2.Links.HopfChain.complexChain_eq`: the linking matrix of the chain.
* `Published2.Links.HopfChain.openChainSeries_eq`: the series of the chain.
-/

namespace Published2.Links.HopfChain

open Published2.HopfChain

/-- The matrix of a chain in the proofs is the official linking matrix of a Hopf chain. -/
theorem complexChain_eq {m : ℕ} (a : Fin m → ℤ) :
    Aarhus.complexChain a = linkingMatrix fun i => (a i : ℂ) := by
  ext i j
  simp [linkingMatrix, Matrix.chain, apply_ite (Int.cast : ℤ → ℂ)]

/-- **The series of a chain** in the proofs is the official integrand of surgery on the Hopf chain
with the same framings. -/
theorem openChainSeries_eq {m : ℕ} (a : Fin (m + 1) → ℤ) :
    Aarhus.openChainSeries a = integrand fun i => (a i : ℂ) := by
  rw [Aarhus.openChainSeries, complexChain_eq, integrand, mul_assoc]
  simp

end Published2.Links.HopfChain
