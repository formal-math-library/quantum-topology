/-
The quantum Serre elements of power series of the proofs are the official ones.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Hadic.FormalSeriesComplete
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup

/-!
# Quantum Serre elements of power series

The quantum Serre element `Canon.FormalQuantumGroup.serre` of the proofs, formed in power series
over a `k`-algebra, is the official `QuantumGroup.serreSum` in the algebra `Hadic.FormalSeries` of
these series over `k⟦X⟧`.

## Main statements

* `Published2.Links.FormalUh.serre_eq_serreSum`: the two Serre elements agree.
-/

noncomputable section

open PowerSeries Hadic.FormalSeries

namespace Published2.Links.FormalUh

variable {I k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A]

/-- The quantum Serre element of a family of series in the proofs, with its binomial coefficients
at `q i`, is the official one of the two series at `i` and `j`, for all scalings, every integer
matrix and all indices. -/
theorem serre_eq_serreSum (d : I → kˣ) (a : I → I → ℤ) (x : I → Hadic.FormalSeries A) (i j : I) :
    Canon.FormalQuantumGroup.serre d a (fun l => toPowerSeries (x l)) i j =
      toPowerSeries
        (QuantumGroup.serreSum (Canon.FormalQuantumGroup.q d i) (a i j) (x i) (x j)) := by
  simp only [Canon.FormalQuantumGroup.serre, QuantumGroup.serreSum, map_sum,
    QuantumGroup.Uq.balancedBinomial_natCast, QuantumGroup.otherQBinom_eq, toPowerSeries_smul,
    map_mul, map_pow]
  rfl

end Published2.Links.FormalUh
