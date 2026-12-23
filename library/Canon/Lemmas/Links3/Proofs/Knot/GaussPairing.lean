/-
The pairing of Gauss on chains of curves and the law of Biot and Savart.
-/
import Canon.Lemmas.Links3.Proofs.Knot.GaussLinkingIntegral
import Canon.Other.Proofs.Lemmas.Knot.Chain.Flux
import Canon.Published3.Knot.BiotSavart
import Canon.Published3.Knot.GaussPairing

/-!
# The pairing of Gauss on chains of curves

The bilinear extension of the linking integral of Gauss to chains of curves is the official pairing,
with the two chains exchanged, as the two linking integrals integrate in different orders.  For
disjoint chains of continuously differentiable curves the order does not matter.  The covector by
which the proofs integrate over one of the two curves is the scalar product with the official field
of Biot and Savart.

## Main results

* `Published3.Links.GaussPairing.pairing_swap`: for all chains.
* `Published3.Links.GaussPairing.pairing_eq`: for disjoint chains.
* `Published3.Links.GaussPairing.kernel_eq`: the magnetic field.
-/

open Canon.ChainLinking

namespace Published3.Links.GaussPairing

/-- The pairing as a double sum over the curves of the two chains. -/
theorem pairing_eq_sum (c d : Chain) :
    pairing c d = c.sum fun γ m => d.sum fun δ n => m * n * Canon.gaussLinkingIntegral γ δ := by
  simp only [pairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, Finset.smul_sum, zsmul_eq_mul, mul_assoc]

/-- The official pairing of two chains of curves is the pairing of the exchanged chains in the sense
of the proofs.  Nothing is assumed of the curves. -/
theorem pairing_swap (c d : Chain) : pairing d c = gaussLinkingPairing c d := by
  rw [pairing_eq_sum, Finsupp.sum_comm, gaussLinkingPairing]
  simp only [gaussLinkingIntegral_swap, mul_comm]

/-- **The pairings of chains agree** for chains of continuously differentiable curves such that no
curve of the first chain meets a curve of the second. -/
theorem pairing_eq {c d : Chain} (hc : ∀ γ ∈ c.support, ContDiff ℝ 1 γ)
    (hd : ∀ δ ∈ d.support, ContDiff ℝ 1 δ)
    (h : ∀ γ ∈ c.support, ∀ δ ∈ d.support, ∀ s t, γ s ≠ δ t) :
    pairing c d = gaussLinkingPairing c d := by
  rw [pairing_eq_sum]
  refine Finsupp.sum_congr fun γ hγ => Finsupp.sum_congr fun δ hδ => ?_
  rw [← gauss_comm (hc γ hγ) (hd δ hδ) (h γ hγ δ hδ), gaussLinkingIntegral_swap]

/-- **The magnetic fields agree.**  The covector at the point `x` that belongs to the curve `δ` at
the time `t` is the scalar product with the official integrand of the law of Biot and Savart. -/
theorem kernel_eq (δ : ℝ → V) (t : ℝ) (x : V) :
    kernel δ t x = innerSL ℝ (biotSavartDensity δ t x) := by
  rw [kernel, biotSavartDensity, map_smul, crossProduct]
  rfl

end Published3.Links.GaussPairing
