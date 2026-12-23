import Canon.Cluster.XMutationRun
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Monomials on the positive orthant

The filter of the positive points near the origin, the monomials on the positive orthant, and
the fact that mutations of coordinates keep the orthant.

## Main definitions

* `positiveOrigin`: the positive points near the origin.
* `monomial`: the monomial with given exponents.

## Main statements

* `xMutationValue_pos`: mutations preserve the positive orthant.
-/

open Cluster Filter Topology

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*}

/-- The positive points near the origin. -/
def positiveOrigin (I : Type*) : Filter (I → ℝ) :=
  𝓝[{x | ∀ i, 0 < x i}] 0

/-- Mutations preserve the positive orthant. -/
theorem xMutationValue_pos [DecidableEq I] (ε : Matrix I I ℤ) (k : I) {x : I → ℝ}
    (hx : ∀ i, 0 < x i) (i : I) :
    0 < xMutationValue ε k x i := by
  rw [xMutationValue]
  split
  · exact inv_pos.2 (hx k)
  · exact mul_pos (hx i) (zpow_pos (by linarith [zpow_pos (hx k) (-Int.sign (ε i k))]) _)

variable [Fintype I]

/-- The monomial with the exponents `c`. -/
def monomial (c : I → ℤ) (x : I → ℝ) : ℝ :=
  ∏ j, x j ^ c j

/-- Monomials are positive on the positive orthant. -/
theorem monomial_pos (c : I → ℤ) {x : I → ℝ} (hx : ∀ i, 0 < x i) : 0 < monomial c x :=
  Finset.prod_pos fun j _ => zpow_pos (hx j) _

/-- The monomial of the opposite exponents. -/
theorem monomial_neg (c : I → ℤ) (x : I → ℝ) : monomial (-c) x = (monomial c x)⁻¹ := by
  simp [monomial, Finset.prod_inv_distrib]

end GarsideBaxter.DonaldsonThomas
