import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FoxMatrix
import Canon.Published3.Alexander.FoxJacobian

/-!
# The two Fox Jacobian matrices

`Canon.foxDerivative` reads the Fox derivative of a word off a homomorphism to a semidirect product,
`FreeGroup.foxDerivativeB` computes it letter by letter. Both obey the product rule and agree on the
generators, so they are equal, and with them the matrices of the derivatives of the relators of a
presentation, read in any ring. The row of the derivatives of one word, read in the Laurent
polynomials along its degree, is the case of a single relator.

## Main results

* `Published3.Links.FoxJacobian.foxDerivative_eq`
* `Published3.Links.FoxJacobian.foxMatrix_eq_foxJacobian`
* `Published3.Links.FoxJacobian.foxRow_eq_foxJacobian`
-/

namespace Published3.Links.FoxJacobian

open MonoidAlgebra

variable {α : Type*} [DecidableEq α]

/-- The derivative read off the homomorphism to the semidirect product is the Fox derivative. -/
theorem foxDerivative_eq (j : α) (w : FreeGroup α) :
    Canon.foxDerivative j w = FreeGroup.foxDerivativeB j (of ℤ (FreeGroup α) w) := by
  have hinv (i : α) : Canon.foxDerivative j (FreeGroup.of i)⁻¹ =
      -(of ℤ (FreeGroup α) (FreeGroup.of i)⁻¹ * Canon.foxDerivative j (FreeGroup.of i)) := by
    have h := Canon.foxDerivative_mul j (FreeGroup.of i)⁻¹ (FreeGroup.of i)
    rw [inv_mul_cancel, Canon.foxDerivative_one] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  induction w using FreeGroup.induction_on with
  | C1 => rw [Canon.foxDerivative_one, map_one, FreeGroup.foxDerivative_one]
  | of i => rw [Canon.foxDerivative_of, FreeGroup.foxDerivative_of_of]
  | inv_of i ih => rw [hinv, ih, FreeGroup.foxDerivative_of_inv]
  | mul u v hu hv => rw [Canon.foxDerivative_mul, hu, hv, FreeGroup.foxDerivative_of_mul]

/-- The matrices of the Fox derivatives of the relators of a presentation, read in a ring along a
homomorphism from the free group to its multiplicative monoid, are equal. -/
theorem foxMatrix_eq_foxJacobian {κ R : Type*} [Ring R] (φ : FreeGroup α →* R)
    (r : κ → FreeGroup α) : Canon.foxMatrix φ r = foxJacobian φ r := by
  ext k j
  exact congrArg (MonoidAlgebra.lift ℤ R (FreeGroup α) φ) (foxDerivative_eq j (r k))

/-- The row of the Fox derivatives of a word is the Jacobian matrix of the word as a single relator,
read in the Laurent polynomials along the degree of words. -/
theorem foxRow_eq_foxJacobian {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (π : FreeGroup α →* G) (w : FreeGroup α) :
    Canon.foxRow φ π w = (foxJacobian (Canon.wordWeight φ π) fun _ : Unit => w).row () := by
  rw [← foxMatrix_eq_foxJacobian]
  rfl

end Published3.Links.FoxJacobian
