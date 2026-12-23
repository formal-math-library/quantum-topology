/-
The Fox derivative of the proofs and the official one.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FoxDerivative

/-!
# The Fox derivative

The proofs define the Fox derivative `Canon.foxDerivative j w` of an element `w` of a free group,
through a homomorphism to a semidirect product.  The official `FreeGroup.foxDerivativeB j` is a
linear map of the integral group ring, computed on reduced words.  The official one takes `w` to
`Canon.foxDerivative j w`, and is its linear extension.

## Main results

* `Published2.Links.FoxCalculus.foxDerivativeB_of`: the two agree on group elements.
* `Published2.Links.FoxCalculus.foxDerivativeB_eq_linearCombination`: the official derivative is the
  linear extension of the one of the proofs.
-/

namespace Published2.Links.FoxCalculus

variable {α : Type*} [DecidableEq α]

/-- The official Fox derivative of an element of the free group is its Fox derivative in the sense
of the proofs, for every element and every generator. -/
theorem foxDerivativeB_of (j : α) (w : FreeGroup α) :
    FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) = Canon.foxDerivative j w := by
  have inv (u : FreeGroup α) : Canon.foxDerivative j u⁻¹ =
      -(MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹ * Canon.foxDerivative j u) := by
    have h := Canon.foxDerivative_mul j u⁻¹ u
    rw [inv_mul_cancel, Canon.foxDerivative_one] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, FreeGroup.foxDerivative_one, Canon.foxDerivative_one]
  | of a => rw [FreeGroup.foxDerivative_of_of, Canon.foxDerivative_of]
  | inv_of a h => rw [FreeGroup.foxDerivative_of_inv, inv, h]
  | mul u v hu hv => rw [FreeGroup.foxDerivative_of_mul, Canon.foxDerivative_mul, hu, hv]

/-- The official Fox derivative is the linear map of the integral group ring that extends the Fox
derivative of the proofs. -/
theorem foxDerivativeB_eq_linearCombination (j : α) :
    FreeGroup.foxDerivativeB j = Finsupp.linearCombination ℤ (Canon.foxDerivative j) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap := by
  have : Canon.foxDerivative j = fun w ↦ FreeGroup.foxDerivativeWord j w.toWord :=
    funext fun w ↦ (foxDerivativeB_of j w).symm.trans (FreeGroup.foxDerivative_of_apply j w)
  rw [this]
  rfl

end Published2.Links.FoxCalculus
