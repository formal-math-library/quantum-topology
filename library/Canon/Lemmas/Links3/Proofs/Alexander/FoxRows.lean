import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFox
import Canon.Published3.Alexander.FoxJacobian

/-!
# Rows of Fox derivatives

The free differential of a word, read in the Laurent polynomials or in the group ring of a
commutative group, is the Fox Jacobian matrix of the word as a single relator.

## Main results

* `laurentRow_eq_foxJacobian`, `multiRow_eq_foxJacobian`
-/

open FurtherProofs.RationalSurgery.Alexander

namespace Published3.Links.FoxRows

variable {α : Type*} [DecidableEq α]

/-- The row of the Fox derivatives of a word, read in the Laurent polynomials along a homomorphism
to the infinite cyclic group, is the Fox Jacobian matrix of this one relator. -/
theorem laurentRow_eq_foxJacobian (ψ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    laurentRow ψ w =
      (foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp ψ) fun _ : Unit => w).row () :=
  rfl

/-- The row of the Fox derivatives of a word, read in the group ring of a commutative group, is the
Fox Jacobian matrix of this one relator. -/
theorem multiRow_eq_foxJacobian {A : Type*} [AddCommGroup A] (χ : FreeGroup α →* Multiplicative A)
    (w : FreeGroup α) : multiRow χ w =
      (foxJacobian ((AddMonoidAlgebra.of ℤ A).comp χ) fun _ : Unit => w).row () :=
  rfl

end Published3.Links.FoxRows
