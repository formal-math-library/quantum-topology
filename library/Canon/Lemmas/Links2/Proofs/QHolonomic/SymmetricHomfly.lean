/-
Operators on sequences with polynomial coefficients, and the operator of the trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilMinimal
import Canon.Lemmas.QHolonomic.Action
import Canon.Published2.SymmetricHomfly.Recursion

/-!
# Recursions of the symmetrically coloured HOMFLY-PT invariants

The proofs write an operator on sequences as a polynomial `∑ c_i X ^ i` in the shift, whose
coefficients `c_i` are polynomials in the multiplication operator, and
`Homfly.SymColour.opValue q f n` is the value at `n` of the sequence that the operator makes of `f`.
The official operators are the elements of the `q`-Weyl algebra in one variable, which acts on
functions of one variable by `QHolonomic.QWeylAlgebra.toEnd`.

## Main results

* `Published2.Links.QHolonomic.toEnd_weylOperator`: the two actions agree.
* `Published2.Links.QHolonomic.trefoilOp_eq`: the operator of the trefoil is the official one.
-/

noncomputable section

open Polynomial QHolonomic QHolonomic.QWeylAlgebra

namespace Published2.Links.QHolonomic

variable {R : Type*} [CommRing R]

/-- The element `∑ c_i(Q) E ^ i` of the `q`-Weyl algebra in one variable that belongs to a
polynomial `∑ c_i X ^ i` with polynomial coefficients. -/
def weylOperator (q : R) (α : R[X][X]) : QWeylAlgebra R q Unit :=
  α.sum fun i c => aeval (Q q ()) c * E q () ^ i

/-- **Operators on sequences agree**: for every commutative ring `R`, every `q` in it, every
sequence `f` and every polynomial `α` with polynomial coefficients, the value at `n` of the sequence
that the official action of the `q`-Weyl algebra makes of `f` is
`Homfly.SymColour.opValue q f n α`. -/
theorem toEnd_weylOperator (q : R) (f : ℕ → R) (n : ℕ) (α : R[X][X]) :
    toEnd R q (weylOperator q α) (fun m : Unit → ℕ => f (m ())) (fun _ => n) =
      Homfly.SymColour.opValue q f n α := by
  rw [weylOperator, Homfly.SymColour.opValue, sum_def, sum_def, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Module.End.mul_apply, toEnd_aeval_Q_apply, toEnd_E_pow_apply]
  simp

/-- **The operator of the trefoil agrees**: for every commutative ring and all `a` and `q` in it,
the operator of order two of the proofs is the official recursion of the right-handed trefoil. -/
theorem trefoilOp_eq (a q : R) :
    Homfly.SymColour.trefoilOp a q = Published2.SymmetricHomfly.trefoilRecursion a q := by
  have h {b₀ b₁ b₂ c₀ c₁ c₂ : R[X]} (h₀ : b₀ = c₀) (h₁ : b₁ = c₁) (h₂ : b₂ = -c₂) :
      (C b₀ + C b₁ * X + C b₂ * X ^ 2 : R[X][X]) = C c₀ + C c₁ * X - C c₂ * X ^ 2 := by
    rw [h₀, h₁, h₂, C_neg]
    ring
  refine h ?_ ?_ ?_
  · rw [Homfly.SymColour.trefoilC₀]
    ring
  · rw [Homfly.SymColour.trefoilC₁]
    ring
  · rw [Homfly.SymColour.trefoilC₂]
    ring

end Published2.Links.QHolonomic

end
