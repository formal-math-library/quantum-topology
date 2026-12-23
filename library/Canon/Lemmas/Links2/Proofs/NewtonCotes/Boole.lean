/-
The quadrature of the proofs and the official closed Newton–Cotes formulas.
-/
import Canon.Lemmas.Manifold.Pontryagin.UniversalForm
import Canon.Published2.NewtonCotes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The quadrature with five nodes

The proofs on the first Pontryagin class use a quadrature with five nodes on the unit interval.  It
is the closed Newton–Cotes formula of order four.

## Main results

* `Published2.Links.NewtonCotes.quadNode_eq`: the nodes agree.
* `Published2.Links.NewtonCotes.quadWeight_eq`: the weights agree.
-/

open Polynomial

namespace Published2.Links.NewtonCotes

/-- The nodes of the proofs are those of the closed Newton–Cotes formula of order four. -/
theorem quadNode_eq : Manifold.quadNode = Published2.NewtonCotes.node 4 :=
  funext fun k => by simp [Manifold.quadNode, Published2.NewtonCotes.node]

/-- The quadrature of the proofs gives the integral of every polynomial of degree at most four. -/
theorem integral_eval_eq_sum {p : ℝ[X]} (hp : p.natDegree < 5) :
    ∫ x in (0 : ℝ)..1, p.eval x =
      ∑ k, Manifold.quadWeight k * p.eval (Manifold.quadNode k) := by
  simp only [eval_eq_sum_range' hp, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun x : ℝ => p.coeff i * x ^ i).intervalIntegrable _ _,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul, integral_pow,
    ← Manifold.sum_quadWeight_mul (n := i + 1) (Finset.mem_range.1 hi), Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The weights of the proofs are those of the closed Newton–Cotes formula of order four. -/
theorem quadWeight_eq : Manifold.quadWeight = Published2.NewtonCotes.weight 4 := by
  funext k
  have hinj : Set.InjOn (Published2.NewtonCotes.node 4) (Finset.univ : Finset (Fin 5)) :=
    fun i _ j _ h => by
      simpa [Published2.NewtonCotes.node, Fin.ext_iff] using h
  have hk := Finset.mem_univ k
  rw [Published2.NewtonCotes.weight, integral_eval_eq_sum (by
    rw [Lagrange.natDegree_basis hinj hk]; simp), quadNode_eq, Finset.sum_eq_single k
      (fun j hj hjk => by rw [Lagrange.eval_basis_of_ne hjk.symm hj, mul_zero])
      (fun h => (h hk).elim), Lagrange.eval_basis_self hinj hk, mul_one]

end Published2.Links.NewtonCotes
