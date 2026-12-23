/-
Linear forms on equivariant cohomology with constant values.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.LagrangeIdentity
import Canon.Lemmas.GromovWitten.VirtualClass.PointClass
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Constant values

A linear form on the equivariant cohomology of a space over the binary forms has values in the
Laurent polynomials in the parameter.  Its value at a class is determined by its values at the
products of this class with the classes of the fixed divisors.

## Main results

* `GromovWitten.T_mul_eq_toLaurent_sum`: the value at a class.
* `GromovWitten.eq_C_of_pointClass`: when it is a constant.
-/

open Finset Polynomial LaurentPolynomial AlgebraicTopology StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]
  {r : ℕ} {b : C(P, FormSpace r)} (hb : ∀ (t : Unit → ℂˣ) x, b (t • x) = t • b x)

/-- **The value of a linear form at a class `x`** in terms of its values at the products of `x` with
the classes of the fixed divisors, each over the Euler class of the tangent space there. -/
theorem T_mul_eq_toLaurent_sum {c : ComplexCohomology (HomotopyQuotient Unit P) →ₗ[ℂ] ℂ[T;T⁻¹]}
    (hu : ∀ a, c (a * borelParameter P) = T 1 * c a)
    {x : ComplexCohomology (HomotopyQuotient Unit P)} {L : Fin (r + 1) → ℂ[X]}
    (hc : ∀ j, c (x * ComplexCohomology.pullback (homotopyQuotientMap id b hb) (pointClass j)) =
      toLaurent (L j)) : T r * c x =
    toLaurent (∑ j : Fin (r + 1),
      (∏ i ∈ univ.erase j, (((j : ℕ) : ℂ) - (i : ℕ)))⁻¹ • L j) := by
  have hm : Function.Injective fun i : Fin (r + 1) => ((i : ℕ) : ℂ) :=
    Nat.cast_injective.comp Fin.val_injective
  have h := pow_mul_eq_sum_of_interpolation hm (h := evenHyperplaneClass hb) (u := evenParameter P)
    (t := T 1) (c := c) (fun a => (congrArg c ((evenParameter P).2.commute a).eq).trans (hu a)) x
  have hj (j : Fin (r + 1)) : c ((∏ i ∈ univ.erase j,
      (evenHyperplaneClass hb - ((i : ℕ) : ℂ) • evenParameter P)) • x) = toLaurent (L j) := by
    rw [← evenPullback_pointClass, ← hc]
    exact congrArg c ((evenPullback _ (pointClass j)).2.commute x).eq
  simp only [hj, Fintype.card_fin, Nat.add_sub_cancel, ← toLaurentAlg_apply, ← map_smul,
    ← map_sum] at h
  rw [T_pow, mul_one] at h
  exact h

/-- The value of a linear form at a class `x` is the constant `N` if its values at the products of
`x` with the classes of the fixed divisors, each over the Euler class of the tangent space there,
add up to `N`. -/
theorem eq_C_of_pointClass {c : ComplexCohomology (HomotopyQuotient Unit P) →ₗ[ℂ] ℂ[T;T⁻¹]}
    (hu : ∀ a, c (a * borelParameter P) = T 1 * c a)
    {x : ComplexCohomology (HomotopyQuotient Unit P)} {L : Fin (r + 1) → ℂ[X]}
    (hc : ∀ j, c (x * ComplexCohomology.pullback (homotopyQuotientMap id b hb) (pointClass j)) =
      toLaurent (L j)) {N : ℂ}
    (hx : ∀ t ≠ 0, ∑ j : Fin (r + 1),
      (∏ i ∈ univ.erase j, (((j : ℕ) : ℂ) - (i : ℕ)))⁻¹ * (L j).eval t = t ^ r * N) :
    c x = LaurentPolynomial.C N := by
  have hP : ∑ j : Fin (r + 1), (∏ i ∈ univ.erase j, (((j : ℕ) : ℂ) - (i : ℕ)))⁻¹ • L j =
      X ^ r * Polynomial.C N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun t (ht : t ≠ 0) => ?_)
      (Set.finite_singleton (0 : ℂ)).infinite_compl)
    simpa [eval_finsetSum, mul_comm N] using hx t ht
  refine (isUnit_T (r : ℤ)).mul_left_cancel ((T_mul_eq_toLaurent_sum hb hu hc).trans ?_)
  rw [hP, map_mul, toLaurent_X_pow, toLaurent_C]

end GromovWitten
