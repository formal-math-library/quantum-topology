/-
The polynomials in dimensions given by traces of symmetrised products.
-/
import Canon.Lemmas.LieSuper.SlTwoTrace.Orbit
import Canon.Lemmas.LieSuper.SlTwoTrace.Power
import Canon.Lemmas.WRT.GaussianShift.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Traces as polynomials in the dimensions

The power sums of the weights are polynomials in the dimension, whose central difference is twice
a monomial. Putting them in place of the powers of the radii in the radial derivative of an orbit
average gives the polynomial in dimensions of a trace of symmetrised products of spin matrices:
its alternating shift is `2 ^ m` times that radial derivative.

## Main definitions and results

* `SlTwoTrace.weightPowerSum`
* `SlTwoTrace.spinTracePolynomial`, `SlTwoTrace.spinTrace`
* `SlTwoTrace.alternatingShift_spinTracePolynomial`
-/

noncomputable section

open Finset

namespace SlTwoTrace

/-- The polynomial whose value at `n` is the sum of the `k`-th powers of the weights of dimension
`n`. -/
def weightPowerSum (k : ℕ) : Polynomial ℂ :=
  ∑ p ∈ range (k + 1), Polynomial.C ((k.choose p : ℂ) * (-2) ^ p / (p + 1)) *
    (Polynomial.X - 1) ^ (k - p) *
      (Polynomial.bernoulli p.succ - Polynomial.C (bernoulli p.succ)).map (algebraMap ℚ ℂ)

/-- The weight power sum at `n` is the sum of the `k`th powers of the weights of dimension `n`. -/
theorem eval_weightPowerSum (k n : ℕ) :
    (weightPowerSum k).eval (n : ℂ) = ∑ i : Fin n, (weight n i : ℂ) ^ k := by
  have hp : ∀ p : ℕ, ((p + 1 : ℕ) : ℂ) * ∑ i ∈ range n, (i : ℂ) ^ p =
      ((Polynomial.bernoulli p.succ - Polynomial.C (bernoulli p.succ)).map (algebraMap ℚ ℂ)).eval
        (n : ℂ) := fun p => by
    rw [← map_natCast (algebraMap ℚ ℂ) n, Polynomial.eval_map_apply, Polynomial.eval_sub,
      Polynomial.eval_C, ← Polynomial.sum_range_pow_eq_bernoulli_sub]
    simp
  have hw : ∀ i : ℕ, ((n : ℂ) - 1 - 2 * i) ^ k = ∑ p ∈ range (k + 1),
      (k.choose p : ℂ) * (-2) ^ p * ((n : ℂ) - 1) ^ (k - p) * (i : ℂ) ^ p := fun i => by
    rw [sub_eq_neg_add, ← neg_mul, add_pow]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_pow]
    ring
  simp only [weight, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((n : ℂ) - 1 - 2 * i) ^ k) n,
    sum_congr rfl fun i _ => hw i, sum_comm, weightPowerSum, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, ← hp]
  have : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  push_cast
  field_simp

/-- **The central difference of the power sum of the weights.** -/
theorem weightPowerSum_comp_sub (k : ℕ) :
    (weightPowerSum k).comp (Polynomial.X + 1) - (weightPowerSum k).comp (Polynomial.X - 1) =
      Polynomial.C (1 + (-1) ^ k) * Polynomial.X ^ k := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono
    (s := Set.range fun m : ℕ => ((m + 1 : ℕ) : ℂ)) ?_
    (Set.infinite_range_of_injective fun a b h => Nat.succ_injective (Nat.cast_injective h)))
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]
  rw [show ((m + 1 : ℕ) : ℂ) - 1 = (m : ℕ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℂ) + 1 = (m + 2 : ℕ) by push_cast; ring, eval_weightPowerSum,
    eval_weightPowerSum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin m, weight (m + 2) i.succ.castSucc = weight m i := fun i => by
    simp only [weight, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [h0]
  simp only [weight, Fin.val_castSucc, Fin.val_zero, Fin.val_last]
  push_cast
  rw [show ((m : ℂ) + 2 - 1 - 2 * (m + 1)) = -(m + 1) by ring, neg_pow]
  ring

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- The substitution of the power sums of the weights for the powers of the variables. -/
def powerSumSubstitution : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  (basisMonomials σ ℂ).constr ℂ fun d => ∏ x, Polynomial.aeval (X x) (weightPowerSum (d x))

/-- The substitution on a monomial. -/
theorem powerSumSubstitution_monomial (d : σ →₀ ℕ) (r : ℂ) :
    powerSumSubstitution (monomial d r) =
      C r * ∏ x, Polynomial.aeval (X x) (weightPowerSum (d x)) := by
  have h : monomial d r = r • basisMonomials σ ℂ d := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [powerSumSubstitution, h, map_smul, Module.Basis.constr_basis, smul_eq_C_mul]

/-- The polynomial in the dimensions of the traces of symmetrised products of spin matrices. -/
def spinTracePolynomial : MvPolynomial (σ × Fin 3) ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  powerSumSubstitution ∘ₗ radialDerivative ∘ₗ orbitAverage

/-- The trace in dimensions `n` of symmetrised products of spin matrices. -/
def spinTrace (n : σ → ℕ) : MvPolynomial (σ × Fin 3) ℂ →ₗ[ℂ] ℂ :=
  (aeval fun x => (n x : ℂ)).toLinearMap ∘ₗ spinTracePolynomial

/-- The value of the polynomial at natural numbers is the trace in those dimensions. -/
theorem eval_spinTracePolynomial (n : σ → ℕ) (f : MvPolynomial (σ × Fin 3) ℂ) :
    eval (fun x => (n x : ℂ)) (spinTracePolynomial f) = spinTrace n f := by
  simp [spinTrace, aeval_eq_eval]

/-- The alternating shift undoes the substitution up to the signs of the degrees. -/
theorem alternatingShift_powerSumSubstitution [DecidableEq σ] (d : σ →₀ ℕ) :
    alternatingShift (powerSumSubstitution (monomial d (1 : ℂ))) =
      monomial d (∏ x, (1 + (-1) ^ d x)) := by
  refine MvPolynomial.funext fun v => ?_
  rw [powerSumSubstitution_monomial, map_one, one_mul, eval_alternatingShift, eval_monomial,
    Finsupp.prod_fintype _ _ fun x => pow_zero _, ← prod_mul_distrib]
  have hfac : ∀ x, (1 + (-1) ^ d x) * v x ^ d x = ∑ u : ℤˣ,
      ((u : ℤ) : ℂ) * (weightPowerSum (d x)).eval (v x + ((u : ℤ) : ℂ)) := fun x => by
    have h := congrArg (Polynomial.eval (v x)) (weightPowerSum_comp_sub (d x))
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at h
    rw [UnitsInt.univ, sum_insert (by decide), sum_singleton, ← h]
    simp [sub_eq_add_neg]
  simp only [hfac, Fintype.prod_sum, map_prod]
  refine sum_congr rfl fun ε _ => ?_
  rw [Int.cast_prod, prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun x _ => ?_
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map, eval_X]
  congr 1
  ext i
  simp

/-- **The alternating shift of the polynomial of a trace is `2 ^ m` times the radial derivative of
the orbit average.** -/
theorem alternatingShift_spinTracePolynomial [DecidableEq σ] (f : MvPolynomial (σ × Fin 3) ℂ) :
    alternatingShift (spinTracePolynomial f) =
      (2 : ℂ) ^ Fintype.card σ • radialDerivative (orbitAverage f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, smul_add]
  | monomial e r =>
    set s := r * (∏ x, orbitMoment fun a => e (x, a)) *
      ((∏ x, (radialExponent e x + 1) : ℕ) : ℂ)
    have hs : radialDerivative (orbitAverage (monomial e r)) = monomial (radialExponent e) s := by
      rw [orbitAverage_monomial, radialDerivative_monomial]
    have h1 : monomial (radialExponent e) s = s • monomial (radialExponent e) (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    simp only [spinTracePolynomial, LinearMap.comp_apply, hs]
    rw [h1, map_smul, map_smul, alternatingShift_powerSumSubstitution, smul_monomial,
      smul_monomial, smul_monomial]
    congr 1
    simp only [smul_eq_mul, mul_one]
    by_cases hodd : ∀ x, Even (∑ a, e (x, a))
    · rw [prod_congr rfl (g := fun _ => (2 : ℂ)) fun x _ => by
        rw [radialExponent_apply, (hodd x).neg_one_pow]; norm_num, prod_const, card_univ]
      ring
    · obtain ⟨x, hx⟩ := not_forall.1 hodd
      have h0 : (∏ x, orbitMoment fun a => e (x, a)) = 0 :=
        prod_eq_zero (mem_univ x) (orbitMoment_eq_zero hx)
      simp [s, h0]

end SlTwoTrace

end
