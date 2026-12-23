/-
Averages over spheres of polynomials in vectors of three coordinates.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Orbit averages

The orbit average of a polynomial in vectors of three coordinates indexed by `σ` averages it over
spheres of radii `(I / 2) X_x`, one for each `x`: a monomial whose exponents at `x` are `α_x` goes
to the product over `x` of `(I / 2) ^ |α_x| ∏ (α_x a - 1)!! / (|α_x| + 1)!!` times
`X_x ^ |α_x|`, and to zero unless all exponents are even.

## Main definitions and results

* `SlTwoTrace.gaussMoment`: the moments of a standard Gaussian.
* `SlTwoTrace.orbitAverage`
* `SlTwoTrace.orbitAverage_sum_sq_mul`: a squared length goes to `-X_x ^ 2 / 4`.
-/

noncomputable section

open Finset MvPolynomial Nat

namespace SlTwoTrace

/-- The moments of a standard Gaussian: `(k - 1)!!` for even `k`, zero for odd `k`. -/
def gaussMoment (k : ℕ) : ℕ :=
  if Even k then (k - 1)‼ else 0

/-- The Gaussian moment of order `k + 2` is `k + 1` times that of order `k`. -/
theorem gaussMoment_add_two (k : ℕ) : gaussMoment (k + 2) = (k + 1) * gaussMoment k := by
  by_cases h : Even k
  · simp only [gaussMoment, if_pos h, if_pos (Nat.even_add.2 (iff_of_true h even_two))]
    exact doubleFactorial_add_one k
  · simp [gaussMoment, h, Nat.even_add, even_two]

/-- The Gaussian moments of even order are positive. -/
theorem gaussMoment_pos {k : ℕ} (h : Even k) : 0 < gaussMoment k := by
  rw [gaussMoment, if_pos h]
  exact doubleFactorial_pos _

/-- The average of the monomial of exponent `α` over the sphere of radius `I / 2`. -/
def orbitMoment (α : Fin 3 → ℕ) : ℂ :=
  (Complex.I / 2) ^ (∑ a, α a) * (∏ a, gaussMoment (α a) : ℕ) / gaussMoment ((∑ a, α a) + 2)

/-- The average of a monomial of odd degree is zero. -/
theorem orbitMoment_eq_zero {α : Fin 3 → ℕ} (h : ¬Even (∑ a, α a)) : orbitMoment α = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ¬Even (α a) := by
    by_contra hc
    push Not at hc
    exact h (Finset.even_sum _ fun a _ => hc a)
  rw [orbitMoment, prod_eq_zero (mem_univ a) (show gaussMoment (α a) = 0 from if_neg ha),
    Nat.cast_zero, mul_zero, zero_div]

/-- Adding two to each exponent in turn multiplies the moments together by `-1 / 4`. -/
theorem sum_orbitMoment_add_two (α : Fin 3 → ℕ) :
    ∑ a, orbitMoment (Function.update α a (α a + 2)) = -(1 / 4) * orbitMoment α := by
  have hI : (Complex.I / 2) ^ 2 = -(1 / 4) := by
    rw [div_pow, Complex.I_sq]
    norm_num
  have hs : ∀ a, ∑ b, Function.update α a (α a + 2) b = (∑ b, α b) + 2 := fun a => by
    fin_cases a <;> simp [Fin.sum_univ_three, Function.update] <;> ring
  have hp : ∀ a, ∏ b, gaussMoment (Function.update α a (α a + 2) b) =
      (α a + 1) * ∏ b, gaussMoment (α b) := fun a => by
    fin_cases a <;> simp [Fin.prod_univ_three, Function.update, gaussMoment_add_two] <;> ring
  have hsum : ((∑ a, (α a + 1) : ℕ) : ℂ) = ((∑ a, α a) + 3 : ℕ) := by
    simp [sum_add_distrib]
  have hne : ((∑ a, α a) + 3 : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero ((∑ a, α a) + 2)
  simp only [orbitMoment, hs, hp, gaussMoment_add_two ((∑ a, α a) + 2)]
  simp only [Nat.cast_mul, mul_div_assoc, ← mul_sum, ← sum_mul]
  rw [← Nat.cast_sum, hsum, pow_add, hI]
  generalize ∑ a, α a = k at hne ⊢
  generalize gaussMoment (k + 2) = g
  rcases eq_or_ne (g : ℂ) 0 with hg | hg
  · simp [hg]
  push_cast
  rw [show (k : ℂ) + 2 + 1 = k + 3 by ring]
  field_simp

variable {σ : Type*} [Fintype σ]

/-- The total exponents at each vector. -/
def radialExponent (e : σ × Fin 3 →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => ∑ a, e (x, a)

/-- The radial exponent at `x` is the sum of the exponents of its three coordinates. -/
@[simp]
theorem radialExponent_apply (e : σ × Fin 3 →₀ ℕ) (x : σ) :
    radialExponent e x = ∑ a, e (x, a) :=
  rfl

/-- The average over spheres of radii `(I / 2) X_x`. -/
def orbitAverage : MvPolynomial (σ × Fin 3) ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  (basisMonomials (σ × Fin 3) ℂ).constr ℂ fun e =>
    monomial (radialExponent e) (∏ x, orbitMoment fun a => e (x, a))

/-- The orbit average of a monomial. -/
theorem orbitAverage_monomial (e : σ × Fin 3 →₀ ℕ) (r : ℂ) :
    orbitAverage (monomial e r) =
      monomial (radialExponent e) (r * ∏ x, orbitMoment fun a => e (x, a)) := by
  have h : monomial e r = r • basisMonomials (σ × Fin 3) ℂ e := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [orbitAverage, h, map_smul, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- **A squared length goes to `-X_x ^ 2 / 4`.** -/
theorem orbitAverage_sum_sq_mul (x : σ) (f : MvPolynomial (σ × Fin 3) ℂ) :
    orbitAverage ((∑ a, X (x, a) ^ 2) * f) = C (-(1 / 4)) * X x ^ 2 * orbitAverage f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial e r =>
    have hexp : ∀ a : Fin 3, radialExponent (Finsupp.single (x, a) 2 + e) =
        Finsupp.single x 2 + radialExponent e := fun a => Finsupp.ext fun y => by
      simp only [radialExponent_apply, Finsupp.add_apply, sum_add_distrib]
      congr 1
      by_cases h : y = x
      · subst h
        simp [Finsupp.single_apply, Prod.ext_iff]
      · simp [Prod.ext_iff, Ne.symm h]
    have hmom : ∀ a : Fin 3,
        (∏ y, orbitMoment fun b => (Finsupp.single (x, a) 2 + e : σ × Fin 3 →₀ ℕ) (y, b)) =
          orbitMoment (Function.update (fun b => e (x, b)) a (e (x, a) + 2)) *
            ∏ y ∈ univ.erase x, orbitMoment fun b => e (y, b) := fun a => by
      rw [← mul_prod_erase _ _ (mem_univ x)]
      congr 1
      · congr 1
        funext b
        by_cases h : b = a
        · subst h
          simp [Nat.add_comm]
        · simp [Prod.ext_iff, h]
      · refine prod_congr rfl fun y hy => congrArg orbitMoment (funext fun b => ?_)
        simp [Prod.ext_iff, (ne_of_mem_erase hy).symm]
    simp only [sum_mul, X_pow_eq_monomial, monomial_mul, one_mul, map_sum, orbitAverage_monomial,
      C_mul_monomial, mul_one, hexp, hmom]
    rw [← map_sum, ← mul_sum, ← sum_mul, sum_orbitMoment_add_two,
      ← mul_prod_erase _ _ (mem_univ x)]
    congr 1
    ring

end SlTwoTrace

end
