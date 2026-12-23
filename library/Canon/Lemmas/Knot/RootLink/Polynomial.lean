/-
The polynomial in two variables whose roots in the second are scaled roots of a monic family.
-/
import Canon.Knot.TransverseCLink
import Canon.Lemmas.Analysis.MonicRoots.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The polynomial of a family of monic polynomials

For polynomials `A l`, the polynomial `RootLink.poly ε A` in `z`, `w` is
`ε ^ n * (uⁿ + ∑ A l (z) uˡ)` at `w = ε u`.

## Main results

* `Knot.RootLink.hasDerivAt_eval`: the chain rule for `TransverseCLink.differential`.
* `Knot.RootLink.eval_poly`, `Knot.RootLink.mul_eval_pderiv_poly`, `Knot.RootLink.poly_ne_C`.
-/

open MvPolynomial Knot.TransverseCLink

noncomputable section

namespace Knot.RootLink

variable {n : ℕ}

/-- The values at `z` of the coefficients. -/
def coeffs (A : Fin n → Polynomial ℂ) (z : ℂ) (l : Fin n) : ℂ := (A l).eval z

/-- The polynomial `wⁿ + ∑ εⁿ⁻ˡ A l (z) wˡ`. -/
def poly (ε : ℂ) (A : Fin n → Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  X 1 ^ n + ∑ l : Fin n, C (ε ^ (n - (l : ℕ))) * Polynomial.aeval (X 0) (A l) * X 1 ^ (l : ℕ)

/-- A polynomial in the first variable alone has the values of the polynomial. -/
theorem eval_aeval_X_zero (q : Polynomial ℂ) (p : Fin 2 → ℂ) :
    eval p (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) q) = q.eval (p 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial k a => simp [Polynomial.aeval_monomial]

/-- The values of the polynomial at `(z, ε u)`. -/
theorem eval_poly (ε : ℂ) (A : Fin n → Polynomial ℂ) (z u : ℂ) :
    eval ![z, ε * u] (poly ε A) = ε ^ n * MonicRoots.eval (coeffs A z) u := by
  simp only [poly, map_add, map_pow, eval_X, map_sum, map_mul, eval_C, eval_aeval_X_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, MonicRoots.eval, coeffs, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by rw [mul_pow]) (Finset.sum_congr rfl fun l _ => ?_)
  have h : ε ^ n = ε ^ (n - (l : ℕ)) * ε ^ (l : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h, mul_pow]
  ring

/-- **Chain rule.** The derivative of a polynomial along a curve is its differential at the
velocity of the curve. -/
theorem hasDerivAt_eval (f : MvPolynomial (Fin 2) ℂ) {γ : ℝ → Fin 2 → ℂ} {v : Fin 2 → ℂ} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => eval (γ s) f) (differential f (γ t) v) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [differential] using hasDerivAt_const t a
  | add p q hp hq => simpa [differential, add_mul, Finset.sum_add_distrib] using! hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => eval (γ s) p * γ s j)
        (differential p (γ t) v * γ t j + eval (γ t) p * v j) t := hp.mul (hasDerivAt_pi.1 h j)
    simp only [map_mul, eval_X]
    refine hj.congr_deriv ?_
    fin_cases j <;> simp [differential, Fin.sum_univ_two] <;> ring

/-- The derivative in the second variable at `(z, ε u)`. -/
theorem mul_eval_pderiv_poly (ε : ℂ) (A : Fin n → Polynomial ℂ) (z u : ℂ) :
    ε * eval ![z, ε * u] (pderiv 1 (poly ε A)) =
      ε ^ n * MonicRoots.evalDeriv (coeffs A z) u := by
  have hγ : HasDerivAt (fun s : ℝ => ![z, ε * (u + s)]) ![0, ε] 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · simpa using hasDerivAt_const (0 : ℝ) z
    · simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add u).const_mul ε
  have h1 := hasDerivAt_eval (poly ε A) hγ
  simp only [eval_poly, Complex.ofReal_zero, add_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => ε ^ n * MonicRoots.eval (coeffs A z) (u + s))
      (ε ^ n * MonicRoots.evalDeriv (coeffs A z) u) 0 := by
    have h3 : HasDerivAt (fun w : ℂ => MonicRoots.eval (coeffs A z) (u + w))
        (MonicRoots.evalDeriv (coeffs A z) u) (0 : ℝ) := by
      simpa using (MonicRoots.hasDerivAt_eval (coeffs A z) (u + (0 : ℂ))).comp_const_add u 0
    exact h3.comp_ofReal.const_mul (ε ^ n)
  have h4 := h1.unique h2
  simpa [differential, Fin.sum_univ_two, mul_comm] using h4

/-- The polynomial is not a constant. -/
theorem poly_ne_C {ε : ℂ} (hε : ε ≠ 0) (hn : 0 < n) (A : Fin n → Polynomial ℂ) (c : ℂ) :
    poly ε A ≠ C c := by
  intro h
  obtain ⟨U, hU⟩ := MonicRoots.exists_isRoots (coeffs A 0)
  have hval : ∀ u, ε ^ n * MonicRoots.eval (coeffs A 0) u = c := fun u => by
    rw [← eval_poly, h, eval_C]
  have h0 : c = 0 := by rw [← hval (U ⟨0, hn⟩), hU.eval_apply, mul_zero]
  set R : ℝ := 1 + ∑ l, ‖coeffs A 0 l‖ with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : MonicRoots.eval (coeffs A 0) ((R + 1 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.1 ((hval _).trans h0)).resolve_left (pow_ne_zero _ hε)
  have h2 := MonicRoots.norm_le_of_eval_eq_zero h1
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  linarith

end Knot.RootLink
