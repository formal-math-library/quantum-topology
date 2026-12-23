/-
Tangent vectors of affine space along rational curves.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.TangentVector
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tangent vectors along rational curves

A tangent vector of affine space acts by the partial derivatives, so it kills the polynomials
vanishing on a rational curve through the point when it is the tangent of that curve.  Lines and
conics are such curves.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTangentAt.eq_sum_mul_pderiv`: tangent vectors of affine space.
* `GarsideBaxter.MooreTachikawa.sum_mul_pderiv_eq_zero_of_curve`: a polynomial vanishing along a
  rational curve has derivative zero along its tangent.
* `GarsideBaxter.MooreTachikawa.sum_mul_pderiv_eq_zero_of_line`: the case of a line.
* `GarsideBaxter.MooreTachikawa.sum_mul_pderiv_eq_zero_of_conic`: the case of a conic.
-/

open MvPolynomial

noncomputable section

namespace GarsideBaxter.MooreTachikawa

variable {σ : Type} [Fintype σ]

/-- A tangent vector of affine space differentiates along the values at the coordinates. -/
theorem IsTangentAt.eq_sum_mul_pderiv {χ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ}
    {v : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hv : IsTangentAt χ v) (f : MvPolynomial σ ℂ) :
    v f = ∑ u, v (X u) * χ (pderiv u f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h := hv.map_one_eq_zero
    rw [← mul_one (C r), ← smul_eq_C_mul, map_smul, h]
    simp
  | add f g hf hg =>
    rw [map_add, hf, hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_add]
  | mul_X f w hf =>
    rw [hv f (X w)]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu.symm])
        fun h ↦ absurd (Finset.mem_univ w) h]
      simp [mul_comm]
    · rw [hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- A polynomial vanishing along the rational curve `p / q` through `x` has derivative zero along
the tangent of the curve at `x`. -/
theorem sum_mul_pderiv_eq_zero_of_curve {x : σ → ℂ} (p : σ → Polynomial ℂ) (q : Polynomial ℂ)
    (hq : q.eval 0 = 1) (hp : ∀ u, (p u).eval 0 = x u) {f : MvPolynomial σ ℂ}
    (h : ∀ s, q.eval s ≠ 0 → eval (fun u ↦ (p u).eval s / q.eval s) f = 0) :
    ∑ u, ((p u).derivative.eval 0 - x u * q.derivative.eval 0) * eval x (pderiv u f) = 0 := by
  classical
  set y : σ → ℂ := fun u ↦ (p u).derivative.eval 0 - x u * q.derivative.eval 0
  set d : ℂ := q.derivative.eval 0
  have key : ∀ g : MvPolynomial σ ℂ, ∃ (U : Polynomial ℂ) (k : ℕ),
      (∀ s, q.eval s ≠ 0 → eval (fun u ↦ (p u).eval s / q.eval s) g * q.eval s ^ k = U.eval s) ∧
      U.eval 0 = eval x g ∧
      ∑ u, y u * eval x (pderiv u g) = U.derivative.eval 0 - k * d * eval x g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r => exact ⟨Polynomial.C r, 0, by simp, by simp, by simp⟩
    | add a b ha hb =>
      obtain ⟨U, k, h₁, h₂, h₃⟩ := ha
      obtain ⟨V, l, h₁', h₂', h₃'⟩ := hb
      refine ⟨U * q ^ l + V * q ^ k, k + l, fun s hs ↦ ?_, by simp [hq, h₂, h₂'], ?_⟩
      · simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
        rw [← h₁ s hs, ← h₁' s hs]
        ring
      · simp only [map_add, mul_add, Finset.sum_add_distrib, h₃, h₃', Polynomial.derivative_mul,
          Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, hq, one_pow, h₂, h₂', Nat.cast_add, d]
        ring
    | mul_X g w hg =>
      obtain ⟨U, k, h₁, h₂, h₃⟩ := hg
      refine ⟨U * p w, k + 1, fun s hs ↦ ?_, by simp [h₂, hp], ?_⟩
      · simp only [map_mul, eval_X, Polynomial.eval_mul]
        rw [← h₁ s hs]
        field_simp
        ring
      · have hX : ∑ u, y u * eval x (pderiv u (g * X w)) =
            x w * (∑ u, y u * eval x (pderiv u g)) + eval x g * y w := by
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [pderiv_X, hu.symm])
            fun h ↦ absurd (Finset.mem_univ w) h]
          simp only [pderiv_X_self, map_one, mul_one]
          rw [add_comm, mul_comm (y w)]
          congr 1
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hX, h₃]
        simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, h₂, hp,
          map_mul, eval_X, Nat.cast_add, Nat.cast_one, y, d]
        ring
  obtain ⟨U, k, h₁, h₂, h₃⟩ := key f
  have hq0 : q ≠ 0 := fun e ↦ by simp [e] at hq
  have hU : U = 0 := Polynomial.eq_zero_of_infinite_isRoot U
    (((Polynomial.finite_setOfPred_isRoot hq0).infinite_compl).mono fun s hs ↦ by
      simpa [h s hs] using (h₁ s hs).symm)
  have hf₀ : eval x f = 0 := by rw [← h₂, hU, Polynomial.eval_zero]
  rwa [hU, hf₀, Polynomial.derivative_zero, Polynomial.eval_zero, mul_zero, sub_zero] at h₃

/-- A polynomial vanishing on a line through `x` has derivative zero along it. -/
theorem sum_mul_pderiv_eq_zero_of_line {x y : σ → ℂ} {f : MvPolynomial σ ℂ}
    (h : ∀ s : ℂ, eval (x + s • y) f = 0) : ∑ u, y u * eval x (pderiv u f) = 0 := by
  have := sum_mul_pderiv_eq_zero_of_curve (x := x)
    (fun u ↦ Polynomial.C (x u) + Polynomial.C (y u) * Polynomial.X) 1 (by simp) (by simp)
    (f := f) fun s _ ↦ by
      convert h s using 3
      funext u
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (y u)]
  simpa using this

/-- A polynomial vanishing on a conic through `x` has derivative zero along its tangent. -/
theorem sum_mul_pderiv_eq_zero_of_conic {x y : σ → ℂ} {τ : ℂ} {f : MvPolynomial σ ℂ}
    (h : ∀ c s : ℂ, c ^ 2 = 1 + τ * s ^ 2 → eval (c • x + s • y) f = 0) :
    ∑ u, y u * eval x (pderiv u f) = 0 := by
  have := sum_mul_pderiv_eq_zero_of_curve (x := x)
    (fun u ↦ Polynomial.C (x u) * (1 + Polynomial.C τ * Polynomial.X ^ 2) +
      Polynomial.C (2 * y u) * Polynomial.X)
    (1 - Polynomial.C τ * Polynomial.X ^ 2) (by simp) (by simp) (f := f) fun t ht ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at ht
      convert h ((1 + τ * t ^ 2) / (1 - τ * t ^ 2)) (2 * t / (1 - τ * t ^ 2))
        (by field_simp; ring) using 3
      funext u
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  simpa [Polynomial.derivative_pow, mul_assoc, ← Finset.mul_sum] using this

end GarsideBaxter.MooreTachikawa
