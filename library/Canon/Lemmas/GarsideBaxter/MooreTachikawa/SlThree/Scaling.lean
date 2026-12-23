/-
Derivatives along lines scaled onto a hypersurface.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lines scaled by cube roots

Let `d` be a polynomial with `d 0 = 1` and `d' 0 = 0`.  The points `c • (x + s • y)` with
`c ^ 3 * d s = 1` form a curve with tangent `y` at `x`.  A polynomial vanishing on it thus has
derivative zero along `y`: its part of each degree modulo three vanishes on the line, the degrees
corrected by powers of `d`.

## Main results

* `GarsideBaxter.MooreTachikawa.derivative_eval_line_eq_zero`: the derivative vanishes.
-/

noncomputable section

open Polynomial

namespace GarsideBaxter.MooreTachikawa

/-- A polynomial vanishing at the points `c • (x + s • y)` with `c ^ 3 * d s = 1` has derivative
zero along `y` at `x` when `d` is `1` to first order. -/
theorem derivative_eval_line_eq_zero {σ : Type} {x y : σ → ℂ} {d : ℂ[X]}
    (hd₀ : d.eval 0 = 1) (hd₁ : d.derivative.eval 0 = 0) {P : MvPolynomial σ ℂ}
    (h : ∀ c s : ℂ, c ^ 3 * d.eval s = 1 → MvPolynomial.eval (c • (x + s • y)) P = 0) :
    (MvPolynomial.aeval (fun u ↦ C (x u) + C (y u) * X) P).derivative.eval 0 = 0 := by
  classical
  let L : σ → ℂ[X] := fun u ↦ C (x u) + C (y u) * X
  let Q : (ℂ[X])[X] := MvPolynomial.aeval (fun u ↦ C (L u) * X) P
  let M := Q.natDegree + 1
  have hQ : ∀ c s : ℂ, ∑ n ∈ Finset.range M, (Q.coeff n).eval s * c ^ n =
      MvPolynomial.eval (c • (x + s • y)) P := fun c s ↦ by
    have key : ∀ p, eval₂ (evalRingHom s) c (MvPolynomial.aeval (fun u ↦ C (L u) * X) p) =
        MvPolynomial.eval (c • (x + s • y)) p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
      | mul_X p u hp =>
        simp only [map_mul, MvPolynomial.aeval_X, eval₂_mul, eval₂_C, eval₂_X, hp,
          MvPolynomial.eval_X, coe_evalRingHom]
        simp [L]
        left
        ring
    exact (eval₂_eq_sum_range (evalRingHom s) c).symm.trans (key P)
  have hline : MvPolynomial.aeval L P = ∑ n ∈ Finset.range M, Q.coeff n := by
    have key : ∀ p : MvPolynomial σ ℂ,
        (MvPolynomial.aeval (fun u ↦ C (L u) * X) p).eval 1 = MvPolynomial.aeval L p := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, eval_add, hp, hq]
      | mul_X p u hp =>
        simp only [map_mul, MvPolynomial.aeval_X, eval_mul, eval_C, eval_X, hp, mul_one]
    rw [← key P, eval_eq_sum_range]
    simp [M, Q]
  let E : ℂ[X] := ∑ n ∈ Finset.range M, d ^ (M - n / 3) * Q.coeff n
  have hd : d ≠ 0 := fun hd ↦ by simp [hd] at hd₀
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : ℂ[X]) (by
    rw [show (X ^ 2 + X + 1 : ℂ[X]).degree = 2 by compute_degree!]; norm_num)
  replace hζ : ζ ^ 2 + ζ + 1 = 0 := by simpa [IsRoot] using hζ
  have hE : E = 0 := by
    refine eq_zero_of_infinite_isRoot E
      ((finite_setOfPred_isRoot hd).infinite_compl.mono fun s hs ↦ ?_)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d.eval s)⁻¹ (n := 3) three_pos
    have hds : d.eval s ≠ 0 := hs
    have hc1 : c ^ 3 * d.eval s = 1 := by rw [hc, inv_mul_cancel₀ hds]
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc1
    let A : ℕ → ℂ := fun j ↦
      ∑ n ∈ (Finset.range M).filter (fun n ↦ n % 3 = j), (Q.coeff n).eval s * c ^ n
    have hw : ∀ w : ℂ, w ^ 3 = 1 → A 0 + w * A 1 + w ^ 2 * A 2 = 0 := fun w hw ↦ by
      have hs' := (hQ (w * c) s).trans (h (w * c) s (by rw [mul_pow, hw, one_mul, hc1]))
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ n % 3) (t := Finset.range 3)
        (fun n _ ↦ Finset.mem_range.2 (Nat.mod_lt n three_pos))] at hs'
      have hA : ∀ j, ∑ n ∈ (Finset.range M).filter (fun n ↦ n % 3 = j),
          (Q.coeff n).eval s * (w * c) ^ n = w ^ j * A j := fun j ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [mul_pow, pow_eq_pow_mod n hw, (Finset.mem_filter.1 hn).2]
        ring
      simp only [hA, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
        pow_one] at hs'
      exact hs'
    have h₁ := hw 1 (one_pow 3)
    have h₂ := hw ζ (by linear_combination (ζ - 1) * hζ)
    have h₃ := hw (ζ ^ 2) (by linear_combination (ζ ^ 3 + 1) * (ζ - 1) * hζ)
    have hA : ∀ j ∈ Finset.range 3, A j = 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      interval_cases j
      · linear_combination (h₁ + h₂ + h₃) / 3 - (A 1 + (ζ ^ 2 - ζ + 1) * A 2) / 3 * hζ
      · linear_combination (h₁ + ζ ^ 2 * h₂ + ζ * h₃) / 3 -
          ((A 0) + (2 * (ζ - 1)) * A 1 + (ζ ^ 3 - ζ + 1) * A 2) / 3 * hζ
      · linear_combination (h₁ + ζ * h₂ + ζ ^ 2 * h₃) / 3 -
          ((A 0) + (ζ ^ 2 - ζ + 1) * A 1 + (ζ ^ 4 - ζ ^ 3 + 2 * ζ - 2) * A 2) / 3 * hζ
    simp only [Set.mem_ofPred_eq, IsRoot.def, E, eval_finsetSum, eval_mul, eval_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n ↦ n % 3) (t := Finset.range 3)
      (fun n _ ↦ Finset.mem_range.2 (Nat.mod_lt n three_pos))]
    refine Finset.sum_eq_zero fun j hj ↦ (mul_eq_zero.1 (?_ : c ^ j * _ = 0)).resolve_left
      (pow_ne_zero j hc0)
    have := congrArg (d.eval s ^ M * ·) (hA j hj)
    simp only [A, Finset.mul_sum, mul_zero] at this ⊢
    refine Eq.trans (Finset.sum_congr rfl fun n hn ↦ ?_) this
    obtain ⟨hn, rfl⟩ := Finset.mem_filter.1 hn
    have hk : n / 3 ≤ M :=
      (Nat.div_le_self n 3).trans (Finset.mem_range.1 (Finset.mem_filter.1 hn).1).le
    have hcn : c ^ n = (c ^ 3) ^ (n / 3) * c ^ (n % 3) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hk1 : (c ^ 3) ^ (n / 3) * d.eval s ^ (n / 3) = 1 := by rw [← mul_pow, hc1, one_pow]
    rw [hcn, ← pow_sub_mul_pow (d.eval s) hk]
    linear_combination -(c ^ (n % 3) * d.eval s ^ (M - n / 3) * (Q.coeff n).eval s) * hk1
  have := congrArg (fun p : ℂ[X] ↦ p.derivative.eval 0) hE
  simp only [E, derivative_sum, derivative_mul, derivative_pow, eval_finsetSum, eval_add, eval_mul,
    eval_pow, eval_C, hd₀, hd₁, one_pow, mul_zero, zero_mul, one_mul, zero_add, derivative_zero,
    eval_zero] at this
  rw [show (fun u ↦ C (x u) + C (y u) * X) = L from rfl, hline, derivative_sum, eval_finsetSum]
  exact this

end GarsideBaxter.MooreTachikawa
