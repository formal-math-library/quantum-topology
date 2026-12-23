import Canon.Lemmas.GaussSum.RootOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GaussBinomial

open Finset

/-- A product over `range (2N)` splits into the factors at even and odd indices. -/
theorem prod_range_two_mul {M : Type*} [CommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∏ k ∈ range (2 * N), f k = ∏ j ∈ range N, f (2 * j) * f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ, mul_assoc]

/-- For a primitive root of unity `ζ` of odd order `2N+1`, the product of `1 - ζ^k` over odd
`k < 2N` times the same product for `ζ⁻¹` equals the order `2N+1`. -/
theorem prod_one_sub_pow_odd_mul_inv {K : Type*} [Field K] {ζ : K} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 * N + 1)) :
    (∏ j ∈ range N, (1 - ζ ^ (2 * j + 1))) * (∏ j ∈ range N, (1 - (ζ⁻¹) ^ (2 * j + 1)))
      = 2 * N + 1 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero _)
  have h1 : ∏ j ∈ range N, (1 - (ζ⁻¹) ^ (2 * j + 1))
      = ∏ j ∈ range N, (1 - ζ ^ (2 * (N - 1 - j) + 2)) := by
    refine prod_congr rfl fun j hj => ?_
    have hj' : j < N := mem_range.mp hj
    congr 1
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show 2 * j + 1 + (2 * (N - 1 - j) + 2) = 2 * N + 1 by omega, hζ.pow_eq_one]
  rw [h1, prod_range_reflect (fun j => 1 - ζ ^ (2 * j + 2)) N, ← prod_mul_distrib]
  have h2 := prod_range_two_mul (fun k => 1 - ζ ^ (k + 1)) N
  have h3 := hζ.prod_one_sub_pow_eq_order
  rw [h2] at h3
  simpa [Nat.cast_mul] using h3

open Complex Real

/-- `1 - e^{2iθ} = 2 sin θ · (-i e^{iθ})`. -/
theorem one_sub_exp_two_mul (θ : ℝ) :
    1 - cexp (2 * θ * I) = 2 * Real.sin θ * (-I * cexp (θ * I)) := by
  have h1 : cexp (2 * θ * I) = cexp (θ * I) * cexp (θ * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : cexp (-(θ : ℂ) * I) * cexp (θ * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.ofReal_sin, Complex.sin, h1]
  linear_combination (I * I) * h2 + (1 - cexp (↑θ * I) * cexp (↑θ * I)) * Complex.I_mul_I


/-- The product `∏_{j<N} (1 - ζ^(2j+1))` for `ζ = e^{2πi/(2N+1)}`, written as a positive real
number times an explicit unit complex number. -/
theorem prod_one_sub_exp_eq (N : ℕ) :
    ∏ j ∈ range N, (1 - cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ (2 * j + 1))
      = ((∏ j ∈ range N, 2 * Real.sin (π * (2 * j + 1) / (2 * N + 1)) : ℝ) : ℂ)
        * ((-I) ^ N * cexp (π * I * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ))) := by
  have hr : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hr' : (2 * (N : ℂ) + 1) ≠ 0 := by
    have := hr
    push_cast at this
    exact this
  have key : ∀ j : ℕ, 1 - cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ (2 * j + 1)
      = ((2 * Real.sin (π * (2 * j + 1) / (2 * N + 1)) : ℝ) : ℂ)
        * (-I * cexp (π * I * (2 * j + 1 : ℕ) / (2 * N + 1 : ℕ))) := by
    intro j
    rw [← Complex.exp_nat_mul]
    have h := one_sub_exp_two_mul (π * (2 * j + 1) / (2 * N + 1))
    have e1 : ((2 * j + 1 : ℕ) : ℂ) * (2 * π * I / (2 * N + 1 : ℕ))
        = 2 * ((π * (2 * j + 1) / (2 * N + 1) : ℝ) : ℂ) * I := by
      push_cast; field_simp
    have e2 : (π : ℂ) * I * (2 * j + 1 : ℕ) / (2 * N + 1 : ℕ)
        = ((π * (2 * j + 1) / (2 * N + 1) : ℝ) : ℂ) * I := by
      push_cast; field_simp
    rw [e1, e2, h]
    push_cast
    ring
  rw [prod_congr rfl fun j _ => key j, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
    ← Complex.exp_sum]
  push_cast
  congr 3
  have hs : ∀ n : ℕ, ∑ j ∈ range n, (2 * (j : ℂ) + 1) = (n : ℂ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  calc ∑ x ∈ range N, (π : ℂ) * I * (2 * (x : ℂ) + 1) / (2 * (N : ℂ) + 1)
      = ∑ x ∈ range N, ((π : ℂ) * I / (2 * (N : ℂ) + 1)) * (2 * (x : ℂ) + 1) :=
        sum_congr rfl fun x _ => by ring
    _ = ((π : ℂ) * I / (2 * (N : ℂ) + 1)) * ∑ x ∈ range N, (2 * (x : ℂ) + 1) := by
        rw [Finset.mul_sum]
    _ = (π : ℂ) * I * (N : ℂ) ^ 2 / (2 * (N : ℂ) + 1) := by rw [hs N]; ring


/-- `∏_{j<N} 2 sin(π (2j+1)/(2N+1)) = √(2N+1)`. -/
theorem prod_two_sin_odd (N : ℕ) :
    ∏ j ∈ range N, 2 * Real.sin (π * (2 * j + 1) / (2 * N + 1)) = Real.sqrt (2 * N + 1) := by
  set ρ : ℝ := ∏ j ∈ range N, 2 * Real.sin (π * (2 * j + 1) / (2 * N + 1)) with hρ
  have hρpos : 0 < ρ := by
    refine prod_pos fun j hj => ?_
    have hj' : j < N := mem_range.mp hj
    have hN : (0 : ℝ) < 2 * N + 1 := by positivity
    have h1 : 0 < π * (2 * j + 1) / (2 * N + 1) := by positivity
    have h2 : π * (2 * j + 1) / (2 * N + 1) < π := by
      rw [div_lt_iff₀ hN]
      have : (2 * (j : ℝ) + 1) < 2 * N + 1 := by
        have : (j : ℝ) < N := by exact_mod_cast hj'
        linarith
      exact mul_lt_mul_of_pos_left this Real.pi_pos
    have := Real.sin_pos_of_pos_of_lt_pi h1 h2
    positivity
  set ζ : ℂ := cexp (2 * π * I / (2 * N + 1 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ (2 * N + 1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
  have hnorm : ‖ζ‖ = 1 := hζ.norm'_eq_one (Nat.succ_ne_zero _)
  have hP := prod_one_sub_exp_eq N
  rw [← hζdef, ← hρ] at hP
  have hP' : ∏ j ∈ range N, (1 - (ζ⁻¹) ^ (2 * j + 1))
      = (starRingEnd ℂ) (∏ j ∈ range N, (1 - ζ ^ (2 * j + 1))) := by
    rw [map_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, map_pow, Complex.inv_eq_conj hnorm]
  have hmul := prod_one_sub_pow_odd_mul_inv hζ
  rw [hP', hP] at hmul
  have hv : ‖(-I) ^ N * cexp (π * I * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ))‖ = 1 := by
    have e : (π : ℂ) * I * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ)
        = ((π * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, e,
      Complex.norm_exp_ofReal_mul_I]
  have hsq : ρ ^ 2 = 2 * N + 1 := by
    have h := congrArg norm hmul
    rw [norm_mul, Complex.norm_conj, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρpos] at h
    have h2 : ‖(2 * (N : ℂ) + 1)‖ = 2 * N + 1 := by
      have : (2 * (N : ℂ) + 1) = ((2 * N + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [h2] at h
    rw [sq]; exact h
  rw [← hsq, Real.sqrt_sq hρpos.le]

/-- Gauss's evaluation of the product for `ζ = e^{2πi/(2N+1)}`:
`∏_{j<N} (1 - ζ^(2j+1)) = √(2N+1) · (-i)^N · e^{πi N²/(2N+1)}`. -/
theorem prod_one_sub_exp (N : ℕ) :
    ∏ j ∈ range N, (1 - cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ (2 * j + 1))
      = (Real.sqrt (2 * N + 1) : ℂ)
        * ((-I) ^ N * cexp (π * I * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ))) := by
  rw [prod_one_sub_exp_eq, prod_two_sin_odd]

end GaussBinomial
