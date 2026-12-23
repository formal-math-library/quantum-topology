import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Triples of finite order with product one

For `a, b, c ≥ 2` some group has elements `g ≠ 1` and `h ≠ 1` with `g ^ a = 1`, `h ^ b = 1` and
`(h * g) ^ c = 1`: the triangle groups are not trivial. Two matrices of determinant one with
traces `2 cos (π / a)` and `2 cos (π / b)` can be chosen so that their product has trace
`2 cos (π / c)`, and a matrix with such a trace has a power equal to `-1`, which acts trivially by
conjugation.

* `Matrix.pow_eq_neg_one_of_trace_eq`: the power of a matrix of determinant one and given trace.
* `exists_triangle_triple`: the three elements.
-/

open Matrix Complex

/-- A matrix of determinant one and trace `ζ + ζ⁻¹`, where `ζ ^ n = -1` and `ζ ^ 2 ≠ 1`, has
`n`-th power `-1`. -/
theorem Matrix.pow_eq_neg_one_of_trace_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) {ζ : ℂ}
    {n : ℕ} (hn : ζ ^ n = -1) (hζ : ζ ^ 2 ≠ 1) (htr : A.trace = ζ + ζ⁻¹) : A ^ n = -1 := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rcases n with - | m <;> norm_num at hn
  have hsq : A * A = (ζ + ζ⁻¹) • A - 1 := by
    rw [← htr]
    rw [det_fin_two] at hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace] <;>
      first | ring1 | linear_combination hA | linear_combination -hA
  have key : ∀ m : ℕ, (ζ - ζ⁻¹) • A ^ m = (ζ ^ m - ζ⁻¹ ^ m) • A -
      (ζ ^ m * ζ⁻¹ - ζ⁻¹ ^ m * ζ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro m
    induction m with
    | zero => simp; module
    | succ m ih =>
      rw [pow_succ, ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hsq,
        pow_succ ζ, pow_succ ζ⁻¹]
      match_scalars <;> field_simp
      all_goals ring
  have hne : ζ - ζ⁻¹ ≠ 0 := fun h => hζ (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ h0)
  refine smul_right_injective _ hne ?_
  simp only [key, inv_pow, hn, smul_neg]
  rw [inv_neg, inv_one]
  module

/-- For `a, b, c ≥ 2` some group has elements `g ≠ 1` and `h ≠ 1` whose `a`-th and `b`-th powers
and the `c`-th power of whose product `h * g` are trivial. -/
theorem exists_triangle_triple {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ∃ (G : Type) (_ : Group G) (g h : G),
      g ^ a = 1 ∧ h ^ b = 1 ∧ (h * g) ^ c = 1 ∧ g ≠ 1 ∧ h ≠ 1 := by
  -- the roots of unity
  have root : ∀ n : ℕ, 2 ≤ n → ∃ ζ : ℂ, ζ ^ n = -1 ∧ ζ ^ 2 ≠ 1 := by
    intro n hn
    refine ⟨exp (Real.pi * I / n), ?_, fun h => ?_⟩
    · rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), exp_pi_mul_I]
    · rw [← exp_nat_mul, exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have h1 : (k : ℂ) * n = 1 := by
        have hπ : (Real.pi : ℂ) * I ≠ 0 :=
          mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp at hk
        linear_combination -hk / 2
      have h2 : k * (n : ℤ) = 1 := by exact_mod_cast h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
  obtain ⟨x, hxn, hx⟩ := root a ha
  obtain ⟨y, hyn, hy⟩ := root b hb
  obtain ⟨z, hzn, hz⟩ := root c hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases a with - | m <;> norm_num at hxn
  have hd : x - x⁻¹ ≠ 0 := fun h => hx (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ hx0)
  -- the matrices
  obtain ⟨p, s, hps, hps'⟩ : ∃ p s : ℂ, p + s = y + y⁻¹ ∧ p * x + s * x⁻¹ = z + z⁻¹ :=
    ⟨(z + z⁻¹ - x⁻¹ * (y + y⁻¹)) / (x - x⁻¹), (x * (y + y⁻¹) - (z + z⁻¹)) / (x - x⁻¹),
      by rw [← add_div, div_eq_iff hd]; ring, by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring⟩
  let X : SpecialLinearGroup (Fin 2) ℂ := ⟨!![x, 0; 0, x⁻¹], by
    rw [det_fin_two_of]; field_simp; ring⟩
  let Y : SpecialLinearGroup (Fin 2) ℂ := ⟨!![p, 1; p * s - 1, s], by
    rw [det_fin_two_of]; ring⟩
  -- an element with matrix `-1` acts trivially by conjugation
  have hcentral : ∀ Z : SpecialLinearGroup (Fin 2) ℂ,
      (Z : Matrix (Fin 2) (Fin 2) ℂ) = -1 → MulAut.conj Z = 1 := by
    intro Z hZ
    refine MulEquiv.ext fun W => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hZ, neg_one_mul, mul_neg_one]
  refine ⟨MulAut (SpecialLinearGroup (Fin 2) ℂ), inferInstance, MulAut.conj X, MulAut.conj Y,
    ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [← map_pow]
    refine hcentral _ ?_
    rw [SpecialLinearGroup.coe_pow]
    exact pow_eq_neg_one_of_trace_eq _ X.2 hxn hx (by simp [X, trace_fin_two])
  · rw [← map_pow]
    refine hcentral _ ?_
    rw [SpecialLinearGroup.coe_pow]
    exact pow_eq_neg_one_of_trace_eq _ Y.2 hyn hy (by simp [Y, trace_fin_two, hps])
  · rw [← map_mul, ← map_pow]
    refine hcentral _ ?_
    rw [SpecialLinearGroup.coe_pow]
    refine pow_eq_neg_one_of_trace_eq _ (Y * X).2 hzn hz ?_
    rw [SpecialLinearGroup.coe_mul]
    simp [X, Y, trace_fin_two, hps']
  · have h1 := congrArg (fun W : SpecialLinearGroup (Fin 2) ℂ => (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h Y) : X * Y = Y * X)
    simp only [SpecialLinearGroup.coe_mul] at h1
    simp [X, Y] at h1
    exact hd (sub_eq_zero.2 h1)
  · have h1 := congrArg (fun W : SpecialLinearGroup (Fin 2) ℂ => (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h X) : Y * X = X * Y)
    simp only [SpecialLinearGroup.coe_mul] at h1
    simp [X, Y] at h1
    exact hd (sub_eq_zero.2 h1.symm)
