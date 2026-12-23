import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# A solution of the Kubert relations

The series `∑ sin (2 π m x) / m ^ 2` is odd, it has period one, and its value at `n x` is `n` times
the sum of its values at the points `x + j / n`. The same holds for its values at `v x`, where `v`
is prime to `n`. Summed against an odd Dirichlet character, the values do not all vanish, as their
Fourier transform is the value at two of an `L`-function.

See more: Milnor, *On polylogarithms, Hurwitz zeta functions, and the Kubert identities*.

## Main results

* `Hyperbolic.KubertRelations.sinZeta_two_mul`: the multiplication formula.
* `Hyperbolic.KubertRelations.exists_sum_char_mul_sinZeta_ne_zero`: the values summed against an odd
  character do not all vanish.
-/

open Finset HurwitzZeta Complex

namespace Hyperbolic.KubertRelations

/-- The sum of the `m`-th powers of the numbers `e(v * j / n)`, for `v` prime to `n`. -/
theorem sum_exp_eq_ite {n : ℕ} (hn : n ≠ 0) {v : ℤ} (hv : IsCoprime v n) (m : ℕ) :
    ∑ j ∈ range n, cexp (2 * Real.pi * I * (v * (j / n) : ℝ) * m) =
      if n ∣ m then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : ∀ j : ℕ, cexp (2 * Real.pi * I * (v * (j / n) : ℝ) * m) =
      cexp (2 * Real.pi * I * (v * m / n)) ^ j := fun j => by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hpow]
  have hone : cexp (2 * Real.pi * I * (v * m / n)) = 1 ↔ n ∣ m := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h : (v * m : ℂ) = k * n := by
        have := mul_right_cancel₀ Complex.two_pi_I_ne_zero ((mul_comm _ _).trans hk)
        rwa [div_eq_iff hn'] at this
      have h' : v * m = k * n := by exact_mod_cast h
      exact Int.natCast_dvd_natCast.1 (hv.symm.dvd_of_dvd_mul_left ⟨k, by rw [h', mul_comm]⟩)
    · rintro ⟨k, rfl⟩
      refine ⟨v * k, ?_⟩
      push_cast
      field_simp
  split_ifs with h
  · simp [hone.2 h]
  · have hw : cexp (2 * Real.pi * I * (v * m / n)) ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      exact Complex.exp_eq_one_iff.2 ⟨v * m, by push_cast; field_simp⟩
    have := mul_geom_sum (cexp (2 * Real.pi * I * (v * m / n))) n
    rw [hw, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (mt hone.1 h))

/-- **The multiplication formula**: `n` times the sum of the values of `∑ e(m x) / m ^ 2` at the
points `v * (x + j / n)` is its value at `v * n * x`, for `v` prime to `n`. -/
theorem expZeta_two_mul {n : ℕ} (hn : n ≠ 0) {v : ℤ} (hv : IsCoprime v n) (x : ℝ) :
    expZeta ((v * (n * x) : ℝ) : UnitAddCircle) 2 =
      n * ∑ j ∈ range n, expZeta ((v * (x + j / n) : ℝ) : UnitAddCircle) 2 := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h₁ := (hasSum_sum fun j (_ : j ∈ range n) =>
    hasSum_expZeta_of_one_lt_re (v * (x + j / n)) h2).mul_left (n : ℂ)
  refine HasSum.unique (hasSum_expZeta_of_one_lt_re (v * (n * x)) h2) ?_
  have hinj : Function.Injective fun m : ℕ => n * m := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h
  have hterm : ∀ m : ℕ, (n : ℂ) * ∑ j ∈ range n,
      cexp (2 * Real.pi * I * (v * (x + j / n) : ℝ) * m) / (m : ℂ) ^ (2 : ℂ) =
      n * (cexp (2 * Real.pi * I * (v * x : ℝ) * m) / (m : ℂ) ^ (2 : ℂ) *
        if n ∣ m then (n : ℂ) else 0) := fun m => by
    rw [← sum_exp_eq_ite hn hv]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [← hinj.hasSum_iff fun m hm => by
    rw [hterm, if_neg fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩, mul_zero, mul_zero]] at h₁
  refine h₁.congr_fun fun m => ?_
  rw [Function.comp_apply, hterm, if_pos (dvd_mul_right n m), Complex.cpow_ofNat,
    Complex.cpow_ofNat]
  push_cast
  rw [mul_pow]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  field_simp

/-- The multiplication formula of the odd part `∑ sin (2 π m x) / m ^ 2`. -/
theorem sinZeta_two_mul_natCast {n : ℕ} (hn : n ≠ 0) {v : ℤ} (hv : IsCoprime v n) (x : ℝ) :
    sinZeta ((v * (n * x) : ℝ) : UnitAddCircle) 2 =
      n * ∑ j ∈ range n, sinZeta ((v * (x + j / n) : ℝ) : UnitAddCircle) 2 := by
  have h := expZeta_two_mul hn hv.neg_left x
  simp only [Int.cast_neg, neg_mul, AddCircle.coe_neg] at h
  simp only [sinZeta_eq]
  rw [h, expZeta_two_mul hn hv, ← sum_div, sum_sub_distrib]
  ring

/-- The multiplication formula of the odd part for a factor of either sign. -/
theorem sinZeta_two_mul {n : ℤ} (hn : n ≠ 0) {v : ℤ} (hv : IsCoprime v n) (x : ℝ) :
    sinZeta ((v * (n * x) : ℝ) : UnitAddCircle) 2 =
      n * ∑ j ∈ range n.natAbs, sinZeta ((v * (x + j / n) : ℝ) : UnitAddCircle) 2 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using sinZeta_two_mul_natCast (by simpa using hn) hv x
  · have h := sinZeta_two_mul_natCast (by simpa using hn) (IsCoprime.neg_right_iff _ _ |>.1 hv) (-x)
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have e : ∀ j : ℕ, ((v * (-x + j / m) : ℝ) : UnitAddCircle) =
        -((v * (x + j / (-(m : ℤ) : ℤ)) : ℝ) : UnitAddCircle) := fun j => by
      rw [← AddCircle.coe_neg]
      congr 1
      push_cast
      ring
    simp only [e, sinZeta_neg, sum_neg_distrib] at h
    rw [show (v * ((-(m : ℤ) : ℤ) * x) : ℝ) = v * (m * -x) by push_cast; ring, h]
    push_cast
    ring

section Character

open ZMod

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The sum over the units against an odd character may be taken with the full exponential
series. -/
theorem sum_char_mul_sinZeta (hχ : χ (-1) = -1) (a : ZMod N) :
    ∑ u, χ u * sinZeta (toAddCircle (u * a)) 2 =
      I⁻¹ * ∑ u, χ u * expZeta (toAddCircle (u * a)) 2 := by
  have h : ∑ u, χ u * expZeta (-toAddCircle (u * a)) 2 =
      -∑ u, χ u * expZeta (toAddCircle (u * a)) 2 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)), ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    have hu : χ (-u) = -χ u := by rw [← neg_one_mul, map_mul, hχ, neg_one_mul]
    rw [Equiv.neg_apply, neg_mul, map_neg (toAddCircle (N := N)), neg_neg, hu, neg_mul]
  simp only [sinZeta_eq, mul_div_assoc', ← sum_div, mul_sub, sum_sub_distrib]
  rw [h]
  field_simp
  ring

/-- **The values of the odd series against an odd character do not all vanish.** -/
theorem exists_sum_char_mul_sinZeta_ne_zero (hχ : χ (-1) = -1) :
    ∃ a : ZMod N, ∑ u, χ u * sinZeta (toAddCircle (u * a)) 2 ≠ 0 := by
  by_contra! h
  have h2 : (2 : ℂ) ≠ 1 := by norm_num
  have h' : ∀ a : ZMod N, ∑ u, χ u * expZeta (toAddCircle (u * a)) 2 = 0 := fun a => by
    have := h a
    rw [sum_char_mul_sinZeta hχ] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero I_ne_zero)
  have hL : (χ⁻¹).LFunction 2 = 0 := by
    have e : ∀ k : ZMod N, ∑ a : ZMod N, stdAddChar (-a) * ∑ u, χ u * stdAddChar (u * a * k) =
        N * χ⁻¹ k := by
      intro k
      simp only [mul_sum]
      rw [sum_comm]
      have h₁ : ∀ u : ZMod N, ∑ a : ZMod N, stdAddChar (-a) * (χ u * stdAddChar (u * a * k)) =
          if u * k = 1 then N * χ u else 0 := fun u => by
        have h₂ : ∀ a : ZMod N, stdAddChar (-a) * (χ u * stdAddChar (u * a * k)) =
            χ u * stdAddChar (a * (u * k - 1)) := fun a => by
          rw [mul_left_comm, ← AddChar.map_add_eq_mul]
          congr 2
          ring
        simp only [h₂]
        rw [← mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar N), ZMod.card]
        simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_comm (χ u), ite_mul, zero_mul]
      simp only [h₁]
      by_cases hk : IsUnit k
      · obtain ⟨w, rfl⟩ := hk
        rw [sum_eq_single_of_mem (↑w⁻¹ : ZMod N) (mem_univ _) fun u _ hu => if_neg fun h => hu ?_,
          if_pos (Units.inv_mul w), MulChar.inv_apply, Ring.inverse_unit]
        exact Units.eq_inv_of_mul_eq_one_right h
      · rw [MulChar.map_nonunit _ hk, mul_zero]
        exact sum_eq_zero fun u _ => if_neg fun h => hk (IsUnit.of_mul_eq_one_right _ h)
    have := calc
      (N : ℂ) * (χ⁻¹).LFunction 2 = ∑ a : ZMod N, stdAddChar (-a) *
          ∑ u, χ u * expZeta (toAddCircle (u * a)) 2 := by
        simp only [← LFunction_stdAddChar_eq_expZeta _ _ (Or.inr h2), DirichletCharacter.LFunction,
          LFunction]
        rw [mul_left_comm, mul_sum]
        simp only [← mul_assoc, ← e, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
        ring
      _ = 0 := by simp [h']
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne N))
  have h2' : 1 < (2 : ℂ).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries _ h2',
    ← DirichletCharacter.LSeries_eulerProduct_exp_log _ h2'] at hL
  exact Complex.exp_ne_zero _ hL

end Character

end Hyperbolic.KubertRelations
