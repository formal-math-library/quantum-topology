/-
The quadratic Gauss sum over a period of the integers or of the half-integers.
-/
import Canon.Lemmas.GaussSum.ChirpSumValue

/-!
# Gauss sums over a translated period

For `l > 0` and `t ≡ l` mod `2` the function `exp (∓πi x² / l)` has the period `l` on `ℤ + t / 2`,
and its sum over a period is `√l exp (∓πi / 4)`.

## Main results

* `FurtherTheory.UnitaryPlumbing.sum_cexp_half_sq`
-/

noncomputable section

open Finset
open scoped Real

namespace FurtherTheory.UnitaryPlumbing

/-- The sum of a periodic function over any period. -/
theorem sum_range_add_int_of_periodic {M : Type*} [AddCommGroup M] {l : ℕ} {g : ℤ → M}
    (hg : ∀ y, g (y + l) = g y) (t : ℤ) :
    ∑ u ∈ range l, g (t + u) = ∑ u ∈ range l, g u := by
  have hstep : ∀ t, ∑ u ∈ range l, g (t + 1 + u) = ∑ u ∈ range l, g (t + u) := fun t => by
    have h₁ := sum_range_succ' (fun u : ℕ => g (t + u)) l
    have h₂ := sum_range_succ (fun u : ℕ => g (t + u)) l
    rw [h₂, hg, Nat.cast_zero, add_zero, add_left_inj] at h₁
    rw [h₁]
    refine sum_congr rfl fun u _ => congrArg g ?_
    push_cast
    ring
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    rw [← ih, ← hstep]
    refine sum_congr rfl fun u _ => congrArg g ?_
    ring

/-- The Gauss sum `∑ exp (-πi x² / l) = √l exp (-πi / 4)` over a period of `ℤ + t / 2`, `t ≡ l`
mod `2`. -/
theorem sum_cexp_half_sq {l : ℕ} (hl : 0 < l) {t : ℤ} (ht : Even (t + l)) :
    ∑ u ∈ range l, Complex.exp (-(π * Complex.I * ((u : ℂ) + (t : ℂ) / 2) ^ 2 / l)) =
      (Real.sqrt l : ℂ) * Complex.exp (-(π * Complex.I / 4)) := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  set f : ℤ → ℂ := GaussSum.chirp (4 * l) with hf
  have hfper : ∀ y k, f (y + k * ((4 * l : ℕ) : ℤ)) = f y := fun y k =>
    GaussSum.chirp_add_int_mul ⟨2 * l, by ring⟩ y k
  have hsq : ∀ y m : ℤ, y + l = m → f (y + 2 * l) = (-1) ^ m * f y := fun y m hm => by
    have hm' : (y : ℂ) + l = m := by exact_mod_cast hm
    rw [hf, GaussSum.chirp, GaussSum.chirp,
      show (-1 : ℂ) ^ m = Complex.exp ((m : ℂ) * (π * Complex.I)) by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I],
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    push_cast
    field_simp
    linear_combination (-(4 * (l : ℂ))) * hm'
  have hsplit : ∀ r : ℤ, ∑ u ∈ range (2 * l), f (2 * u + r) =
      ∑ u ∈ range l, (f (2 * u + r) + f (2 * u + r + 2 * l)) := fun r => by
    rw [two_mul l, sum_range_add, sum_add_distrib]
    refine congrArg₂ _ rfl (sum_congr rfl fun u _ => congrArg f ?_)
    push_cast
    ring
  have heven : ∑ u ∈ range (2 * l), f (2 * u + t) = 2 * ∑ u ∈ range l, f (2 * u + t) := by
    rw [hsplit, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨m, hm⟩ := ht
    rw [hsq _ (2 * (u + m)) (by linear_combination hm), Even.neg_one_zpow ⟨u + m, by ring⟩]
    ring
  have hodd : ∑ u ∈ range (2 * l), f (2 * u + (t + 1)) = 0 := by
    rw [hsplit]
    refine sum_eq_zero fun u _ => ?_
    obtain ⟨m, hm⟩ := ht
    rw [hsq _ (2 * (u + m) + 1) (by linear_combination hm), Odd.neg_one_zpow ⟨u + m, by ring⟩]
    ring
  have hshift : ∀ r m : ℤ, ∑ u ∈ range (2 * l), f (2 * u + (r + 2 * m)) =
      ∑ u ∈ range (2 * l), f (2 * u + r) := fun r m => by
    rw [← sum_range_add_int_of_periodic (l := 2 * l) (g := fun y => f (2 * y + r)) (fun y => by
      show f _ = f _
      rw [← hfper (2 * y + r) 1]
      congr 1
      push_cast
      ring) m]
    exact sum_congr rfl fun u _ => congrArg f (by ring)
  have htotal : GaussSum.chirpSum (4 * l) =
      ∑ u ∈ range (2 * l), f (2 * u + t) + ∑ u ∈ range (2 * l), f (2 * u + (t + 1)) := by
    have h : GaussSum.chirpSum (4 * l) = ∑ u ∈ range (2 * l), (f (2 * u) + f (2 * u + 1)) := by
      rw [GaussSum.chirpSum, ← hf]
      have : ∀ n : ℕ, ∑ y ∈ range (2 * n), f y = ∑ u ∈ range n, (f (2 * u) + f (2 * u + 1)) :=
        fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]
          push_cast
          rfl
      rw [← this, ← mul_assoc, show 2 * 2 = 4 from rfl]
    rw [h, sum_add_distrib]
    rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
    · have h₀ := hshift 0 m
      have h₁ := hshift 1 m
      simp only [zero_add, add_zero] at h₀
      rw [h₀, ← h₁]
      exact congrArg₂ _ rfl (sum_congr rfl fun u _ => congrArg f (by ring))
    · have h₀ := hshift 0 (m + 1)
      have h₁ := hshift 1 m
      simp only [zero_add, add_zero] at h₀
      rw [← h₀, ← h₁, add_comm]
      exact congrArg₂ _ (sum_congr rfl fun u _ => congrArg f (by ring))
        (sum_congr rfl fun u _ => congrArg f (by ring))
  rw [hodd, add_zero, heven, GaussSum.chirpSum_eq_sqrt_mul ⟨2 * l, by ring⟩ (by omega)] at htotal
  have hsqrt : Real.sqrt ((4 * l : ℕ) : ℝ) = 2 * Real.sqrt l := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at htotal
  push_cast at htotal
  have hterm : ∀ u : ℕ, Complex.exp (-(π * Complex.I * ((u : ℂ) + (t : ℂ) / 2) ^ 2 / l)) =
      f (2 * u + t) := fun u => by
    rw [hf, GaussSum.chirp]
    congr 1
    push_cast
    field_simp
    ring
  rw [sum_congr rfl fun u _ => hterm u]
  linear_combination -(1 / 2 : ℂ) * htotal

/-- The Gauss sums `∑ exp (εiπ x² / l) = √l exp (εiπ / 4)`, `ε = ±1`, over a period of
`ℤ + t / 2`, `t ≡ l` mod `2`. -/
theorem sum_cexp_sign_half_sq {l : ℕ} (hl : 0 < l) {t ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ht : Even (t + l)) :
    ∑ u ∈ range l, Complex.exp (ε * π * Complex.I * ((u : ℂ) + (t : ℂ) / 2) ^ 2 / l) =
      (Real.sqrt l : ℂ) * Complex.exp (ε * π * Complex.I / 4) := by
  have h := sum_cexp_half_sq hl ht
  rcases hε with rfl | rfl
  · have h' := congrArg (starRingEnd ℂ) h
    rw [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at h'
    simp only [← Complex.exp_conj, map_neg, map_div₀, map_mul, map_pow, map_add, Complex.conj_I,
      Complex.conj_ofReal, map_natCast, map_intCast, map_ofNat] at h'
    convert h' using 3
    all_goals push_cast
    all_goals ring_nf
  · convert h using 3
    all_goals push_cast
    all_goals ring_nf

end FurtherTheory.UnitaryPlumbing

end
