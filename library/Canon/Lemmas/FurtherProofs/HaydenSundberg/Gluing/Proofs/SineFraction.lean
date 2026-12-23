import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sines of rational multiples of `π`

The Taylor polynomial of the sine at a rational number is a quotient of whole numbers, which the
kernel computes exactly.  With twenty digits of `π` this gives the sine of a rational multiple of
`π` to fifteen digits.

## Main definitions

* `FurtherProofs.HaydenSundberg.sineFraction`: numerator and denominator, passed on.

## Main results

* `FurtherProofs.HaydenSundberg.abs_sin_sub_sum_le`: what they are good for.
-/

open Finset Real
open VolumeConjecture.Expansion.TableKernel (force force_eq)

namespace FurtherProofs.HaydenSundberg

/-- The odd terms of the exponential series at an imaginary number give the series of the sine. -/
theorem im_sum_exp (x : ℝ) (k : ℕ) :
    (∑ m ∈ range (2 * k), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      ∑ i ∈ range k, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      Complex.add_im, Complex.add_im, ih]
    have h0 : ((x : ℂ) * Complex.I) ^ (2 * k) = (((-1) ^ k * x ^ (2 * k) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    have h1 : ((x : ℂ) * Complex.I) ^ (2 * k + 1) =
        (((-1) ^ k * x ^ (2 * k + 1) : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, h0]
      push_cast
      ring
    rw [h0, h1, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, mul_div_right_comm,
      ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.I_im]
    ring

/-- The Taylor polynomial of the sine of degree `21` up to `8 / 5`. -/
theorem abs_sin_sub_sum_le {x : ℝ} (h : |x| ≤ 8 / 5) :
    |sin x - ∑ i ∈ range 11, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial| ≤
      1 / 10 ^ 16 := by
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have hb := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 22) (by
    rw [hn]
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    norm_num)
  have him := (Complex.abs_im_le_norm _).trans hb
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, im_sum_exp x 11, hn] at him
  refine him.trans ?_
  have hp : |x| ^ 22 ≤ (8 / 5) ^ 22 := pow_le_pow_left₀ (abs_nonneg x) h 22
  have hf : (Nat.factorial 22 : ℝ) = 1124000727777607680000 := by
    norm_num [Nat.factorial]
  rw [hf]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by norm_num))
    (by norm_num)).trans ?_
  norm_num

/-- Pass on numerator and denominator of the Taylor polynomial of `sin x / x`, from the inner
terms to the outer ones, where `a` and `d` are the numerator and the denominator of `x ^ 2`. -/
def sineLoop {α : Type*} (a d : ℕ) (f : ℕ → ℕ → α) : ℕ → ℕ → ℕ → α
  | 0, u, v => f u v
  | k + 1, u, v => force (d * ((2 * k + 2) * (2 * k + 3)) * v) fun v' =>
      force (v' - a * u) fun u' => sineLoop a d f k u' v'

/-- The numbers that are passed on. -/
theorem exists_sineLoop_eq {α : Type*} {a d : ℕ} (f : ℕ → ℕ → α) (hd : 0 < d) (had : a ≤ 6 * d)
    (k : ℕ) : ∀ {m u v : ℕ}, 0 < v → u ≤ v →
      (u : ℝ) / v = ∑ i ∈ range (m + 1), (-1) ^ i * ((a : ℝ) / d) ^ i *
        ((2 * k + 1).factorial / (2 * k + 1 + 2 * i).factorial) →
      ∃ u' v', sineLoop a d f k u v = f u' v' ∧ 0 < v' ∧
        (u' : ℝ) / v' = ∑ i ∈ range (m + k + 1), (-1) ^ i * ((a : ℝ) / d) ^ i /
          (2 * i + 1).factorial := by
  induction k with
  | zero =>
    intro m u v hv _ h
    refine ⟨u, v, rfl, hv, h.trans (sum_congr rfl fun i _ => ?_)⟩
    rw [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, mul_one_div, add_comm 1]
  | succ k ih =>
    intro m u v hv huv h
    set v' := d * ((2 * k + 2) * (2 * k + 3)) * v with hv'
    have hle : a * u ≤ v' :=
      calc a * u ≤ 6 * d * v := Nat.mul_le_mul had huv
        _ = d * 6 * v := by ring
        _ ≤ v' := by
          rw [hv']
          gcongr
          nlinarith
    have hpos : 0 < v' := by positivity
    obtain ⟨u'', v'', he, hv'', hq⟩ := ih (m := m + 1) (u := v' - a * u) (v := v') hpos
      (Nat.sub_le _ _) (by
        have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        have hk2 : (2 * k + 2 : ℝ) ≠ 0 := by positivity
        have hk3 : (2 * k + 3 : ℝ) ≠ 0 := by positivity
        have e : ((v' - a * u : ℕ) : ℝ) / v' =
            1 - (a : ℝ) / d / ((2 * k + 2) * (2 * k + 3)) * (u / v) := by
          rw [Nat.cast_sub hle, hv']
          push_cast
          field_simp
        rw [e, h, sum_range_succ' _ (m + 1), mul_sum]
        have hf : (2 * (k + 1) + 1).factorial =
            (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := rfl
        have h0 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
        simp only [pow_zero, mul_zero, add_zero, div_self h0, one_mul]
        rw [sub_eq_add_neg, ← sum_neg_distrib, add_comm]
        refine congrArg (· + 1) (sum_congr rfl fun i _ => ?_)
        rw [hf, show 2 * (k + 1) + 1 + 2 * i = 2 * k + 1 + 2 * (i + 1) by ring]
        push_cast
        generalize (a : ℝ) / d = y
        field_simp
        ring)
    refine ⟨u'', v'', ?_, hv'', ?_⟩
    · rw [sineLoop, force_eq, force_eq]
      exact he
    · rw [hq, show m + 1 + k + 1 = m + (k + 1) + 1 by ring]

/-- Pass on numerator and denominator of an approximation of the sine of `π * A / N`. -/
def sineFraction {α : Type*} (A N : ℕ) (f : ℕ → ℕ → α) : α :=
  force (min A (N - A) * 314159265358979323846) fun a => force (N * 10 ^ 20) fun d =>
    force (a * a) fun a' => force (d * d) fun d' =>
      sineLoop a' d' (fun u v => f (a * u) (d * v)) 10 1 1

/-- **The approximation is good to fifteen digits.** -/
theorem exists_sineFraction_eq {α : Type*} {A N : ℕ} (f : ℕ → ℕ → α) (hN : 0 < N) (hA : A ≤ N) :
    ∃ u v, sineFraction A N f = f u v ∧ 0 < v ∧
      |sin (π * (A / N)) - (u : ℝ) / v| ≤ 1 / 10 ^ 15 := by
  obtain ⟨b, hb⟩ : ∃ b, b = min A (N - A) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = b * 314159265358979323846 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = N * 10 ^ 20 := ⟨_, rfl⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : 0 < d := by rw [hd]; positivity
  have hbN : 2 * b ≤ N := by omega
  have hbN' : (b : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    have : (2 * b : ℝ) ≤ N := by exact_mod_cast hbN
    linarith
  have hx : (a : ℝ) / d = b / N * 3.14159265358979323846 := by
    rw [ha, hd]
    push_cast
    field_simp
    ring
  have hb0 : (0 : ℝ) ≤ b / N := by positivity
  have hx0 : (0 : ℝ) ≤ a / d := by positivity
  have hx1 : (a : ℝ) / d ≤ 8 / 5 := by
    rw [hx]
    linarith
  have hsin : sin (π * (A / N)) = sin (π * (b / N)) := by
    rcases le_total A (N - A) with h | h
    · rw [hb, min_eq_left h]
    · rw [hb, min_eq_right h, Nat.cast_sub hA, sub_div, div_self hN'.ne', mul_sub, mul_one,
        sin_pi_sub]
  have had : a * a ≤ 6 * (d * d) := by
    have h1 : (a : ℝ) ≤ 8 / 5 * d := by
      rwa [div_le_iff₀ (by exact_mod_cast hd0)] at hx1
    have h2 : (a * a : ℝ) ≤ 6 * (d * d) := by
      have ha0 : (0 : ℝ) ≤ a := by positivity
      nlinarith
    exact_mod_cast h2
  obtain ⟨u, v, he, hv, hq⟩ := exists_sineLoop_eq (fun u v => f (a * u) (d * v))
    (mul_pos hd0 hd0) had 10 (m := 0) (u := 1) (v := 1) one_pos le_rfl (by
      simp only [zero_add, sum_range_one, mul_zero, add_zero, pow_zero, Nat.cast_one, one_mul]
      rw [div_self one_ne_zero, div_self (by positivity)])
  refine ⟨a * u, d * v, ?_, mul_pos hd0 hv, ?_⟩
  · rw [sineFraction, force_eq, force_eq, force_eq, force_eq, ← hb, ← ha, ← hd]
    exact he
  have hP : ((a * u : ℕ) : ℝ) / (d * v : ℕ) =
      ∑ i ∈ range 11, (-1) ^ i * ((a : ℝ) / d) ^ (2 * i + 1) / (2 * i + 1).factorial := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, hq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ← pow_two, ← pow_mul, pow_succ]
    ring
  have h1 := abs_sin_sub_sum_le (x := (a : ℝ) / d) (by rwa [abs_of_nonneg hx0])
  have h2 : |sin (π * (b / N)) - sin ((a : ℝ) / d)| ≤ 1 / 10 ^ 16 := by
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [hx, show π * ((b : ℝ) / N) - b / N * 3.14159265358979323846 =
      b / N * (π - 3.14159265358979323846) by ring, abs_of_nonneg
        (mul_nonneg hb0 (by linarith [pi_gt_d20]))]
    nlinarith [pi_lt_d20, pi_gt_d20]
  rw [hsin, hP]
  refine (abs_sub_le _ (sin ((a : ℝ) / d)) _).trans ((add_le_add h2 h1).trans ?_)
  norm_num

end FurtherProofs.HaydenSundberg
