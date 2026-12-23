/-
The contribution of an exceptional fibre to the spectral flow modulo four.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.ModEq

/-!
# The arithmetic of the spectral flow at an exceptional fibre

At an exceptional fibre of multiplicity `a` the spectral flow of a chain of slides is an alternating
sum of values of `x ↦ ⌊x / a⌋ + ⌈x / a⌉` at multiples of `b`. Modulo four it depends on
`v = 2 u + m` only through two floors, and their parity is the sign of a product of two sines.

* `Gauge.SeifertFlow.sum_floorCeil_sub_modEq`: the contribution modulo four.
* `Gauge.SeifertFlow.neg_I_zpow_mul_abs_sin`: the fourth root of unity of the contribution times
  the absolute value of the sines is, up to `-i (-1)^m`, their product.
-/

open Finset

namespace Gauge.SeifertFlow

/-- The sum of the floor and the ceiling of `x / a`. -/
def floorCeil (a x : ℤ) : ℤ :=
  x / a - -x / a

/-- The sum of floor and ceiling is odd. -/
@[simp]
theorem floorCeil_neg (a x : ℤ) : floorCeil a (-x) = -floorCeil a x := by
  simp [floorCeil]

/-- The sum of floor and ceiling at a multiple of `a`. -/
theorem floorCeil_of_dvd {a x : ℤ} (h : a ∣ x) : floorCeil a x = 2 * (x / a) := by
  rw [floorCeil, Int.neg_ediv_of_dvd h]
  ring

/-- The sum of floor and ceiling away from the multiples of `a`. -/
theorem floorCeil_of_not_dvd {a x : ℤ} (ha : 0 < a) (h : ¬ a ∣ x) :
    floorCeil a x = 2 * (x / a) + 1 := by
  rw [floorCeil, Int.neg_ediv]
  simp only [if_neg h, Int.sign_eq_one_of_pos ha]
  ring

/-- Away from the multiples of `a` the floor of `(v - 1) / a` is that of `v / a`. -/
private theorem sub_one_ediv_eq {a v : ℤ} (ha : 0 < a) (h : ¬ a ∣ v) : (v - 1) / a = v / a := by
  have h0 := Int.mul_ediv_add_emod v a
  have h1 := Int.emod_nonneg v ha.ne'
  have h2 := Int.emod_lt_of_pos v ha
  have h3 : v % a ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
  exact (Int.ediv_eq_iff_of_pos ha).mpr ⟨by nlinarith [show 1 ≤ v % a by omega], by nlinarith⟩

/-- The two sums of a chain of slides for an odd function, through sums of initial values. -/
private theorem sum_slide_eq (g : ℤ → ℤ) (hg : ∀ x, g (-x) = -g x) (u m : ℕ) :
    let G : ℕ → ℤ := fun n => ∑ j ∈ range n, g j
    (∑ j ∈ range (u + m), (g ((u + m : ℕ) - (j + 1)) + g (-(u : ℤ) - (j + 1)) -
        2 * g ((m : ℤ) - (j + 1)))) -
      ∑ j ∈ range u, (g ((u + m : ℕ) + j) + g (-(u : ℤ) + j) - 2 * g ((m : ℤ) + j)) =
      4 * (G (u + m) + G (u + 1) - G m) - 2 * G (2 * u + m) - g (2 * u + m) := by
  intro G
  have h0 : g 0 = 0 := by have := hg 0; simp only [neg_zero] at this; omega
  have hshift : ∀ c n : ℕ, ∑ j ∈ range n, g ((c : ℤ) + j) = G (c + n) - G c := fun c n => by
    simp only [G, sum_range_add]
    push_cast
    ring
  have hrefl : ∀ n : ℕ, ∑ j ∈ range n, g ((n : ℤ) - (j + 1)) = G n := fun n => by
    refine Eq.trans ?_ (sum_range_reflect (fun j : ℕ => g j) n)
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    congr 1
    omega
  have hpos : ∀ n : ℕ, ∑ j ∈ range n, g ((j : ℤ) + 1) = G (n + 1) := fun n => by
    simp [G, sum_range_succ', h0]
  have h1 : ∑ j ∈ range (u + m), g (-(u : ℤ) - (j + 1)) =
      -(G (u + 1 + (u + m)) - G (u + 1)) := by
    rw [← hshift, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← hg]
    congr 1
    push_cast
    ring
  have h2 : ∑ j ∈ range (u + m), g ((m : ℤ) - (j + 1)) = G m - G (u + 1) := by
    rw [add_comm u m, sum_range_add, hrefl, ← hpos, sub_eq_add_neg (G m), ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← hg]
    congr 1
    push_cast
    ring
  have h3 : ∑ j ∈ range u, g (-(u : ℤ) + j) = -G (u + 1) := by
    have h : ∑ j ∈ range u, g ((u : ℤ) - j) = G (u + 1) := by
      rw [← hpos, ← sum_range_reflect (fun j : ℕ => g ((j : ℤ) + 1)) u]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      congr 1
      omega
    rw [← h, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← hg]
    congr 1
    ring
  have hv : G (2 * u + m + 1) = G (2 * u + m) + g (2 * u + m) := by simp [G, sum_range_succ]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hrefl, hshift, h1, h2, h3]
  rw [show u + 1 + (u + m) = 2 * u + m + 1 by ring, show u + m + u = 2 * u + m by ring,
    show m + u = u + m by ring, hv]
  ring

/-- The number of integers below `v` off the multiples of `a`, modulo two. -/
private theorem sum_floorCeil_modEq {a b : ℤ} (ha : 0 < a) (hab : IsCoprime a b) (v : ℕ) :
    ∑ j ∈ range v, floorCeil a (j * b) ≡ (v : ℤ) - 1 - ((v : ℤ) - 1) / a [ZMOD 2] := by
  induction v with
  | zero =>
    have h : (-1 : ℤ) / a = -1 :=
      (Int.ediv_eq_iff_of_pos ha).mpr ⟨by linarith, by linarith⟩
    simp [h, Int.ModEq]
  | succ v ih =>
    rw [sum_range_succ]
    push_cast
    rw [show (v : ℤ) + 1 - 1 = v by ring]
    by_cases h : a ∣ (v : ℤ)
    · rw [floorCeil_of_dvd (dvd_mul_of_dvd_left h b)]
      obtain ⟨c, hc⟩ := h
      have h1 : (v : ℤ) / a = c := by rw [hc, Int.mul_ediv_cancel_left _ ha.ne']
      have h2 : ((v : ℤ) - 1) / a = c - 1 :=
        (Int.ediv_eq_iff_of_pos ha).mpr ⟨by linarith, by linarith⟩
      rw [h2] at ih
      rw [h1]
      unfold Int.ModEq at ih ⊢
      omega
    · rw [floorCeil_of_not_dvd ha fun hd => h (hab.dvd_of_dvd_mul_right hd)]
      rw [sub_one_ediv_eq ha h] at ih
      unfold Int.ModEq at ih ⊢
      omega

/-- **The contribution of an exceptional fibre to the spectral flow modulo four.** The lifts of the
monodromy are `(u + m) b` and `-u b`; the first line slides up `u + m` times, the second down `u`
times. -/
theorem sum_floorCeil_sub_modEq {a b : ℤ} (ha : 0 < a) (hab : IsCoprime a b) (u m : ℕ)
    (hv : ¬ a ∣ (2 * u + m : ℤ)) :
    (∑ j ∈ Finset.Icc 1 (u + m),
        (floorCeil a (((u : ℤ) + m) * b - j * b) + floorCeil a (-((u : ℤ) * b) - j * b) -
          2 * floorCeil a (((m : ℤ) - j) * b))) -
      ∑ j ∈ range u, (floorCeil a (((u : ℤ) + m) * b + j * b) +
        floorCeil a (-((u : ℤ) * b) + j * b) - 2 * floorCeil a (((j : ℤ) + m) * b)) ≡
      1 + 2 * m + 2 * ((2 * u + m) * b / a + (2 * u + m - 1) / a) [ZMOD 4] := by
  have hS := sum_slide_eq (fun k => floorCeil a (k * b)) (fun x => by simp) u m
  rw [show Finset.Icc 1 (u + m) = Finset.Ico 1 (u + m + 1) from rfl, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  simp only [] at hS
  calc _ = _ := by
        congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;> push_cast <;> ring_nf
    _ = _ := hS
    _ ≡ _ [ZMOD 4] := by
      have hG := sum_floorCeil_modEq ha hab (2 * u + m)
      push_cast at hG
      rw [floorCeil_of_not_dvd ha fun h => hv (hab.dvd_of_dvd_mul_right h)]
      unfold Int.ModEq at hG ⊢
      omega

/-- A sine at a rational multiple of `π` is its absolute value up to the parity of a floor. -/
private theorem sin_eq_neg_one_zpow_mul_abs {a : ℤ} (ha : 0 < a) (x : ℤ) :
    Real.sin (Real.pi * x / a) = (-1 : ℝ) ^ (x / a) * |Real.sin (Real.pi * x / a)| := by
  have h : Real.sin (Real.pi * x / a) =
      (-1 : ℝ) ^ (x / a) * Real.sin (Real.pi * (x % a : ℤ) / a) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1
    rw [Int.emod_def]
    field_simp
    push_cast
    ring
  have hnn : 0 ≤ Real.sin (Real.pi * (x % a : ℤ) / a) := by
    have h0 : (0 : ℝ) ≤ (x % a : ℤ) := by exact_mod_cast Int.emod_nonneg x ha.ne'
    have h1 : ((x % a : ℤ) : ℝ) ≤ a := by exact_mod_cast (Int.emod_lt_of_pos x ha).le
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ haR]
    exact mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  conv_rhs => rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg hnn]
  exact h

/-- The fourth root of unity of the contribution of an exceptional fibre is the sign of a product
of two sines, up to `-i (-1)^m`. -/
theorem neg_I_zpow_mul_abs_sin {a : ℤ} (b : ℤ) (ha : 0 < a) (v : ℤ) (m : ℕ) (hv : ¬ a ∣ v) :
    (-Complex.I) ^ (1 + 2 * (m : ℤ) + 2 * (v * b / a + (v - 1) / a)) *
        (|Real.sin (Real.pi * (v * b : ℤ) / a) * Real.sin (Real.pi * v / a)| : ℝ) =
      -Complex.I * (-1) ^ m *
        (Real.sin (Real.pi * (v * b : ℤ) / a) * Real.sin (Real.pi * v / a) : ℝ) := by
  have hI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hsq : (-Complex.I) ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_sq, Complex.I_sq]
  rw [zpow_add₀ hI, zpow_add₀ hI, zpow_one, zpow_mul, zpow_mul, hsq, zpow_natCast,
    sub_one_ediv_eq ha hv,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  conv_rhs =>
    rw [sin_eq_neg_one_zpow_mul_abs ha (v * b), sin_eq_neg_one_zpow_mul_abs ha v]
  rw [abs_mul]
  push_cast
  ring

end Gauge.SeifertFlow
