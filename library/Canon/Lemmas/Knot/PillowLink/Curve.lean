/-
Smooth closed curves in four-space over the arcs of Schubert's normal form.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.PillowLink.Clock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Coprime.Basic

/-!
# Curves over the arcs of Schubert's normal form

The pillowcase is the plane modulo the translations by even vectors and the point reflection in the
origin.  Over its points lie rays of four-space.  A closed curve that runs in turn over the segment
from `(0, c)` to `(1, c)`, above the equator, and back over a segment of direction `(q, p)`, below
it, resting at the corners, is smooth and meets every ray at most once.  So it gives a link of the
3-sphere.

## Main definitions and results

* `Knot.PillowLink.lift`: the point over `(x, y)` at the height `h`.
* `Knot.PillowLink.curve`: the curve.
* `Knot.PillowLink.exists_of_curve_eq_smul`: it meets every ray at most once.
* `Knot.PillowLink.exists_link`: the link of the curves.
-/

open Real Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot.PillowLink

/-! ### Rays over the pillowcase -/

/-- The point of four-space over the point `(x, y)` of the pillowcase at the height `h`. -/
def lift (x y h : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos (π * x), cos (π * y), h, sin (π * x) * sin (π * y)]

/-- A number is an integer if the sine of its multiple by `π` vanishes. -/
theorem exists_intCast_eq {x : ℝ} (h : sin (π * x) = 0) : ∃ n : ℤ, (n : ℝ) = x := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  exact ⟨n, mul_right_cancel₀ pi_ne_zero (hn.trans (mul_comm _ _))⟩

/-- Two points of the plane have the same image in the pillowcase exactly when a translation by an
even vector, possibly after the point reflection in the origin, carries the one to the other. -/
theorem lift_eq_iff {x y h x' y' h' : ℝ} :
    lift x y h = lift x' y' h' ↔ h = h' ∧ ∃ a b : ℤ,
      (x' = 2 * a + x ∧ y' = 2 * b + y) ∨ (x' = 2 * a - x ∧ y' = 2 * b - y) := by
  constructor
  · intro e
    have hc : ∀ {x x' : ℝ}, cos (π * x) = cos (π * x') →
        ∃ a : ℤ, x' = 2 * a + x ∨ x' = 2 * a - x := fun {x x'} h => by
      obtain ⟨a, ha⟩ := cos_eq_cos_iff.1 h
      exact ⟨a, ha.imp (fun h => mul_left_cancel₀ pi_ne_zero (by linarith))
        fun h => mul_left_cancel₀ pi_ne_zero (by linarith)⟩
    have e' : ∀ i, lift x y h i = lift x' y' h' i := fun i => by rw [e]
    obtain ⟨a, ha⟩ := hc (e' 0)
    obtain ⟨b, hb⟩ := hc (e' 1)
    refine ⟨e' 2, ?_⟩
    have h3 : sin (π * x) * sin (π * y) = sin (π * x') * sin (π * y') := e' 3
    have hs : ∀ (a : ℤ) (x : ℝ), sin (π * (2 * a + x)) = sin (π * x) ∧
        sin (π * (2 * a - x)) = -sin (π * x) := fun a x => by
      rw [show π * (2 * a + x) = π * x + a * (2 * π) by ring, sin_add_int_mul_two_pi,
        show π * (2 * a - x) = -(π * x) + a * (2 * π) by ring, sin_add_int_mul_two_pi, sin_neg]
      exact ⟨rfl, rfl⟩
    have h0 : sin (π * x) * sin (π * y) = 0 → ∃ a b : ℤ,
        (x' = 2 * a + x ∧ y' = 2 * b + y) ∨ (x' = 2 * a - x ∧ y' = 2 * b - y) := fun h0 => by
      rcases mul_eq_zero.1 h0 with h0 | h0
      · obtain ⟨n, rfl⟩ := exists_intCast_eq h0
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨a + n, b, .inr ⟨by push_cast; ring, rfl⟩⟩
        · exact ⟨a - n, b, .inl ⟨by push_cast; ring, rfl⟩⟩
        · exact ⟨a, b, .inr ⟨rfl, rfl⟩⟩
      · obtain ⟨n, rfl⟩ := exists_intCast_eq h0
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, b - n, .inl ⟨rfl, by push_cast; ring⟩⟩
        · exact ⟨a, b + n, .inr ⟨rfl, by push_cast; ring⟩⟩
        · exact ⟨a, b, .inr ⟨rfl, rfl⟩⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨a, b, .inl ⟨ha, hb⟩⟩
    · exact h0 (by rw [ha, hb, (hs a x).1, (hs b y).2] at h3; linarith)
    · exact h0 (by rw [ha, hb, (hs a x).2, (hs b y).1] at h3; linarith)
    · exact ⟨a, b, .inr ⟨ha, hb⟩⟩
  · rintro ⟨rfl, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have e : ∀ (a : ℤ) (x : ℝ), π * (2 * a + x) = π * x + a * (2 * π) := fun a x => by ring
      rw [lift, lift, e, e, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    · have e : ∀ (a : ℤ) (x : ℝ), π * (2 * a - x) = -(π * x) + a * (2 * π) := fun a x => by ring
      rw [lift, lift, e, e, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi,
        sin_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_neg, cos_neg, sin_neg, sin_neg,
        neg_mul_neg]

/-- Two points over the pillowcase that lie on one ray from the origin are equal. -/
theorem eq_one_of_lift_eq_smul {x y h x' y' h' μ : ℝ} (hμ : 0 < μ)
    (e : lift x y h = μ • lift x' y' h') : μ = 1 := by
  have e' : ∀ i, lift x y h i = μ * lift x' y' h' i := fun i => by rw [e]; rfl
  have h0 : cos (π * x) = μ * cos (π * x') := e' 0
  have h1 : cos (π * y) = μ * cos (π * y') := e' 1
  have h3 : sin (π * x) * sin (π * y) = μ * (sin (π * x') * sin (π * y')) := e' 3
  have sx := sin_sq_add_cos_sq (π * x)
  have sy := sin_sq_add_cos_sq (π * y)
  have sx' := sin_sq_add_cos_sq (π * x')
  have sy' := sin_sq_add_cos_sq (π * y')
  set a := cos (π * x') ^ 2 * cos (π * y') ^ 2 with ha
  have key : (1 - μ ^ 2) * (1 - μ ^ 2 * a) = 0 := by
    have h3' := congrArg (· ^ 2) h3
    simp only [mul_pow, show sin (π * x) ^ 2 = 1 - cos (π * x) ^ 2 by linarith,
      show sin (π * y) ^ 2 = 1 - cos (π * y) ^ 2 by linarith,
      show sin (π * x') ^ 2 = 1 - cos (π * x') ^ 2 by linarith,
      show sin (π * y') ^ 2 = 1 - cos (π * y') ^ 2 by linarith, h0, h1] at h3'
    rw [ha]
    linear_combination h3'
  have ha1 : a ≤ 1 := by
    have := mul_le_mul (cos_sq_le_one (π * x')) (cos_sq_le_one (π * y')) (sq_nonneg _) zero_le_one
    simpa [ha] using this
  have hμa : μ ^ 2 * (μ ^ 2 * a) ≤ 1 := by
    have := mul_le_mul (cos_sq_le_one (π * x)) (cos_sq_le_one (π * y)) (sq_nonneg _) zero_le_one
    rw [h0, h1] at this
    rw [ha]
    linarith
  have h2 : μ ^ 2 = 1 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · have h4 : μ ^ 2 * a = 1 := by linarith
      rw [h4, mul_one] at hμa
      nlinarith [sq_nonneg μ]
  exact (pow_eq_one_iff_of_nonneg hμ.le two_ne_zero).1 h2

/-- A point over the pillowcase is not the origin. -/
theorem lift_ne_zero (x y h : ℝ) : lift x y h ≠ 0 := by
  intro e
  have e' : ∀ i, lift x y h i = 0 := fun i => by rw [e]; rfl
  have h0 : cos (π * x) = 0 := e' 0
  have h1 : cos (π * y) = 0 := e' 1
  have h3 : sin (π * x) * sin (π * y) = 0 := e' 3
  have sx := sin_sq_add_cos_sq (π * x)
  have sy := sin_sq_add_cos_sq (π * y)
  rcases mul_eq_zero.1 h3 with h | h
  · simp [h, h0] at sx
  · simp [h, h1] at sy

/-! ### The curve -/

variable {p : ℕ} {q : ℤ}

/-- The first coordinate at the time `t`: forward by `1`, then back by `q`. -/
def across (q : ℤ) (t : ℝ) : ℝ := clock t - q * clock (t - π)

/-- The second coordinate at the time `t`: at rest, then back by `p`. -/
def along (p : ℕ) (c : ℤ) (t : ℝ) : ℝ := c - p * clock (t - π)

/-- The curve: over the segment from `(0, c)` to `(1, c)` above the equator, then back below it over
a segment of direction `(q, p)`, and so on. -/
def curve (p : ℕ) (q c : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  lift (across q t) (along p c t) (sin t)

/-- Above the equator the first coordinate is the clock. -/
theorem across_of_mem {t : ℝ} (ht : t ∈ Icc 0 π) : across q t = clock t := by
  rw [across, clock_eq_zero (t := t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_zero,
    sub_zero]

/-- Above the equator the second coordinate rests. -/
theorem along_of_mem {c : ℤ} {t : ℝ} (ht : t ∈ Icc 0 π) : along p c t = c := by
  rw [along, clock_eq_zero (t := t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_zero,
    sub_zero]

/-- Below the equator the first coordinate goes back by `q`. -/
theorem across_add_pi {t : ℝ} (ht : t ∈ Icc 0 π) : across q (t + π) = 1 - q * clock t := by
  rw [across, add_sub_cancel_right, clock_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩]

/-- Below the equator the second coordinate goes back by `p`. -/
theorem along_add_pi (c : ℤ) (t : ℝ) : along p c (t + π) = c - p * clock t := by
  rw [along, add_sub_cancel_right]

/-- Whole periods change the first coordinate by multiples of `1 - q`. -/
theorem across_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    across q (t + k * (2 * π)) = across q t + k * (1 - q) := by
  rw [across, across, clock_add_int_mul_two_pi, show t + k * (2 * π) - π = t - π + k * (2 * π) by
    ring, clock_add_int_mul_two_pi]
  ring

/-- Whole periods change the second coordinate by multiples of `p`. -/
theorem along_add_int_mul_two_pi (c : ℤ) (t : ℝ) (k : ℤ) :
    along p c (t + k * (2 * π)) = along p c t - k * p := by
  rw [along, along, show t + k * (2 * π) - π = t - π + k * (2 * π) by ring,
    clock_add_int_mul_two_pi]
  ring

/-- After a whole period the curve continues at the height of another bridge. -/
theorem curve_add_int_mul_two_pi (hq : Odd q) (c k : ℤ) (t : ℝ) :
    curve p q c (t + k * (2 * π)) = curve p q (c - k * p) t := by
  obtain ⟨m, rfl⟩ := hq
  refine lift_eq_iff.2 ⟨sin_add_int_mul_two_pi _ _, k * m, 0, .inl ⟨?_, ?_⟩⟩
  · rw [across_add_int_mul_two_pi]
    push_cast
    ring
  · rw [along_add_int_mul_two_pi, along, along]
    push_cast
    ring

/-- The values of the clock during half a period. -/
theorem clock_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 π) : clock t ∈ Icc (0 : ℝ) 1 := by
  have h := strictMonoOn_clock.monotoneOn
  refine ⟨?_, ?_⟩
  · simpa using h (left_mem_Icc.2 pi_pos.le) ht ht.1
  · simpa using h ht (right_mem_Icc.2 pi_pos.le) ht.2

/-- The values of the clock inside half a period. -/
theorem clock_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 π) : clock t ∈ Ioo (0 : ℝ) 1 := by
  have h := strictMonoOn_clock
  refine ⟨?_, ?_⟩
  · simpa using h (left_mem_Icc.2 pi_pos.le) (Ioo_subset_Icc_self ht) ht.1
  · simpa using h (Ioo_subset_Icc_self ht) (right_mem_Icc.2 pi_pos.le) ht.2

/-- On one side of the equator the curves do not run twice over a point of the pillowcase. -/
theorem eq_of_lift_eq (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {c c' : ℤ} {t t' h h' : ℝ}
    (ht : t ∈ Icc 0 π ∧ t' ∈ Icc 0 π ∨ t ∈ Icc π (2 * π) ∧ t' ∈ Icc π (2 * π))
    (e : lift (across q t) (along p c t) h = lift (across q t') (along p c' t') h') :
    t = t' ∧ (2 : ℤ) ∣ c' - c := by
  obtain ⟨-, a, b, hab⟩ := lift_eq_iff.1 e
  rcases ht with ⟨hm, hm'⟩ | ⟨h1, h1'⟩
  · rw [across_of_mem hm, across_of_mem hm', along_of_mem hm, along_of_mem hm'] at hab
    obtain ⟨x0, x1⟩ := clock_mem_Icc hm
    obtain ⟨x0', x1'⟩ := clock_mem_Icc hm'
    rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩
    · have ha : a = 0 := by
        have h2 : (-1 : ℝ) < a := by linarith
        have h3 : (a : ℝ) < 1 := by linarith
        have h2' : (-1 : ℤ) < a := by exact_mod_cast h2
        have h3' : a < 1 := by exact_mod_cast h3
        omega
      refine ⟨strictMonoOn_clock.injOn hm hm' (by simp [e, ha]), b, ?_⟩
      have : (c' : ℝ) - c = 2 * b := by linarith
      exact_mod_cast this
    · have ha : a = 0 ∨ a = 1 := by
        have h2 : (-1 : ℝ) < a := by linarith
        have h3 : (a : ℝ) < 2 := by linarith
        have h2' : (-1 : ℤ) < a := by exact_mod_cast h2
        have h3' : a < 2 := by exact_mod_cast h3
        omega
      refine ⟨strictMonoOn_clock.injOn hm hm' ?_, b - c, ?_⟩
      · rcases ha with rfl | rfl <;> push_cast at e <;> linarith
      · have : (c' : ℝ) - c = 2 * (b - c) := by linarith
        exact_mod_cast this
  · obtain ⟨s, rfl⟩ : ∃ s, s + π = t := ⟨t - π, by ring⟩
    obtain ⟨s', rfl⟩ : ∃ s, s + π = t' := ⟨t' - π, by ring⟩
    have hm : s ∈ Icc 0 π := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hm' : s' ∈ Icc 0 π := ⟨by linarith [h1'.1], by linarith [h1'.2]⟩
    rw [across_add_pi hm, across_add_pi hm', along_add_pi, along_add_pi] at hab
    obtain ⟨x0, x1⟩ := clock_mem_Icc hm
    obtain ⟨x0', x1'⟩ := clock_mem_Icc hm'
    obtain ⟨u, v, huv⟩ := hc
    obtain ⟨m, rfl⟩ := hq
    have huv' : (u * p + v * (2 * m + 1) : ℝ) = 1 := by exact_mod_cast huv
    push_cast at hab
    rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩
    · have hn : clock s - clock s' = ((u * (2 * b + c - c') + v * (2 * a) : ℤ) : ℝ) := by
        push_cast
        linear_combination (-(clock s - clock s')) * huv' + u * e' + v * e
      have hn0 : u * (2 * b + c - c') + v * (2 * a) = 0 := by
        set n := u * (2 * b + c - c') + v * (2 * a)
        have h2 : (-2 : ℝ) < n := by linarith
        have h3 : (n : ℝ) < 2 := by linarith
        have h2' : (-2 : ℤ) < n := by exact_mod_cast h2
        have h3' : n < 2 := by exact_mod_cast h3
        -- a whole step would make `q` even
        have h4 : n ≠ 1 := fun h => by
          rw [h, Int.cast_one] at hn
          have : ((2 * m + 1 : ℤ) : ℝ) = ((2 * a : ℤ) : ℝ) := by
            push_cast
            linear_combination (-(2 * m + 1 : ℝ)) * hn + e
          have := Int.cast_injective this
          omega
        have h5 : n ≠ -1 := fun h => by
          rw [h, Int.cast_neg, Int.cast_one] at hn
          have : ((2 * m + 1 : ℤ) : ℝ) = ((-(2 * a) : ℤ) : ℝ) := by
            push_cast
            linear_combination (2 * m + 1 : ℝ) * hn - e
          have := Int.cast_injective this
          omega
        omega
      rw [hn0, Int.cast_zero, sub_eq_zero] at hn
      have hss : s = s' := strictMonoOn_clock.injOn hm hm' hn
      refine ⟨by rw [hss], b, ?_⟩
      have : (c' : ℝ) - c = 2 * b := by rw [hss] at e'; linarith
      exact_mod_cast this
    · have hn : clock s + clock s' = ((u * (c + c' - 2 * b) + v * (2 - 2 * a) : ℤ) : ℝ) := by
        push_cast
        linear_combination (-(clock s + clock s')) * huv' - u * e' - v * e
      set n := u * (c + c' - 2 * b) + v * (2 - 2 * a)
      have h2 : (-1 : ℝ) < n := by linarith
      have h3 : (n : ℝ) < 3 := by linarith
      have h2' : (-1 : ℤ) < n := by exact_mod_cast h2
      have h3' : n < 3 := by exact_mod_cast h3
      have h4 : n ≠ 1 := fun h => by
        rw [h, Int.cast_one] at hn
        have : ((2 * m + 1 : ℤ) : ℝ) = ((2 * (1 - a) : ℤ) : ℝ) := by
          push_cast
          linear_combination (-(2 * m + 1 : ℝ)) * hn - e
        have := Int.cast_injective this
        omega
      obtain h | h : n = 0 ∨ n = 2 := by omega
      · rw [h, Int.cast_zero] at hn
        have z : clock s = 0 := by linarith
        have z' : clock s' = 0 := by linarith
        refine ⟨by rw [strictMonoOn_clock.injOn hm hm' (z.trans z'.symm)], b - c, ?_⟩
        have : (c' : ℝ) - c = 2 * (b - c) := by rw [z, z'] at e'; linarith
        exact_mod_cast this
      · rw [h, Int.cast_ofNat] at hn
        have z : clock s = 1 := by linarith
        have z' : clock s' = 1 := by linarith
        refine ⟨by rw [strictMonoOn_clock.injOn hm hm' (z.trans z'.symm)], b - c + p, ?_⟩
        have : (c' : ℝ) - c = 2 * (b - c + p) := by rw [z, z'] at e'; linarith
        exact_mod_cast this

/-- During one period the curves meet every ray at most once. -/
theorem eq_of_curve_eq_smul (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {c c' : ℤ} {t t' μ : ℝ}
    (ht : t ∈ Ico 0 (2 * π)) (ht' : t' ∈ Ico 0 (2 * π)) (hμ : 0 < μ)
    (h : curve p q c t = μ • curve p q c' t') : t = t' ∧ (2 : ℤ) ∣ c' - c := by
  obtain rfl := eq_one_of_lift_eq_smul hμ h
  rw [one_smul] at h
  have hs := (lift_eq_iff.1 h).1
  have hneg : ∀ {s : ℝ}, s ∈ Ico 0 (2 * π) → π < s → sin s < 0 := fun {s} hs h => by
    have := sin_pos_of_pos_of_lt_pi (x := s - π) (by linarith) (by linarith [hs.2])
    rw [sin_sub_pi] at this
    linarith
  rcases le_or_gt t π with h1 | h1 <;> rcases le_or_gt t' π with h1' | h1'
  · exact eq_of_lift_eq hc hq (.inl ⟨⟨ht.1, h1⟩, ht'.1, h1'⟩) h
  · exact absurd (hneg ht' h1') (by rw [← hs]; exact (sin_nonneg_of_nonneg_of_le_pi ht.1 h1).not_gt)
  · exact absurd (hneg ht h1) (by rw [hs]; exact (sin_nonneg_of_nonneg_of_le_pi ht'.1 h1').not_gt)
  · exact eq_of_lift_eq hc hq (.inr ⟨⟨h1.le, ht.2.le⟩, h1'.le, ht'.2.le⟩) h

/-- Every time is a time of the first period up to whole periods. -/
theorem exists_add_int_mul_two_pi (t : ℝ) :
    ∃ (k : ℤ) (s : ℝ), s ∈ Ico 0 (2 * π) ∧ t = s + k * (2 * π) := by
  refine ⟨⌊t / (2 * π)⌋, t - ⌊t / (2 * π)⌋ * (2 * π), ⟨?_, ?_⟩, by ring⟩
  · have := (le_div_iff₀ two_pi_pos).1 (Int.floor_le (t / (2 * π)))
    linarith
  · have := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one (t / (2 * π)))
    linarith

/-- The curves meet every ray at most once: two times with the same ray differ by `k` whole periods,
and the bridges differ by `k p` modulo two. -/
theorem exists_of_curve_eq_smul (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {c c' : ℤ} {t t' μ : ℝ}
    (hμ : 0 < μ) (h : curve p q c t = μ • curve p q c' t') :
    ∃ k : ℤ, t' = t + k * (2 * π) ∧ (2 : ℤ) ∣ c' - c - k * p := by
  obtain ⟨m, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  obtain ⟨m', s', hs', rfl⟩ := exists_add_int_mul_two_pi t'
  rw [curve_add_int_mul_two_pi hq, curve_add_int_mul_two_pi hq] at h
  obtain ⟨rfl, n, hn⟩ := eq_of_curve_eq_smul hc hq hs hs' hμ h
  exact ⟨m' - m, by push_cast; ring, n, by rw [← hn]; ring⟩

/-! ### The velocity -/

/-- Off the equator the curve does not run over a corner. -/
theorem sin_ne_zero_or (hc : IsCoprime (p : ℤ) q) {c : ℤ} {t : ℝ} (ht : sin t ≠ 0) :
    sin (π * across q t) ≠ 0 ∨ sin (π * along p c t) ≠ 0 := by
  by_contra! h
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  rw [sin_add_int_mul_two_pi] at ht
  obtain ⟨m, hm⟩ := exists_intCast_eq h.1
  obtain ⟨n, hn⟩ := exists_intCast_eq h.2
  rw [across_add_int_mul_two_pi] at hm
  rw [along_add_int_mul_two_pi] at hn
  have key : ∀ {x : ℝ} {a : ℤ}, x ∈ Ioo (0 : ℝ) 1 → x ≠ a := fun {x a} hx e => by
    have h2 : (0 : ℤ) < a := by exact_mod_cast e ▸ hx.1
    have h3 : a < 1 := by exact_mod_cast e ▸ hx.2
    omega
  rcases lt_trichotomy s π with h1 | rfl | h1
  · have h0 : s ∈ Ioo 0 π := ⟨lt_of_le_of_ne hs.1 (by rintro rfl; simp at ht), h1⟩
    rw [across_of_mem (Ioo_subset_Icc_self h0)] at hm
    refine key (a := m - k * (1 - q)) (clock_mem_Ioo h0) ?_
    push_cast
    linarith
  · simp at ht
  · obtain ⟨r, rfl⟩ : ∃ r, r + π = s := ⟨s - π, by ring⟩
    have h0 : r ∈ Ioo 0 π := ⟨by linarith, by linarith [hs.2]⟩
    rw [across_add_pi (Ioo_subset_Icc_self h0)] at hm
    rw [along_add_pi] at hn
    obtain ⟨u, v, huv⟩ := hc
    have huv' : (u * p + v * q : ℝ) = 1 := by exact_mod_cast huv
    refine key (a := u * (c - k * p - n) + v * (1 + k * (1 - q) - m)) (clock_mem_Ioo h0) ?_
    push_cast
    linear_combination (-clock r) * huv' + u * hn + v * hm

/-- Off the equator the first coordinate moves. -/
theorem speed_sub_ne_zero (hq : Odd q) {t : ℝ} (ht : sin t ≠ 0) :
    speed t - q * speed (t - π) ≠ 0 := by
  have h1 : ∀ {s : ℝ}, sin s < 0 → speed s = 0 := fun {s} hs =>
    le_antisymm (not_lt.1 fun h => (speed_pos_iff.1 h).not_ge hs.le) (speed_nonneg s)
  rcases ht.lt_or_gt with h | h
  · have h2 : 0 < speed (t - π) := speed_pos_iff.2 (by rw [sin_sub_pi]; linarith)
    have hq0 : (q : ℝ) ≠ 0 := by
      rintro e
      obtain ⟨m, rfl⟩ := hq
      have : 2 * m + 1 = 0 := by exact_mod_cast e
      omega
    rw [h1 h, zero_sub, neg_ne_zero]
    exact mul_ne_zero hq0 h2.ne'
  · rw [h1 (s := t - π) (by rw [sin_sub_pi]; linarith), mul_zero, sub_zero]
    exact (speed_pos_iff.2 h).ne'

/-- The coordinates of the curve are smooth. -/
theorem contDiff_across (q : ℤ) : ContDiff ℝ ∞ (across q) :=
  contDiff_clock.sub (contDiff_const.mul (contDiff_clock.comp (contDiff_id.sub contDiff_const)))

/-- The coordinates of the curve are smooth. -/
theorem contDiff_along (p : ℕ) (c : ℤ) : ContDiff ℝ ∞ (along p c) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_clock.comp (contDiff_id.sub contDiff_const)))

/-- The curve is smooth. -/
theorem contDiff_curve (p : ℕ) (q c : ℤ) : ContDiff ℝ ∞ (curve p q c) := by
  have hx : ContDiff ℝ ∞ fun t => π * across q t := contDiff_const.mul (contDiff_across q)
  have hy : ContDiff ℝ ∞ fun t => π * along p c t := contDiff_const.mul (contDiff_along p c)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_cos.comp hx
  · exact contDiff_cos.comp hy
  · exact contDiff_sin
  · exact (contDiff_sin.comp hx).mul (contDiff_sin.comp hy)

/-- The velocity of the curve is nowhere a multiple of its position. -/
theorem exists_deriv_curve_ne (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (c : ℤ) (t μ : ℝ) :
    ∃ k, deriv (fun s => curve p q c s k) t ≠ μ * curve p q c t k := by
  by_contra! h
  set X := across q t with hX
  set Y := along p c t with hY
  set x' := total⁻¹ * speed t - q * (total⁻¹ * speed (t - π)) with hx'
  set y' := -(p * (total⁻¹ * speed (t - π))) with hy'
  have hd : HasDerivAt (fun s => clock (s - π)) (total⁻¹ * speed (t - π)) t := by
    simpa using (hasDerivAt_clock (t - π)).comp_sub_const t π
  have dx : HasDerivAt (fun s => π * across q s) (π * x') t :=
    ((hasDerivAt_clock t).sub (hd.const_mul _)).const_mul π
  have dy : HasDerivAt (fun s => π * along p c s) (π * y') t :=
    ((hd.const_mul _).const_sub _).const_mul π
  have h0 : -sin (π * X) * (π * x') = μ * cos (π * X) := dx.cos.deriv.symm.trans (h 0)
  have h1 : -sin (π * Y) * (π * y') = μ * cos (π * Y) := dy.cos.deriv.symm.trans (h 1)
  have h2 : cos t = μ * sin t := (hasDerivAt_sin t).deriv.symm.trans (h 2)
  have h3 : cos (π * X) * (π * x') * sin (π * Y) + sin (π * X) * (cos (π * Y) * (π * y')) =
      μ * (sin (π * X) * sin (π * Y)) := (dx.sin.mul dy.sin).deriv.symm.trans (h 3)
  have ht : sin t ≠ 0 := fun e => by
    have := sin_sq_add_cos_sq t
    simp [h2, e] at this
  have hx0 : π * x' ≠ 0 := by
    have := mul_ne_zero (inv_ne_zero total_pos.ne') (speed_sub_ne_zero hq ht)
    refine mul_ne_zero pi_ne_zero ?_
    rwa [hx', show total⁻¹ * speed t - q * (total⁻¹ * speed (t - π)) =
      total⁻¹ * (speed t - q * speed (t - π)) by ring]
  have hcor := sin_ne_zero_or (p := p) (c := c) hc ht
  rw [← hX, ← hY] at hcor
  have sx := sin_sq_add_cos_sq (π * X)
  have sy := sin_sq_add_cos_sq (π * Y)
  generalize π * x' = a at *
  generalize π * y' = b at *
  generalize sin (π * X) = S at *
  generalize sin (π * Y) = T at *
  generalize cos (π * X) = C at *
  generalize cos (π * Y) = D at *
  have key : S * T * (μ ^ 2 + a ^ 2 + b ^ 2) = 0 := by
    linear_combination (-μ) * h3 - T * a * h0 - S * b * h1
  have hpos : μ ^ 2 + a ^ 2 + b ^ 2 ≠ 0 := by positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hpos) with e | e
  · subst e
    have hT := hcor.resolve_left (by simp)
    have hC : C ≠ 0 := by rintro rfl; simp at sx
    have hμ : μ = 0 := by
      rcases mul_eq_zero.1 (show μ * C = 0 by linarith) with h | h
      · exact h
      · exact absurd h hC
    subst hμ
    have : C * a * T = 0 := by linarith
    simp [hC, hx0, hT] at this
  · subst e
    have hS := hcor.resolve_right (by simp)
    have hD : D ≠ 0 := by rintro rfl; simp at sy
    have hμ : μ = 0 := by
      rcases mul_eq_zero.1 (show μ * D = 0 by linarith) with h | h
      · exact h
      · exact absurd h hD
    subst hμ
    have : S * a = 0 := by linarith
    simp [hS, hx0] at this

/-! ### The link -/

/-- Closed curves that avoid the origin, are nowhere tangent to the rays from it and meet every ray
at most once give a link of the sphere by radial projection. -/
theorem exists_link_of_rays {n : ℕ} (v : Fin n → ℝ → EuclideanSpace ℝ (Fin 4))
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hne : ∀ i t, v i t ≠ 0)
    (hper : ∀ i, Function.Periodic (v i) (2 * π))
    (hvel : ∀ i t (μ : ℝ), ∃ k, deriv (fun τ => v i τ k) t ≠ μ * v i t k)
    (hinj : ∀ i j s t (μ : ℝ), 0 < μ → v i s = μ • v j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) = ‖v i t‖⁻¹ • v i t := by
  have hpos : ∀ i t, 0 < ‖v i t‖ := fun i t => norm_pos_iff.2 (hne i t)
  have hn : ∀ i, ContDiff ℝ ∞ fun t => ‖v i t‖⁻¹ := fun i =>
    ((hv i).norm ℝ (hne i)).inv fun t => (hpos i t).ne'
  refine ⟨Link.ofSphereCurve (fun i t => ‖v i t‖⁻¹ • v i t) (fun i => (hn i).smul (hv i))
    (fun i t => ?_) (fun i t => by simp only [hper i t]) (fun i t e => ?_) (fun i j s t e => ?_),
    fun i t => rfl⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i t).ne']
  · set r := deriv (fun τ => ‖v i τ‖⁻¹) t
    obtain ⟨k, hk⟩ := hvel i t (-(r * ‖v i t‖))
    refine hk ?_
    have hvk : ContDiff ℝ ∞ fun τ => v i τ k := contDiff_euclidean.1 (hv i) k
    have hd : HasDerivAt (fun τ => ‖v i τ‖⁻¹ • v i τ) 0 t :=
      e ▸ (((hn i).smul (hv i)).differentiable (by simp) t).hasDerivAt
    have hdk : HasDerivAt (fun τ => ‖v i τ‖⁻¹ * v i τ k) 0 t :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hmul := (((hn i).differentiable (by simp) t).hasDerivAt).mul
      ((hvk.differentiable (by simp) t).hasDerivAt)
    have h0 : r * v i t k + ‖v i t‖⁻¹ * deriv (fun τ => v i τ k) t = 0 := hmul.unique hdk
    have h1 := congrArg (‖v i t‖ * ·) h0
    simp only [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ (hpos i t).ne', one_mul] at h1
    linarith
  · refine hinj i j s t (‖v i s‖ * ‖v j t‖⁻¹) (mul_pos (hpos i s) (inv_pos.2 (hpos j t))) ?_
    have e' := congrArg (‖v i s‖ • ·) (show ‖v i s‖⁻¹ • v i s = ‖v j t‖⁻¹ • v j t from e)
    simpa only [smul_smul, mul_inv_cancel₀ (hpos i s).ne', one_smul] using e'

/-- The link of the curves that begin at the bridges `c i` and close after `m` periods. -/
theorem exists_link (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {n m : ℕ} (hm : 0 < m) (c : Fin n → ℤ)
    (hpm : (2 : ℤ) ∣ m * p)
    (hcm : ∀ i j (k : ℤ), (2 : ℤ) ∣ c j - c i - k * p → i = j ∧ (m : ℤ) ∣ k) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
        ‖curve p q (c i) (m * t)‖⁻¹ • curve p q (c i) (m * t) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine exists_link_of_rays (fun i t => curve p q (c i) (m * t)) (fun i => ?_)
    (fun i t => lift_ne_zero _ _ _) (fun i t => ?_) (fun i t μ => ?_) fun i j s t μ hμ h => ?_
  · exact (contDiff_curve p q (c i)).comp (contDiff_const.mul contDiff_id)
  · show curve p q (c i) (m * (t + 2 * π)) = curve p q (c i) (m * t)
    have h := curve_add_int_mul_two_pi (p := p) hq (c i) m (m * t)
    rw [show (m : ℝ) * (t + 2 * π) = m * t + (m : ℤ) * (2 * π) by push_cast; ring, h]
    obtain ⟨a, ha⟩ := hpm
    refine lift_eq_iff.2 ⟨rfl, 0, a, .inl ⟨by simp, ?_⟩⟩
    have ha' : (m * p : ℝ) = 2 * a := by exact_mod_cast ha
    rw [along, along]
    push_cast
    linarith
  · obtain ⟨k, hk⟩ := exists_deriv_curve_ne hc hq (c i) (m * t) (μ / m)
    refine ⟨k, fun e => hk ?_⟩
    have h := deriv_comp_mul_left (m : ℝ) (fun s => curve p q (c i) s k) t
    rw [e, smul_eq_mul] at h
    field_simp
    linarith
  · obtain ⟨k, hk, hd⟩ := exists_of_curve_eq_smul hc hq hμ h
    obtain ⟨hij, a, rfl⟩ := hcm i j k hd
    refine ⟨hij, -a, ?_⟩
    have h1 : (m : ℝ) * (t - s) = m * (a * (2 * π)) := by push_cast at hk; linarith
    have h2 := mul_left_cancel₀ hm0.ne' h1
    push_cast
    linarith

end Knot.PillowLink
