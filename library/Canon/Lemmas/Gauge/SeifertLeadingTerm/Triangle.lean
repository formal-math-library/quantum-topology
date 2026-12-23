/-
The alternating sum of sawtooth values is the indicator of a spherical triangle.
-/
import Canon.NumberTheory.ArithmeticFunction.DedekindSum
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sign

/-!
# The spherical triangle inequality from the sawtooth

Let `s` be the sawtooth `Int.sawtooth`. For numbers `θ₁, θ₂, θ₃` none of whose doubles is an
integer and that are not degenerate, twice the alternating sum of `s (± θ₁ ± θ₂ ± θ₃)` is `4`
times the sign of `∏ sin (2 π θᵢ)` when the cosines `cᵢ` of `2 π θᵢ` are the half traces of an
irreducible triple, `∑ cᵢ² < 1 + 2 ∏ cᵢ`, and zero otherwise.

## Main results

* `Gauge.SeifertLeadingTerm.alternatingSawtooth_eq`.
-/

noncomputable section

open Real

namespace Gauge.SeifertLeadingTerm

/-- The sawtooth is odd. -/
theorem _root_.Int.sawtooth_neg (a : ℝ) : Int.sawtooth (-a) = -Int.sawtooth a := by
  unfold Int.sawtooth
  rcases eq_or_ne (Int.fract a) 0 with h | h
  · rw [if_pos h, if_pos (Int.fract_neg_eq_zero.2 h), neg_zero]
  · rw [if_neg h, if_neg (mt Int.fract_neg_eq_zero.1 h), Int.fract_neg h]
    ring

/-- The sawtooth has period one. -/
theorem _root_.Int.sawtooth_add_intCast (a : ℝ) (n : ℤ) :
    Int.sawtooth (a + n) = Int.sawtooth a := by
  rw [Int.sawtooth, Int.sawtooth, Int.fract_add_intCast]

/-- The sawtooth in the first period. -/
theorem _root_.Int.sawtooth_of_pos_of_lt {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Int.sawtooth a = a - 1 / 2 := by
  rw [Int.sawtooth, Int.fract_eq_self.2 ⟨h0.le, h1⟩, if_neg h0.ne']

/-- Twice the alternating sum of the sawtooth at the signed sums. -/
def alternatingSawtooth (a b c : ℝ) : ℝ :=
  2 * (Int.sawtooth (a + b + c) - Int.sawtooth (a + b - c) - Int.sawtooth (a - b + c) +
    Int.sawtooth (a - b - c) - Int.sawtooth (-a + b + c) + Int.sawtooth (-a + b - c) +
    Int.sawtooth (-a - b + c) - Int.sawtooth (-a - b - c))

/-- The sign of the product of the sines where the cosines are those of an irreducible triple. -/
def triangleSign (a b c : ℝ) : ℝ :=
  if cos (2 * π * a) ^ 2 + cos (2 * π * b) ^ 2 + cos (2 * π * c) ^ 2 <
      1 + 2 * (cos (2 * π * a) * cos (2 * π * b) * cos (2 * π * c)) then
    Real.sign (sin (2 * π * a) * sin (2 * π * b) * sin (2 * π * c)) else 0

/-- The Gram determinant as a product of four sines. -/
theorem gram_eq (a b c : ℝ) :
    1 + 2 * (cos (2 * π * a) * cos (2 * π * b) * cos (2 * π * c)) -
        (cos (2 * π * a) ^ 2 + cos (2 * π * b) ^ 2 + cos (2 * π * c) ^ 2) =
      4 * (sin (π * (a + b + c)) * sin (π * (-a + b + c))) *
        (sin (π * (a - b + c)) * sin (π * (a + b - c))) := by
  have h1 : 2 * (sin (π * (a + b + c)) * sin (π * (-a + b + c))) =
      cos (2 * π * a) - (cos (2 * π * b) * cos (2 * π * c) -
        sin (2 * π * b) * sin (2 * π * c)) := by
    rw [← cos_add, ← mul_assoc, two_mul_sin_mul_sin]
    ring_nf
  have h2 : 2 * (sin (π * (a - b + c)) * sin (π * (a + b - c))) =
      cos (2 * π * b) * cos (2 * π * c) + sin (2 * π * b) * sin (2 * π * c) -
        cos (2 * π * a) := by
    rw [← cos_sub, ← mul_assoc, two_mul_sin_mul_sin]
    ring_nf
    rw [show -(π * b * 2) + π * c * 2 = -(π * b * 2 - π * c * 2) by ring, cos_neg]
    ring
  linear_combination (-2 * (sin (π * (a - b + c)) * sin (π * (a + b - c)))) * h1 -
    (cos (2 * π * a) - (cos (2 * π * b) * cos (2 * π * c) -
      sin (2 * π * b) * sin (2 * π * c))) * h2 -
    sin (2 * π * c) ^ 2 * sin_sq_add_cos_sq (2 * π * b) -
    (1 - cos (2 * π * b) ^ 2) * sin_sq_add_cos_sq (2 * π * c)

variable {a b c : ℝ}

set_option linter.unusedSimpArgs false in
/-- The two sides agree in the cube `(0, 1/2)³`. -/
theorem alternatingSawtooth_eq_of_mem_cube (ha : 0 < a ∧ a < 1 / 2) (hb : 0 < b ∧ b < 1 / 2)
    (hc : 0 < c ∧ c < 1 / 2)
    (hdeg : cos (2 * π * a) ^ 2 + cos (2 * π * b) ^ 2 + cos (2 * π * c) ^ 2 ≠
      1 + 2 * (cos (2 * π * a) * cos (2 * π * b) * cos (2 * π * c))) :
    alternatingSawtooth a b c = 4 * triangleSign a b c := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  have hG := gram_eq a b c
  have hG0 : 4 * (sin (π * (a + b + c)) * sin (π * (-a + b + c))) *
      (sin (π * (a - b + c)) * sin (π * (a + b - c))) ≠ 0 := by
    rw [← hG]
    exact sub_ne_zero.2 hdeg.symm
  simp only [mul_ne_zero_iff] at hG0
  obtain ⟨⟨-, hA, hB₁⟩, hB₂, hB₃⟩ := hG0
  have hcase : ∀ x : ℝ, sin (π * x) ≠ 0 → -1 / 2 < x → x < 1 →
      (x < 0 ∧ sin (π * x) < 0 ∧ Int.sawtooth x = x + 1 / 2) ∨
        (0 < x ∧ 0 < sin (π * x) ∧ Int.sawtooth x = x - 1 / 2) := by
    intro x hx hlo hhi
    rcases lt_trichotomy x 0 with h | rfl | h
    · refine Or.inl ⟨h, sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos h)
        (by nlinarith [pi_pos]), ?_⟩
      rw [← Int.sawtooth_add_intCast x 1, Int.cast_one,
        Int.sawtooth_of_pos_of_lt (by linarith) (by linarith)]
      ring
    · simp at hx
    · exact Or.inr ⟨h, sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h) (by nlinarith [pi_pos]),
        Int.sawtooth_of_pos_of_lt h hhi⟩
  have hcaseA : (1 < a + b + c ∧ sin (π * (a + b + c)) < 0 ∧
      Int.sawtooth (a + b + c) = a + b + c - 3 / 2) ∨
        (a + b + c < 1 ∧ 0 < sin (π * (a + b + c)) ∧
          Int.sawtooth (a + b + c) = a + b + c - 1 / 2) := by
    rcases lt_trichotomy (a + b + c) 1 with h | h | h
    · exact Or.inr ⟨h, sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith))
        (by nlinarith [pi_pos]), Int.sawtooth_of_pos_of_lt (by linarith) h⟩
    · exact absurd (by rw [h, mul_one, sin_pi]) hA
    · refine Or.inl ⟨h, ?_, ?_⟩
      · rw [← neg_pos, ← sin_sub_pi]
        exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      · rw [show a + b + c = (a + b + c - 1) + ((1 : ℤ) : ℝ) by simp, Int.sawtooth_add_intCast,
          Int.sawtooth_of_pos_of_lt (by linarith) (by linarith)]
        push_cast
        ring
  have hs : Real.sign (sin (2 * π * a) * sin (2 * π * b) * sin (2 * π * c)) = 1 := by
    have : ∀ x, 0 < x → x < 1 / 2 → 0 < sin (2 * π * x) := fun x h0 h1 =>
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    exact Real.sign_of_pos (mul_pos (mul_pos (this a ha0 ha1) (this b hb0 hb1)) (this c hc0 hc1))
  rw [alternatingSawtooth, show -a - b - c = -(a + b + c) by ring,
    show -a - b + c = -(a + b - c) by ring, show -a + b - c = -(a - b + c) by ring,
    show a - b - c = -(-a + b + c) by ring]
  simp only [Int.sawtooth_neg, triangleSign, hs]
  rcases hcaseA with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hcase _ hB₁ (by linarith) (by linarith) with ⟨h₁, p₁, q₁⟩ | ⟨h₁, p₁, q₁⟩ <;>
    rcases hcase _ hB₂ (by linarith) (by linarith) with ⟨h₂, p₂, q₂⟩ | ⟨h₂, p₂, q₂⟩ <;>
    rcases hcase _ hB₃ (by linarith) (by linarith) with ⟨h₃, p₃, q₃⟩ | ⟨h₃, p₃, q₃⟩ <;>
    first
    | linarith
    | (rw [hA3, q₁, q₂, q₃, if_pos]
       · ring
       · rw [← sub_pos, hG]
         simp [mul_pos_iff, mul_neg_iff, hA2, p₁, p₂, p₃, hA2.asymm, p₁.asymm, p₂.asymm,
           p₃.asymm])
    | (rw [hA3, q₁, q₂, q₃, if_neg]
       · ring
       · rw [← sub_pos, hG]
         simp [mul_pos_iff, mul_neg_iff, hA2, p₁, p₂, p₃, hA2.asymm, p₁.asymm, p₂.asymm,
           p₃.asymm])

/-- A number whose double is no integer is, up to a sign and an integer, in `(0, 1/2)`. -/
theorem exists_mem_cube {x : ℝ} (hx : sin (2 * π * x) ≠ 0) :
    ∃ (y : ℝ) (n : ℤ), (0 < y ∧ y < 1 / 2) ∧ (x = y + n ∨ x = -(y + n)) := by
  have hne : ∀ n : ℤ, 2 * x ≠ n := fun n h => hx (by
    rw [show 2 * π * x = n * π by rw [← h]; ring, sin_int_mul_pi])
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rcases lt_trichotomy (Int.fract x) (1 / 2) with h | h | h
  · refine ⟨Int.fract x, ⌊x⌋, ⟨lt_of_le_of_ne h0 fun e => hne (2 * ⌊x⌋) ?_, h⟩,
      Or.inl (Int.fract_add_floor x).symm⟩
    push_cast
    linarith [Int.fract_add_floor x]
  · exact absurd (by push_cast; linarith [Int.fract_add_floor x]) (hne (2 * ⌊x⌋ + 1))
  · exact ⟨1 - Int.fract x, -⌊x⌋ - 1, ⟨by linarith, by linarith⟩,
      Or.inr (by push_cast; linarith [Int.fract_add_floor x])⟩

/-- Both sides do not see integer shifts of the first variable and flip with its sign. -/
theorem symm_first (x b c : ℝ) (n : ℤ) :
    alternatingSawtooth (x + n) b c = alternatingSawtooth x b c ∧
      alternatingSawtooth (-x) b c = -alternatingSawtooth x b c ∧
      triangleSign (x + n) b c = triangleSign x b c ∧
      triangleSign (-x) b c = -triangleSign x b c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [alternatingSawtooth]
    rw [show x + n + b + c = x + b + c + n by ring, show x + n + b - c = x + b - c + n by ring,
      show x + n - b + c = x - b + c + n by ring, show x + n - b - c = x - b - c + n by ring,
      show -(x + n) + b + c = -x + b + c + ((-n : ℤ) : ℝ) by push_cast; ring,
      show -(x + n) + b - c = -x + b - c + ((-n : ℤ) : ℝ) by push_cast; ring,
      show -(x + n) - b + c = -x - b + c + ((-n : ℤ) : ℝ) by push_cast; ring,
      show -(x + n) - b - c = -x - b - c + ((-n : ℤ) : ℝ) by push_cast; ring]
    simp only [Int.sawtooth_add_intCast]
  · simp only [alternatingSawtooth, neg_neg]
    ring
  · rw [triangleSign, triangleSign, show 2 * π * (x + n) = 2 * π * x + n * (2 * π) by ring,
      cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · simp only [triangleSign, mul_neg, cos_neg, sin_neg, neg_mul, Real.sign_neg]
    split_ifs <;> simp

/-- Both sides are symmetric in the first two variables and in the last two. -/
theorem swap_eq (a b c : ℝ) :
    alternatingSawtooth b a c = alternatingSawtooth a b c ∧
      alternatingSawtooth a c b = alternatingSawtooth a b c ∧
      triangleSign b a c = triangleSign a b c ∧ triangleSign a c b = triangleSign a b c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [alternatingSawtooth]
    ring_nf
  · simp only [alternatingSawtooth]
    ring_nf
  all_goals
    simp only [triangleSign]
    ring_nf

/-- **The alternating sum of the sawtooth is the triangle.** -/
theorem alternatingSawtooth_eq (ha : sin (2 * π * a) ≠ 0) (hb : sin (2 * π * b) ≠ 0)
    (hc : sin (2 * π * c) ≠ 0)
    (hdeg : cos (2 * π * a) ^ 2 + cos (2 * π * b) ^ 2 + cos (2 * π * c) ^ 2 ≠
      1 + 2 * (cos (2 * π * a) * cos (2 * π * b) * cos (2 * π * c))) :
    alternatingSawtooth a b c = 4 * triangleSign a b c := by
  obtain ⟨y₁, n₁, hy₁, h₁⟩ := exists_mem_cube ha
  obtain ⟨y₂, n₂, hy₂, h₂⟩ := exists_mem_cube hb
  obtain ⟨y₃, n₃, hy₃, h₃⟩ := exists_mem_cube hc
  have hcos : ∀ {x y : ℝ} {n : ℤ}, (x = y + n ∨ x = -(y + n)) →
      cos (2 * π * x) = cos (2 * π * y) := fun {x y n} h => by
    rcases h with rfl | rfl <;>
      simp only [mul_neg, cos_neg, show 2 * π * (y + n) = 2 * π * y + n * (2 * π) by ring,
        cos_add_int_mul_two_pi]
  rw [hcos h₁, hcos h₂, hcos h₃] at hdeg
  have base := alternatingSawtooth_eq_of_mem_cube hy₁ hy₂ hy₃ hdeg
  -- the first variable
  have step : ∀ {x y : ℝ} {n : ℤ} (u v : ℝ), (x = y + n ∨ x = -(y + n)) →
      alternatingSawtooth y u v = 4 * triangleSign y u v →
      alternatingSawtooth x u v = 4 * triangleSign x u v := fun {x y n} u v h e => by
    obtain ⟨s₁, -, s₃, -⟩ := symm_first y u v n
    obtain ⟨-, t₂, -, t₄⟩ := symm_first (y + n) u v 0
    rcases h with rfl | rfl
    · rw [s₁, s₃, e]
    · rw [t₂, t₄, s₁, s₃, e]
      ring
  have e₁ := step y₂ y₃ h₁ base
  have e₂ : alternatingSawtooth b a y₃ = 4 * triangleSign b a y₃ := step a y₃ h₂ (by
    rw [(swap_eq a y₂ y₃).1, (swap_eq a y₂ y₃).2.2.1]; exact e₁)
  have e₃ : alternatingSawtooth c b a = 4 * triangleSign c b a := step b a h₃ (by
    rw [(swap_eq b y₃ a).1, (swap_eq b y₃ a).2.2.1, (swap_eq b a y₃).2.1,
      (swap_eq b a y₃).2.2.2]
    exact e₂)
  rw [(swap_eq b c a).1, (swap_eq b c a).2.2.1, (swap_eq b a c).2.1, (swap_eq b a c).2.2.2,
    (swap_eq a b c).1, (swap_eq a b c).2.2.1] at e₃
  exact e₃

end Gauge.SeifertLeadingTerm

end
