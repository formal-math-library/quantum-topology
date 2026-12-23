import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.JonesApproximation.ScaledTable
import Mathlib.NumberTheory.Niven

/-!
# Decoding a count from the coordinates of a value of the Jones polynomial

Let `r ≥ 3`, `d = 2 cos(π / r)` and `ζ = e ^ (π i / (2 r))`. Suppose that a number
`V = ∑ c i e ^ (π i i / r)` with rational coordinates `c i` lies within `d ^ N / 2 ^ (e + 2)` of
`d ^ N (-1) ^ N ζ ^ E (1 - 2 g / 2 ^ e)` for a natural number `g`. This file shows that `g` is
computed in polynomial time (`Complexity.PolyTime`) from the numerators and the denominators of
the coordinates and the numbers `N`, `E`, `e` in unary
(`JonesCounting.exists_polyTime_decode`).

Turning `V` back by the phase and taking real parts, `1 - 2 g / 2 ^ e` is within
`1 / 2 ^ (e + 2)` of `Y = ∑ c i cos(π t i / (2 r)) / d ^ N`, where
`t i = 2 i + (4 r - 1) E + 2 r N` modulo `4 r` (`JonesCounting.cosIndex`,
`JonesCounting.abs_one_sub_sum_cos_le`). The `4 r` cosines and `1 / d` are algebraic, so they
have dyadic approximations with numerators computed in polynomial time
(`Complexity.exists_polyTime_numerators_family`). The decoder (`JonesCounting.decode`) works
with natural numbers only: for each coordinate it forms the quotient of the product of the
numerators by the product of the denominators (`JonesCounting.decodeQuot`), adds these quotients
according to the signs, and rounds. The number of digits of the constants
(`JonesCounting.decodePrecision`) is chosen from the sizes of the coordinates, so that the error of
the sum stays below the distance between two candidates for `g`
(`JonesCounting.abs_term_sub_le`; `JonesCounting.decode_eq_of_list` for any list of fractions
with positive denominators, `JonesCounting.decode_eq` for rational numbers in lowest terms).
-/

namespace Complexity

open PCode

variable {α β : Type} [PCode α] [PCode β]

/-! ### Lookups, unary numbers and numerators of algebraic constants -/

/-- The choice among the functions `F 0, …, F n`, each computed in polynomial time, by a number
computed in polynomial time; numbers above `n` choose `F n`. -/
theorem PolyTime.natLookup {t : α → ℕ} (ht : PolyTime t) {F : ℕ → α → β} (n : ℕ)
    (hF : ∀ j ≤ n, PolyTime (F j)) : PolyTime fun a => F (min (t a) n) a := by
  induction n with
  | zero => exact (hF 0 le_rfl).congr fun a => by rw [Nat.min_zero]
  | succ n ih =>
    have h₁ := ih fun j hj => hF j (hj.trans n.le_succ)
    have h₂ := hF (n + 1) le_rfl
    have h : PolyTime fun a => if t a ≤ n then F (min (t a) n) a else F (n + 1) a :=
      PolyTime.ite (p := fun a => t a ≤ n) (PolyTime.natLE ht (polyTime_const n)) h₁ h₂
    refine h.congr fun a => ?_
    by_cases hta : t a ≤ n
    · rw [if_pos hta, min_eq_left hta, min_eq_left (hta.trans n.le_succ)]
    · rw [if_neg hta, min_eq_right (by omega)]

/-- A real algebraic number has dyadic approximations `(cp L - cn L) / 2 ^ (e + L)` within
`2 / 2 ^ (e + L)` whose two natural numerators are computed in polynomial time from `L` in
unary; the exponent `e` may be any number from some number on. -/
theorem exists_polyTime_numerators {x : ℝ} (hx : IsAlgebraic ℤ x) :
    ∃ e₀ : ℕ, ∀ e, e₀ ≤ e → ∃ cp cn : ℕ → ℕ,
      PolyTime (fun l : List Unit => cp l.length) ∧
        PolyTime (fun l : List Unit => cn l.length) ∧
          ∀ L : ℕ, |x - ((cp L : ℝ) - cn L) / 2 ^ (e + L)| ≤ 2 / 2 ^ (e + L) := by
  obtain ⟨σ, e₀, h⟩ := exists_polyTime_approx_of_isAlgebraic hx
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨num, hnum, hnum'⟩ := h e he
  rcases σ with _ | _ | _
  · refine ⟨fun _ => 0, fun _ => 0, polyTime_const 0, polyTime_const 0, fun L => ?_⟩
    simpa using hnum' L
  · refine ⟨fun _ => 0, num, polyTime_const 0, hnum, fun L => ?_⟩
    have := hnum' L
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one] at this
    simpa [neg_div] using this
  · refine ⟨num, fun _ => 0, hnum, polyTime_const 0, fun L => ?_⟩
    have := hnum' L
    simp only [SignType.pos_eq_one, SignType.coe_one, one_mul] at this
    simpa using this

/-- Finitely many real algebraic numbers `x 0, …, x n` have dyadic approximations with one
denominator `2 ^ (e + L)`, within `2 / 2 ^ (e + L)`, whose natural numerators are computed in
polynomial time from `L` in unary. -/
theorem exists_polyTime_numerators_family (x : ℕ → ℝ) (n : ℕ)
    (hx : ∀ t ≤ n, IsAlgebraic ℤ (x t)) :
    ∃ e₀ : ℕ, ∀ e, e₀ ≤ e → ∃ cp cn : ℕ → ℕ → ℕ, ∀ t ≤ n,
      PolyTime (fun l : List Unit => cp t l.length) ∧
        PolyTime (fun l : List Unit => cn t l.length) ∧
          ∀ L : ℕ, |x t - ((cp t L : ℝ) - cn t L) / 2 ^ (e + L)| ≤ 2 / 2 ^ (e + L) := by
  induction n with
  | zero =>
    obtain ⟨e₀, h⟩ := exists_polyTime_numerators (hx 0 le_rfl)
    refine ⟨e₀, fun e he => ?_⟩
    obtain ⟨cp, cn, h₁, h₂, h₃⟩ := h e he
    refine ⟨fun _ => cp, fun _ => cn, fun t ht => ?_⟩
    obtain rfl : t = 0 := Nat.le_zero.1 ht
    exact ⟨h₁, h₂, h₃⟩
  | succ n ih =>
    obtain ⟨e₁, h₁⟩ := ih fun t ht => hx t (ht.trans n.le_succ)
    obtain ⟨e₂, h₂⟩ := exists_polyTime_numerators (hx (n + 1) le_rfl)
    refine ⟨max e₁ e₂, fun e he => ?_⟩
    obtain ⟨cp, cn, h⟩ := h₁ e ((le_max_left _ _).trans he)
    obtain ⟨cp', cn', h'⟩ := h₂ e ((le_max_right _ _).trans he)
    refine ⟨fun t => if t = n + 1 then cp' else cp t, fun t => if t = n + 1 then cn' else cn t,
      fun t ht => ?_⟩
    by_cases htn : t = n + 1
    · simp only [if_pos htn]
      rw [htn]
      exact h'
    · simp only [if_neg htn]
      exact h t (by omega)

/-- A number that is the length of a list of units computed in polynomial time is computed in
unary in polynomial time. -/
theorem PolyTime.unary_of_length {f : α → List Unit} (hf : PolyTime f) {n : α → ℕ}
    (h : ∀ a, (f a).length = n a) : PolyTime fun a => List.replicate (n a) () :=
  hf.congr fun a => by rw [eq_replicate_length_unit (f a), h]

end Complexity

namespace JonesCounting

open Complexity PCode

/-! ### Estimates -/

/-- For `0 ≤ a ≤ b ≤ 1` the difference of the `N`-th powers is at most `N (b - a)`. -/
theorem pow_sub_pow_le_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (N : ℕ) :
    b ^ N - a ^ N ≤ N * (b - a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h₁ : a ^ N ≤ 1 := pow_le_one₀ ha (hab.trans hb)
    have h₂ : 0 ≤ b ^ N - a ^ N := sub_nonneg.2 (pow_le_pow_left₀ ha hab N)
    have h₃ : b * (b ^ N - a ^ N) ≤ b ^ N - a ^ N := mul_le_of_le_one_left h₂ hb
    have h₄ : (b - a) * a ^ N ≤ b - a := mul_le_of_le_one_right (sub_nonneg.2 hab) h₁
    have e : b ^ (N + 1) - a ^ (N + 1) = b * (b ^ N - a ^ N) + (b - a) * a ^ N := by ring
    rw [e]
    push_cast
    linarith

/-- The quotient of two natural numbers, as a real number, lies within one below the real
quotient. -/
theorem natCast_div_le_and_lt_add_one (x y : ℕ) (hy : 0 < y) :
    ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y ∧ (x : ℝ) / y < ((x / y : ℕ) : ℝ) + 1 := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ hy']
  have h := Nat.lt_div_mul_add (a := x) hy
  have h' : (x : ℝ) < ((x / y : ℕ) : ℝ) * y + y := by exact_mod_cast h
  linarith

/-- A numerator lowered by two gives a dyadic number below `u` and within `4 / 2 ^ P` of it. -/
theorem natSub_two_div_le {u : ℝ} (hu0 : 0 ≤ u) {Up Un P : ℕ}
    (hu : |u - ((Up : ℝ) - Un) / 2 ^ P| ≤ 2 / 2 ^ P) :
    0 ≤ ((Up - (Un + 2) : ℕ) : ℝ) / 2 ^ P ∧ ((Up - (Un + 2) : ℕ) : ℝ) / 2 ^ P ≤ u ∧
      u - ((Up - (Un + 2) : ℕ) : ℝ) / 2 ^ P ≤ 4 / 2 ^ P := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  rw [abs_le] at hu
  obtain ⟨hu₁, hu₂⟩ := hu
  have h4 : (4 : ℝ) / 2 ^ P = 2 / 2 ^ P + 2 / 2 ^ P := by ring
  refine ⟨by positivity, ?_, ?_⟩
  · rcases le_or_gt (Un + 2) Up with h | h
    · rw [Nat.cast_sub h]
      push_cast
      have e : ((Up : ℝ) - (Un + 2)) / 2 ^ P = ((Up : ℝ) - Un) / 2 ^ P - 2 / 2 ^ P := by ring
      rw [e]
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le]
      simpa using hu0
  · rcases le_or_gt (Un + 2) Up with h | h
    · rw [Nat.cast_sub h]
      push_cast
      have e : ((Up : ℝ) - (Un + 2)) / 2 ^ P = ((Up : ℝ) - Un) / 2 ^ P - 2 / 2 ^ P := by ring
      rw [e]
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le]
      have h' : ((Up : ℝ) - Un) / 2 ^ P ≤ 2 / 2 ^ P := by
        apply div_le_div_of_nonneg_right _ hP.le
        have : (Up : ℝ) < Un + 2 := by exact_mod_cast h
        linarith
      simp only [Nat.cast_zero, zero_div, sub_zero]
      linarith

/-- **One term of the decoding sum.** Let `γ` have absolute value at most one, with the dyadic
approximation `(Cp - Cn) / 2 ^ P`, and let `u` lie between zero and one, with the dyadic
approximation `(Up - Un) / 2 ^ P`, both within `2 / 2 ^ P`. Then the difference of the two
natural quotients below lies within `1 + 2 ^ G ν (4 N + 2) / 2 ^ P` of
`2 ^ G (ν / δ) γ u ^ N`. -/
theorem abs_term_sub_le {ν δ Cp Cn Up Un N G P : ℕ} (hδ : 0 < δ) {γ u : ℝ}
    (hγ : |γ - ((Cp : ℝ) - Cn) / 2 ^ P| ≤ 2 / 2 ^ P) (hγ1 : |γ| ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hu : |u - ((Up : ℝ) - Un) / 2 ^ P| ≤ 2 / 2 ^ P) :
    |2 ^ G * ((ν : ℝ) / δ) * γ * u ^ N -
        (((ν * Cp * (Up - (Un + 2)) ^ N * 2 ^ G / (δ * 2 ^ (P * (N + 1))) : ℕ) : ℝ) -
          ((ν * Cn * (Up - (Un + 2)) ^ N * 2 ^ G / (δ * 2 ^ (P * (N + 1))) : ℕ) : ℝ))| ≤
      1 + 2 ^ G * ν * (4 * N + 2) / 2 ^ P := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hδ' : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hδ0 : (0 : ℝ) < δ := by linarith
  obtain ⟨hw0, hwu, hw4⟩ := natSub_two_div_le hu0 hu
  set w : ℝ := ((Up - (Un + 2) : ℕ) : ℝ) / 2 ^ P with hw
  have hden : 0 < δ * 2 ^ (P * (N + 1)) := Nat.mul_pos hδ (by positivity)
  obtain ⟨hp₁, hp₂⟩ := natCast_div_le_and_lt_add_one (ν * Cp * (Up - (Un + 2)) ^ N * 2 ^ G) _ hden
  obtain ⟨hn₁, hn₂⟩ := natCast_div_le_and_lt_add_one (ν * Cn * (Up - (Un + 2)) ^ N * 2 ^ G) _ hden
  set Qp : ℕ := ν * Cp * (Up - (Un + 2)) ^ N * 2 ^ G / (δ * 2 ^ (P * (N + 1)))
  set Qn : ℕ := ν * Cn * (Up - (Un + 2)) ^ N * 2 ^ G / (δ * 2 ^ (P * (N + 1)))
  have hpow : ((2 : ℝ) ^ (P * (N + 1))) = 2 ^ P * (2 ^ P) ^ N := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have ex : ∀ C : ℕ, ((ν * C * (Up - (Un + 2)) ^ N * 2 ^ G : ℕ) : ℝ) /
      ((δ * 2 ^ (P * (N + 1)) : ℕ) : ℝ) =
        2 ^ G * ((ν : ℝ) / δ) * ((C : ℝ) / 2 ^ P) * w ^ N := by
    intro C
    push_cast
    rw [hpow, hw, div_pow]
    field_simp
  rw [ex] at hp₁ hp₂ hn₁ hn₂
  -- the approximate value
  set γ' : ℝ := ((Cp : ℝ) - Cn) / 2 ^ P with hγ'
  have hsplit : 2 ^ G * ((ν : ℝ) / δ) * ((Cp : ℝ) / 2 ^ P) * w ^ N -
      2 ^ G * ((ν : ℝ) / δ) * ((Cn : ℝ) / 2 ^ P) * w ^ N =
        2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N := by
    rw [hγ']
    ring
  have h₁ : |2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N - ((Qp : ℝ) - Qn)| ≤ 1 := by
    rw [← hsplit, abs_le]
    constructor <;> linarith
  -- the distance of the true value from the approximate value
  have hw1 : w ≤ 1 := hwu.trans hu1
  have hwN : w ^ N ≤ 1 := pow_le_one₀ hw0 hw1
  have hwN0 : 0 ≤ w ^ N := pow_nonneg hw0 N
  have hpw : |u ^ N - w ^ N| ≤ N * (4 / 2 ^ P) := by
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hw0 hwu N))]
    exact (pow_sub_pow_le_mul_sub hw0 hwu hu1 N).trans
      (mul_le_mul_of_nonneg_left hw4 (Nat.cast_nonneg N))
  have hdiff : |γ * u ^ N - γ' * w ^ N| ≤ (4 * N + 2) / 2 ^ P := by
    have e : γ * u ^ N - γ' * w ^ N = γ * (u ^ N - w ^ N) + (γ - γ') * w ^ N := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hwN0]
    have t₁ : |γ| * |u ^ N - w ^ N| ≤ 1 * (N * (4 / 2 ^ P)) :=
      mul_le_mul hγ1 hpw (abs_nonneg _) zero_le_one
    have t₂ : |γ - γ'| * w ^ N ≤ 2 / 2 ^ P * 1 :=
      mul_le_mul hγ hwN hwN0 (by positivity)
    have e' : (4 * (N : ℝ) + 2) / 2 ^ P = 1 * (N * (4 / 2 ^ P)) + 2 / 2 ^ P * 1 := by ring
    rw [e']
    exact add_le_add t₁ t₂
  have hνδ : (ν : ℝ) / δ ≤ ν := div_le_self (Nat.cast_nonneg ν) hδ'
  have hνδ0 : 0 ≤ (ν : ℝ) / δ := by positivity
  have h₂ : |2 ^ G * ((ν : ℝ) / δ) * γ * u ^ N - 2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N| ≤
      2 ^ G * ν * (4 * N + 2) / 2 ^ P := by
    have e : 2 ^ G * ((ν : ℝ) / δ) * γ * u ^ N - 2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N =
        2 ^ G * ((ν : ℝ) / δ) * (γ * u ^ N - γ' * w ^ N) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ G * ((ν : ℝ) / δ))]
    have e' : (2 : ℝ) ^ G * ν * (4 * N + 2) / 2 ^ P = 2 ^ G * ν * ((4 * N + 2) / 2 ^ P) := by
      ring
    rw [e']
    exact mul_le_mul (mul_le_mul_of_nonneg_left hνδ (by positivity)) hdiff (abs_nonneg _)
      (by positivity)
  calc |2 ^ G * ((ν : ℝ) / δ) * γ * u ^ N - ((Qp : ℝ) - Qn)|
      = |(2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N - ((Qp : ℝ) - Qn)) +
          (2 ^ G * ((ν : ℝ) / δ) * γ * u ^ N - 2 ^ G * ((ν : ℝ) / δ) * γ' * w ^ N)| := by
        congr 1
        ring
    _ ≤ 1 + 2 ^ G * ν * (4 * N + 2) / 2 ^ P := (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-! ### The decoder -/

/-- The absolute value of the numerator of the `i`-th coordinate in the list of a coordinate
vector: the first component of the member at the place `2 i`. -/
def coordNum (l : List (ℕ × Bool)) (i : ℕ) : ℕ :=
  (l.getD (2 * i) (0, false)).1

/-- Whether the `i`-th coordinate in the list of a coordinate vector is negative: the second
component of the member at the place `2 i`. -/
def coordNeg (l : List (ℕ × Bool)) (i : ℕ) : Bool :=
  (l.getD (2 * i) (0, false)).2

/-- The denominator of the `i`-th coordinate in the list of a coordinate vector: the first
component of the member at the place `2 i + 1`. -/
def coordDen (l : List (ℕ × Bool)) (i : ℕ) : ℕ :=
  (l.getD (2 * i + 1) (0, false)).1

/-- The number of binary digits used for the constants of the decoder: it grows with the
numbers `N` and `e`, the number `nb` of coordinates and the sizes of the members of the list. -/
def decodePrecision (nb : ℕ) (l : List (ℕ × Bool)) (N e : ℕ) : ℕ :=
  e + N + nb + (l.map fun x => x.1.size).sum + 10

/-- The residue modulo `4 r` that names the cosine multiplying the `i`-th coordinate: the real
part of `(-1) ^ N ζ ^ (-E) ζ ^ (2 i)` is the cosine of `π / (2 r)` times this number. -/
def cosIndex (r N E i : ℕ) : ℕ :=
  (2 * i + (4 * r - 1) * E + 2 * r * N) % (4 * r)

/-- The natural quotient that approximates `2 ^ (e + nb + 3)` times the absolute value of the
`i`-th coordinate times the part `c` of the cosine times the `N`-th power of `1 / d`; the
numerators of the constants are `c`, and `cp (4 r)`, `cn (4 r)` for `1 / d`. -/
def decodeQuot (r nb ε : ℕ) (c cp cn : ℕ → ℕ → ℕ) (l : List (ℕ × Bool)) (N E e i : ℕ) : ℕ :=
  coordNum l i * c (cosIndex r N E i) (decodePrecision nb l N e) *
      (cp (4 * r) (decodePrecision nb l N e) - (cn (4 * r) (decodePrecision nb l N e) + 2)) ^ N *
      2 ^ (e + nb + 3) /
    (coordDen l i * 2 ^ ((ε + decodePrecision nb l N e) * (N + 1)))

/-- The decoder: the sums of the quotients of the coordinates by sign, taken from
`2 ^ (e + nb + 3)`, and rounded to a multiple of `2 ^ (nb + 4)`. -/
def decode (r nb ε : ℕ) (cp cn : ℕ → ℕ → ℕ) (l : List (ℕ × Bool)) (N E e : ℕ) : ℕ :=
  (2 ^ (e + nb + 3) +
      (∑ i ∈ Finset.range nb,
        if coordNeg l i then decodeQuot r nb ε cp cp cn l N E e i
        else decodeQuot r nb ε cn cp cn l N E e i) -
      (∑ i ∈ Finset.range nb,
        if coordNeg l i then decodeQuot r nb ε cn cp cn l N E e i
        else decodeQuot r nb ε cp cp cn l N E e i) + 2 ^ (nb + 3)) / 2 ^ (nb + 4)

/-- The type of the inputs of the decoder: the list of the coordinates and the three numbers in
unary. -/
abbrev DecodeInput : Type := List (ℕ × Bool) × List Unit × List Unit × List Unit

/-- The decodePrecision of the decoder is computed in unary in polynomial time. -/
theorem polyTime_decodePrecision (nb : ℕ) :
    PolyTime fun p : DecodeInput =>
      List.replicate (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) () := by
  have h : PolyTime fun p : DecodeInput =>
      p.2.2.2 ++ p.2.1 ++ List.replicate nb () ++
        (p.1.flatMap fun x => List.replicate x.1.size ()) ++ List.replicate 10 () := by
    fun_prop
  refine PolyTime.unary_of_length h fun p => ?_
  have e : (p.1.flatMap fun x => List.replicate x.1.size ()).length =
      (p.1.map fun x => x.1.size).sum := by
    simp [List.length_flatMap]
  simp only [List.length_append, List.length_replicate, e, decodePrecision]

/-- A function of a unary number computed in polynomial time, applied to the decodePrecision. -/
theorem polyTime_comp_decodePrecision (nb : ℕ) {c : ℕ → ℕ}
    (hc : PolyTime fun l : List Unit => c l.length) :
    PolyTime fun p : DecodeInput => c (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) :=
  (hc.comp (polyTime_decodePrecision nb)).congr fun p => by rw [List.length_replicate]

/-- The residue that names a cosine is below `4 r`. -/
theorem cosIndex_lt {r : ℕ} (hr : 0 < r) (N E i : ℕ) : cosIndex r N E i < 4 * r :=
  Nat.mod_lt _ (by omega)

/-- The quotients of the decoder are computed in polynomial time. -/
theorem polyTime_decodeQuot {r : ℕ} (hr : 0 < r) (nb ε : ℕ) {c cp cn : ℕ → ℕ → ℕ}
    (hc : ∀ t ≤ 4 * r, PolyTime fun l : List Unit => c t l.length)
    (hcp : PolyTime fun l : List Unit => cp (4 * r) l.length)
    (hcn : PolyTime fun l : List Unit => cn (4 * r) l.length) (i : ℕ) :
    PolyTime fun p : DecodeInput =>
      decodeQuot r nb ε c cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length i := by
  have hL := polyTime_decodePrecision nb
  have h₁ : PolyTime fun p : DecodeInput => coordNum p.1 i := by
    unfold coordNum
    have : PolyTime fun _ : DecodeInput => List.replicate (2 * i) () := polyTime_const _
    fun_prop
  have h₂ : PolyTime fun p : DecodeInput => coordDen p.1 i := by
    unfold coordDen
    have : PolyTime fun _ : DecodeInput => List.replicate (2 * i + 1) () := polyTime_const _
    fun_prop
  have ht : PolyTime fun p : DecodeInput => cosIndex r p.2.1.length p.2.2.1.length i := by
    unfold cosIndex
    fun_prop
  have h₃ : PolyTime fun p : DecodeInput => c (cosIndex r p.2.1.length p.2.2.1.length i)
      (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) := by
    have h := PolyTime.natLookup ht
      (F := fun j (p : DecodeInput) => c j (decodePrecision nb p.1 p.2.1.length p.2.2.2.length))
      (4 * r) fun j hj => polyTime_comp_decodePrecision nb (hc j hj)
    refine h.congr fun p => ?_
    rw [min_eq_left (cosIndex_lt hr _ _ _).le]
  have h₄ := polyTime_comp_decodePrecision nb hcp
  have h₅ := polyTime_comp_decodePrecision nb hcn
  have hN : PolyTime fun p : DecodeInput => List.replicate p.2.1.length () :=
    PolyTime.unary_of_length (f := fun p : DecodeInput => p.2.1) (by fun_prop) fun _ => rfl
  have h₆ : PolyTime fun p : DecodeInput =>
      (cp (4 * r) (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) -
        (cn (4 * r) (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) + 2)) ^ p.2.1.length :=
    PolyTime.natPow (h₄.natSub (h₅.add (polyTime_const 2))) hN
  have h₇ : PolyTime fun p : DecodeInput => 2 ^ (p.2.2.2.length + nb + 3) :=
    PolyTime.two_pow (PolyTime.unary_of_length
      (f := fun p : DecodeInput => p.2.2.2 ++ List.replicate (nb + 3) ()) (by fun_prop)
      fun p => by simp [add_assoc])
  have h₈ : PolyTime fun p : DecodeInput =>
      2 ^ ((ε + decodePrecision nb p.1 p.2.1.length p.2.2.2.length) * (p.2.1.length + 1)) := by
    have ha : PolyTime fun p : DecodeInput =>
        List.replicate (ε + decodePrecision nb p.1 p.2.1.length p.2.2.2.length) () :=
      PolyTime.unary_of_length (f := fun p : DecodeInput => List.replicate ε () ++
        List.replicate (decodePrecision nb p.1 p.2.1.length p.2.2.2.length) ())
        ((polyTime_const _).append hL) fun p => by simp
    have hb : PolyTime fun p : DecodeInput => List.replicate (p.2.1.length + 1) () :=
      PolyTime.unary_of_length (f := fun p : DecodeInput => p.2.1 ++ [()]) (by fun_prop)
        fun p => by simp
    exact PolyTime.two_pow (ha.unaryMul hb)
  exact (((h₁.mul h₃).mul h₆).mul h₇).natDiv (h₂.mul h₈)

/-- The decoder is computed in polynomial time. -/
theorem polyTime_decode {r : ℕ} (hr : 0 < r) (nb ε : ℕ) {cp cn : ℕ → ℕ → ℕ}
    (hcp : ∀ t ≤ 4 * r, PolyTime fun l : List Unit => cp t l.length)
    (hcn : ∀ t ≤ 4 * r, PolyTime fun l : List Unit => cn t l.length) :
    PolyTime fun p : DecodeInput =>
      decode r nb ε cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length := by
  have hneg : ∀ i, PolyTime fun p : DecodeInput => decide (coordNeg p.1 i = true) := by
    intro i
    have h : PolyTime fun p : DecodeInput => coordNeg p.1 i := by
      unfold coordNeg
      have : PolyTime fun _ : DecodeInput => List.replicate (2 * i) () := polyTime_const _
      fun_prop
    exact h.congr fun p => by simp
  have hqp := polyTime_decodeQuot hr nb ε hcp (hcp _ le_rfl) (hcn _ le_rfl)
  have hqn := polyTime_decodeQuot hr nb ε hcn (hcp _ le_rfl) (hcn _ le_rfl)
  have hpos : PolyTime fun p : DecodeInput => ∑ i ∈ Finset.range nb,
      if coordNeg p.1 i = true then
        decodeQuot r nb ε cn cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length i
      else decodeQuot r nb ε cp cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length i :=
    PolyTime.finsetSum _ fun i _ =>
      PolyTime.ite (p := fun p : DecodeInput => coordNeg p.1 i = true) (hneg i) (hqn i) (hqp i)
  have hneg' : PolyTime fun p : DecodeInput => ∑ i ∈ Finset.range nb,
      if coordNeg p.1 i = true then
        decodeQuot r nb ε cp cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length i
      else decodeQuot r nb ε cn cp cn p.1 p.2.1.length p.2.2.1.length p.2.2.2.length i :=
    PolyTime.finsetSum _ fun i _ =>
      PolyTime.ite (p := fun p : DecodeInput => coordNeg p.1 i = true) (hneg i) (hqp i) (hqn i)
  have h₇ : PolyTime fun p : DecodeInput => 2 ^ (p.2.2.2.length + nb + 3) :=
    PolyTime.two_pow (PolyTime.unary_of_length
      (f := fun p : DecodeInput => p.2.2.2 ++ List.replicate (nb + 3) ()) (by fun_prop)
      fun p => by simp [add_assoc])
  exact ((((h₇.add hneg').natSub hpos).add (polyTime_const _)).natDiv (polyTime_const _))

/-! ### The hypothesis in real form -/

/-- The real part of the `i`-th power of `e ^ (π i / r)` turned back by the phase
`(-1) ^ N ζ ^ E`, `ζ = e ^ (π i / (2 r))`, is the cosine named by `cosIndex`. -/
theorem re_conj_phase_mul_pow {r : ℕ} (hr : 0 < r) (N E i : ℕ) :
    ((starRingEnd ℂ) ((-1) ^ N * Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E) *
      Complex.exp (Real.pi * Complex.I / r) ^ i).re =
      Real.cos (Real.pi / (2 * r) * cosIndex r N E i) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hN : ((-1 : ℂ)) ^ N = Complex.exp (N * (Real.pi * Complex.I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have h₁ : (starRingEnd ℂ)
      ((-1) ^ N * Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E) *
        Complex.exp (Real.pi * Complex.I / r) ^ i =
      Complex.exp (((Real.pi * N - Real.pi / (2 * r) * E +
        2 * (Real.pi / (2 * r)) * i : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, map_pow, map_pow, map_neg, map_one, ← Complex.exp_conj, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, hN, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [h₁, Complex.exp_ofReal_mul_I_re]
  have hq := Nat.div_add_mod (2 * i + (4 * r - 1) * E + 2 * r * N) (4 * r)
  set q : ℕ := (2 * i + (4 * r - 1) * E + 2 * r * N) / (4 * r)
  have ht : (cosIndex r N E i : ℝ) = 2 * i + (4 * r - 1) * E + 2 * r * N - 4 * r * q := by
    have h : ((4 * r * q + cosIndex r N E i : ℕ) : ℝ) =
        ((2 * i + (4 * r - 1) * E + 2 * r * N : ℕ) : ℝ) := by
      rw [show cosIndex r N E i = (2 * i + (4 * r - 1) * E + 2 * r * N) % (4 * r) from rfl, hq]
    have h1 : 1 ≤ 4 * r := by omega
    push_cast [Nat.cast_sub h1] at h
    linarith
  have e : Real.pi / (2 * r) * cosIndex r N E i =
      (Real.pi * N - Real.pi / (2 * r) * E + 2 * (Real.pi / (2 * r)) * i) +
        ((E : ℤ) - (q : ℤ) : ℤ) * (2 * Real.pi) := by
    rw [ht]
    push_cast
    field_simp
    ring
  rw [e, Real.cos_add_int_mul_two_pi]

/-- **From the hypothesis of the decoder to a real estimate.** If `∑ c i e ^ (π i i / r)` lies
within `d ^ N / 2 ^ (e + 2)` of `d ^ N (-1) ^ N ζ ^ E (1 - 2 g / 2 ^ e)`, then one minus the sum
of the `c i` times their cosines, divided by `d ^ N`, lies within `1 / 2 ^ (e + 2)` of
`2 g / 2 ^ e`. -/
theorem abs_one_sub_sum_cos_le {r : ℕ} (hr : 3 ≤ r) {nb : ℕ} (c : Fin nb → ℚ)
    (N E e g : ℕ)
    (h : ‖(∑ i : Fin nb, (c i : ℂ) * Complex.exp (Real.pi * Complex.I / r) ^ (i : ℕ)) -
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ N * (-1) ^ N *
          Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E *
          (1 - 2 * ((g : ℂ) / 2 ^ e))‖ ≤ (2 * Real.cos (Real.pi / r)) ^ N / 2 ^ (e + 2)) :
    |(1 - (∑ i : Fin nb, (c i : ℝ) * Real.cos (Real.pi / (2 * r) * cosIndex r N E i)) *
        ((2 * Real.cos (Real.pi / r))⁻¹) ^ N) - 2 * g / 2 ^ e| ≤ 1 / 2 ^ (e + 2) := by
  have hr0 : 0 < r := by omega
  set d : ℝ := 2 * Real.cos (Real.pi / r) with hd
  have hd1 : 1 ≤ d := by
    have h3 : Real.pi / r ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hr)
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h3
    rw [Real.cos_pi_div_three] at this
    rw [hd]
    linarith
  have hd0 : 0 < d := by linarith
  have hdN : 0 < d ^ N := pow_pos hd0 N
  set ω : ℂ := (-1) ^ N * Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hωc : (starRingEnd ℂ) ω * ω = 1 := by
    rw [Complex.conj_mul', hωn]
    norm_num
  set S : ℂ := ∑ i : Fin nb, (c i : ℂ) * Complex.exp (Real.pi * Complex.I / r) ^ (i : ℕ)
    with hS
  set x : ℝ := d ^ N * (1 - 2 * ((g : ℝ) / 2 ^ e)) with hx
  have h₁ : ‖(starRingEnd ℂ) ω * S - (x : ℂ)‖ ≤ d ^ N / 2 ^ (e + 2) := by
    have e₁ : (starRingEnd ℂ) ω * S - (x : ℂ) = (starRingEnd ℂ) ω *
        (S - (d : ℂ) ^ N * (-1) ^ N * Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E *
          (1 - 2 * ((g : ℂ) / 2 ^ e))) := by
      have e₂ : (d : ℂ) ^ N * (-1) ^ N *
          Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E *
            (1 - 2 * ((g : ℂ) / 2 ^ e)) = ω * (x : ℂ) := by
        rw [hω, hx]
        push_cast
        ring
      rw [e₂, mul_sub, ← mul_assoc, hωc, one_mul]
    rw [e₁, norm_mul, RCLike.norm_conj, hωn, one_mul]
    exact h
  have h₂ : ((starRingEnd ℂ) ω * S).re =
      ∑ i : Fin nb, (c i : ℝ) * Real.cos (Real.pi / (2 * r) * cosIndex r N E i) := by
    rw [hS, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← re_conj_phase_mul_pow hr0 N E i, ← hω, ← Complex.ofReal_ratCast, mul_left_comm,
      Complex.re_ofReal_mul]
  have h₃ :
      |(∑ i : Fin nb, (c i : ℝ) * Real.cos (Real.pi / (2 * r) * cosIndex r N E i)) - x| ≤
        d ^ N / 2 ^ (e + 2) := by
    rw [← h₂]
    have := Complex.abs_re_le_norm ((starRingEnd ℂ) ω * S - (x : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans h₁
  set T : ℝ := ∑ i : Fin nb, (c i : ℝ) * Real.cos (Real.pi / (2 * r) * cosIndex r N E i)
  have e₃ : (1 - T * d⁻¹ ^ N) - 2 * g / 2 ^ e = -((T - x) * d⁻¹ ^ N) := by
    rw [hx, inv_pow]
    field_simp
    ring
  rw [e₃, abs_neg, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hd0) N)]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (pow_pos (inv_pos.2 hd0) N).le
  refine h₄.trans (le_of_eq ?_)
  rw [inv_pow]
  field_simp

/-! ### Correctness -/

/-- The members at the places `2 i` and `2 i + 1` of a list made of two members for each member
of a list. -/
theorem getD_flatMap_pair {A B : Type*} (xs : List A) (f h : A → B) (d : B) (i : ℕ) :
    (xs.flatMap fun x => [f x, h x]).getD (2 * i) d = (xs[i]?.map f).getD d ∧
      (xs.flatMap fun x => [f x, h x]).getD (2 * i + 1) d = (xs[i]?.map h).getD d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      obtain ⟨h₁, h₂⟩ := ih i
      have e : (List.flatMap (fun x => [f x, h x]) (x :: xs)) =
          f x :: h x :: xs.flatMap fun x => [f x, h x] := by
        simp [List.flatMap_cons]
      have e₁ : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [e, e₁, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ, List.getElem?_cons_succ]
      exact ⟨h₁, h₂⟩

/-- The list that writes rational coordinates: for each of them the absolute value and the sign
of the numerator, then the denominator. -/
def coordList {nb : ℕ} (c : Fin nb → ℚ) : List (ℕ × Bool) :=
  (List.finRange nb).flatMap fun i =>
    [((c i).num.natAbs, decide ((c i).num < 0)), ((c i).den, false)]

/-- The member of the list of the numbers below `nb` at a place below `nb`. -/
theorem getElem?_finRange_fin {nb : ℕ} (i : Fin nb) :
    (List.finRange nb)[(i : ℕ)]? = some i := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]
  rfl

/-- The numerator read from the list of rational coordinates. -/
theorem coordNum_coordList {nb : ℕ} (c : Fin nb → ℚ) (i : Fin nb) :
    coordNum (coordList c) i = (c i).num.natAbs := by
  rw [coordNum, coordList, (getD_flatMap_pair _ _ _ _ _).1, getElem?_finRange_fin]
  rfl

/-- The sign read from the list of rational coordinates. -/
theorem coordNeg_coordList {nb : ℕ} (c : Fin nb → ℚ) (i : Fin nb) :
    coordNeg (coordList c) i = decide ((c i).num < 0) := by
  rw [coordNeg, coordList, (getD_flatMap_pair _ _ _ _ _).1, getElem?_finRange_fin]
  rfl

/-- The denominator read from the list of rational coordinates. -/
theorem coordDen_coordList {nb : ℕ} (c : Fin nb → ℚ) (i : Fin nb) :
    coordDen (coordList c) i = (c i).den := by
  rw [coordDen, coordList, (getD_flatMap_pair _ _ _ _ _).2, getElem?_finRange_fin]
  rfl

/-- Every numerator in a list of coordinates is below two to the sum of the sizes of the
members of the list. -/
theorem coordNum_lt_two_pow (l : List (ℕ × Bool)) (i : ℕ) :
    coordNum l i < 2 ^ (l.map fun x => x.1.size).sum := by
  unfold coordNum
  rcases lt_or_ge (2 * i) l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    have hle : (l[2 * i]).1.size ≤ (l.map fun x => x.1.size).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hle)
  · rw [List.getD_eq_default _ _ h]
    exact Nat.two_pow_pos _

/-- **Rounding.** If `2 ^ G + Neg - Pos` lies within `2 ^ κ` of `2 ^ (κ + 2) g`, then adding
`2 ^ (κ + 1)` and dividing by `2 ^ (κ + 2)` gives `g`. -/
theorem div_two_pow_eq_of_abs_sub_le {G κ Pos Neg g : ℕ}
    (h : |((2 : ℝ) ^ G + Neg - Pos) - 2 ^ (κ + 2) * g| ≤ 2 ^ κ) :
    (2 ^ G + Neg - Pos + 2 ^ (κ + 1)) / 2 ^ (κ + 2) = g := by
  rw [abs_le] at h
  obtain ⟨h₁, h₂⟩ := h
  have a₁ : 2 ^ (κ + 2) * g + Pos ≤ 2 ^ G + Neg + 2 ^ κ := by
    have : ((2 : ℝ) ^ (κ + 2) * g + Pos) ≤ 2 ^ G + Neg + 2 ^ κ := by linarith
    exact_mod_cast this
  have a₂ : 2 ^ G + Neg ≤ 2 ^ (κ + 2) * g + 2 ^ κ + Pos := by
    have : ((2 : ℝ) ^ G + Neg) ≤ 2 ^ (κ + 2) * g + 2 ^ κ + Pos := by linarith
    exact_mod_cast this
  have hX : 0 < 2 ^ κ := by positivity
  have e₁ : 2 ^ (κ + 1) = 2 * 2 ^ κ := by ring
  have e₂ : 2 ^ (κ + 2) = 4 * 2 ^ κ := by ring
  rw [e₂] at a₁ a₂
  rw [e₁, e₂]
  generalize 2 ^ κ = X at *
  generalize 2 ^ G = Y at *
  apply Nat.div_eq_of_lt_le
  · have : g * (4 * X) = 4 * X * g := by ring
    omega
  · have : (g + 1) * (4 * X) = 4 * X * g + 4 * X := by ring
    omega

/-- The real value of a rational number whose numerator is negative, from the absolute value of
the numerator. -/
theorem ratCast_eq_neg_of_num_neg (q : ℚ) (h : q.num < 0) :
    (q : ℝ) = -((q.num.natAbs : ℝ) / q.den) := by
  have e : ((q.num.natAbs : ℕ) : ℝ) = -(q.num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_neg h]
    push_cast
    rfl
  rw [e, neg_div, neg_neg]
  exact Rat.cast_def q

/-- The real value of a rational number whose numerator is not negative, from the absolute value
of the numerator. -/
theorem ratCast_eq_of_num_nonneg (q : ℚ) (h : ¬ q.num < 0) :
    (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
  have e : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (not_lt.1 h)]
  rw [e]
  exact Rat.cast_def q

/-- **The decoder is correct on any list of fractions.** Let the numerators `cp t`, `cn t` give
dyadic approximations of the cosines `cos(π t / (2 r))`, `t < 4 r`, and, for `t = 4 r`, of
`1 / d`, `d = 2 cos(π / r)`. Let the list `l` write the real numbers `c i` as fractions with
positive denominators, which need not be in lowest terms. If one minus the sum of the `c i`
times their cosines, divided by `d ^ N`, lies within `1 / 2 ^ (e + 2)` of `2 g / 2 ^ e`, then
the decoder returns `g` on `l`. -/
theorem decode_eq_of_list {r : ℕ} (hr : 3 ≤ r) {nb ε : ℕ} {cp cn : ℕ → ℕ → ℕ}
    (hc : ∀ t ≤ 4 * r, ∀ L : ℕ,
      |(if t < 4 * r then Real.cos (Real.pi / (2 * r) * t)
          else (2 * Real.cos (Real.pi / r))⁻¹) - ((cp t L : ℝ) - cn t L) / 2 ^ (ε + L)| ≤
        2 / 2 ^ (ε + L))
    (l : List (ℕ × Bool)) (c : Fin nb → ℝ) (hden : ∀ i : Fin nb, 0 < coordDen l i)
    (hval : ∀ i : Fin nb, c i =
      if coordNeg l i then -((coordNum l i : ℝ) / coordDen l i)
      else (coordNum l i : ℝ) / coordDen l i)
    (N E e g : ℕ)
    (h : |(1 - (∑ i : Fin nb, c i * Real.cos (Real.pi / (2 * r) * cosIndex r N E i)) *
        ((2 * Real.cos (Real.pi / r))⁻¹) ^ N) - 2 * g / 2 ^ e| ≤ 1 / 2 ^ (e + 2)) :
    decode r nb ε cp cn l N E e = g := by
  have hr0 : 0 < r := by omega
  set u : ℝ := (2 * Real.cos (Real.pi / r))⁻¹ with hu
  have hd1 := JonesApproximation.one_le_two_mul_cos hr
  have hu0 : 0 ≤ u := inv_nonneg.2 (by linarith)
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hd1
  set S : ℕ := (l.map fun x => x.1.size).sum with hS
  set L : ℕ := decodePrecision nb l N e with hL
  have hLS : L = e + N + nb + S + 10 := rfl
  have huL : |u - ((cp (4 * r) L : ℝ) - cn (4 * r) L) / 2 ^ (ε + L)| ≤ 2 / 2 ^ (ε + L) := by
    have := hc (4 * r) le_rfl L
    rwa [if_neg (lt_irrefl _)] at this
  set γ : Fin nb → ℝ := fun i => Real.cos (Real.pi / (2 * r) * cosIndex r N E i) with hγ
  set Qp : Fin nb → ℕ := fun i => decodeQuot r nb ε cp cp cn l N E e i with hQp
  set Qn : Fin nb → ℕ := fun i => decodeQuot r nb ε cn cp cn l N E e i with hQn
  have hP : (0 : ℝ) < 2 ^ (ε + L) := by positivity
  -- one coordinate
  have hterm : ∀ i : Fin nb, |2 ^ (e + nb + 3) * c i * γ i * u ^ N -
      (if coordNeg l i then (Qn i : ℝ) - Qp i else (Qp i : ℝ) - Qn i)| ≤ 2 := by
    intro i
    have ht := cosIndex_lt hr0 N E i
    have hγi :
        |γ i - ((cp (cosIndex r N E i) L : ℝ) - cn (cosIndex r N E i) L) / 2 ^ (ε + L)| ≤
          2 / 2 ^ (ε + L) := by
      have := hc _ ht.le L
      rwa [if_pos ht] at this
    have key := abs_term_sub_le (ν := coordNum l i) (N := N) (G := e + nb + 3)
      (hden i) hγi (Real.abs_cos_le_one _) hu0 hu1 huL
    have hQp' : Qp i = coordNum l i * cp (cosIndex r N E i) L *
        (cp (4 * r) L - (cn (4 * r) L + 2)) ^ N * 2 ^ (e + nb + 3) /
          (coordDen l i * 2 ^ ((ε + L) * (N + 1))) := rfl
    have hQn' : Qn i = coordNum l i * cn (cosIndex r N E i) L *
        (cp (4 * r) L - (cn (4 * r) L + 2)) ^ N * 2 ^ (e + nb + 3) /
          (coordDen l i * 2 ^ ((ε + L) * (N + 1))) := rfl
    rw [← hQp', ← hQn'] at key
    -- the error term is at most one
    have hsmall :
        (2 : ℝ) ^ (e + nb + 3) * (coordNum l i : ℝ) * (4 * N + 2) / 2 ^ (ε + L) ≤ 1 := by
      rw [div_le_one hP]
      have h₁ : (coordNum l i : ℝ) ≤ 2 ^ S := by
        exact_mod_cast (coordNum_lt_two_pow l i).le
      have h₂ : (4 * (N : ℝ) + 2) ≤ 2 ^ (N + 3) := by
        have : N < 2 ^ N := Nat.lt_two_pow_self
        have h' : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast this.le
        have h1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
        rw [pow_add]
        linarith
      have h₃ : (2 : ℝ) ^ (e + nb + 3) * 2 ^ S * 2 ^ (N + 3) ≤ 2 ^ (ε + L) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (e + nb + 3) * (coordNum l i : ℝ) * (4 * N + 2)
          ≤ 2 ^ (e + nb + 3) * 2 ^ S * 2 ^ (N + 3) := by gcongr
        _ ≤ 2 ^ (ε + L) := h₃
    have key' := key.trans (by linarith : (1 : ℝ) + 2 ^ (e + nb + 3) * (coordNum l i : ℝ) *
      (4 * N + 2) / 2 ^ (ε + L) ≤ 2)
    by_cases hneg : coordNeg l i = true
    · rw [if_pos hneg, hval i, if_pos hneg]
      have e₁ : (2 : ℝ) ^ (e + nb + 3) * -((coordNum l i : ℝ) / coordDen l i) * γ i *
          u ^ N - ((Qn i : ℝ) - Qp i) =
            -(2 ^ (e + nb + 3) * ((coordNum l i : ℝ) / coordDen l i) * γ i * u ^ N -
              ((Qp i : ℝ) - Qn i)) := by ring
      rw [e₁, abs_neg]
      exact key'
    · rw [if_neg hneg, hval i, if_neg hneg]
      exact key'
  -- the two sums of the decoder
  set Pos : ℕ := ∑ i ∈ Finset.range nb,
    if coordNeg l i then decodeQuot r nb ε cn cp cn l N E e i
    else decodeQuot r nb ε cp cp cn l N E e i with hPos
  set Neg : ℕ := ∑ i ∈ Finset.range nb,
    if coordNeg l i then decodeQuot r nb ε cp cp cn l N E e i
    else decodeQuot r nb ε cn cp cn l N E e i with hNeg
  have hPos' : (Pos : ℝ) = ∑ i : Fin nb, if coordNeg l i then (Qn i : ℝ) else Qp i := by
    rw [hPos, Finset.sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hneg : coordNeg l i = true <;> simp [hneg, hQp, hQn]
  have hNeg' : (Neg : ℝ) = ∑ i : Fin nb, if coordNeg l i then (Qp i : ℝ) else Qn i := by
    rw [hNeg, Finset.sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hneg : coordNeg l i = true <;> simp [hneg, hQp, hQn]
  have hsum : |2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) * u ^ N) -
      ((Pos : ℝ) - Neg)| ≤ 2 ^ (nb + 1) := by
    have e₁ : 2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) * u ^ N) - ((Pos : ℝ) - Neg) =
        ∑ i : Fin nb, (2 ^ (e + nb + 3) * c i * γ i * u ^ N -
          (if coordNeg l i then (Qn i : ℝ) - Qp i else (Qp i : ℝ) - Qn i)) := by
      rw [hPos', hNeg', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hneg : coordNeg l i = true
      · simp only [if_pos hneg]
        ring
      · simp only [if_neg hneg]
        ring
    rw [e₁]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    have : (nb : ℝ) ≤ 2 ^ nb := by exact_mod_cast (Nat.lt_two_pow_self (n := nb)).le
    linarith
  -- the hypothesis, multiplied by `2 ^ (e + nb + 3)`
  have hhyp : |(2 : ℝ) ^ (e + nb + 3) - 2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) *
      u ^ N) - 2 ^ (nb + 2 + 2) * g| ≤ 2 ^ (nb + 1) := by
    have e₁ : (2 : ℝ) ^ (e + nb + 3) - 2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) *
        u ^ N) - 2 ^ (nb + 2 + 2) * g = 2 ^ (e + nb + 3) *
          ((1 - (∑ i : Fin nb, c i * γ i) * u ^ N) - 2 * g / 2 ^ e) := by
      have : (2 : ℝ) ^ (e + nb + 3) = 2 ^ e * 2 ^ (nb + 3) := by ring
      rw [this]
      field_simp
      ring
    rw [e₁, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (e + nb + 3))]
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ (e + nb + 3))
    refine h'.trans (le_of_eq ?_)
    have : (2 : ℝ) ^ (e + nb + 3) = 2 ^ (e + 2) * 2 ^ (nb + 1) := by ring
    rw [this]
    field_simp
  have hfinal : |((2 : ℝ) ^ (e + nb + 3) + Neg - Pos) - 2 ^ (nb + 2 + 2) * g| ≤ 2 ^ (nb + 2) := by
    have e₁ : ((2 : ℝ) ^ (e + nb + 3) + Neg - Pos) - 2 ^ (nb + 2 + 2) * g =
        ((2 : ℝ) ^ (e + nb + 3) - 2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) * u ^ N) -
          2 ^ (nb + 2 + 2) * g) + (2 ^ (e + nb + 3) * ((∑ i : Fin nb, c i * γ i) * u ^ N) -
            ((Pos : ℝ) - Neg)) := by ring
    rw [e₁]
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) ^ (nb + 2) = 2 ^ (nb + 1) + 2 ^ (nb + 1) := by ring
    rw [this]
    exact add_le_add hhyp hsum
  exact div_two_pow_eq_of_abs_sub_le hfinal

/-- **The decoder is correct.** Let the numerators `cp t`, `cn t` give dyadic approximations
of the cosines `cos(π t / (2 r))`, `t < 4 r`, and, for `t = 4 r`, of `1 / d`,
`d = 2 cos(π / r)`. If one minus the sum of the rational numbers `c i` times their cosines,
divided by `d ^ N`, lies within `1 / 2 ^ (e + 2)` of `2 g / 2 ^ e`, then the decoder returns
`g` on the list of the `c i`. -/
theorem decode_eq {r : ℕ} (hr : 3 ≤ r) {nb ε : ℕ} {cp cn : ℕ → ℕ → ℕ}
    (hc : ∀ t ≤ 4 * r, ∀ L : ℕ,
      |(if t < 4 * r then Real.cos (Real.pi / (2 * r) * t)
          else (2 * Real.cos (Real.pi / r))⁻¹) - ((cp t L : ℝ) - cn t L) / 2 ^ (ε + L)| ≤
        2 / 2 ^ (ε + L))
    (c : Fin nb → ℚ) (N E e g : ℕ)
    (h : |(1 - (∑ i : Fin nb, (c i : ℝ) * Real.cos (Real.pi / (2 * r) * cosIndex r N E i)) *
        ((2 * Real.cos (Real.pi / r))⁻¹) ^ N) - 2 * g / 2 ^ e| ≤ 1 / 2 ^ (e + 2)) :
    decode r nb ε cp cn (coordList c) N E e = g := by
  refine decode_eq_of_list hr hc (coordList c) (fun i => (c i : ℝ)) (fun i => ?_) (fun i => ?_)
    N E e g h
  · rw [coordDen_coordList]
    exact (c i).den_pos
  · rw [coordNeg_coordList, coordNum_coordList, coordDen_coordList]
    by_cases hneg : (c i).num < 0
    · rw [if_pos (decide_eq_true hneg)]
      exact ratCast_eq_neg_of_num_neg _ hneg
    · rw [if_neg (by simpa using hneg)]
      exact ratCast_eq_of_num_nonneg _ hneg

/-- The cosines `cos(π t / (2 r))` and the inverse of `2 cos(π / r)` are algebraic. -/
theorem isAlgebraic_decode_constant (r t : ℕ) :
    IsAlgebraic ℤ (if t < 4 * r then Real.cos (Real.pi / (2 * r) * t)
      else (2 * Real.cos (Real.pi / r))⁻¹) := by
  split_ifs
  · have h := Real.isAlgebraic_cos_rat_mul_pi ((t : ℚ) / (2 * r))
    have e : (((t : ℚ) / (2 * r) : ℚ) : ℝ) * Real.pi = Real.pi / (2 * r) * t := by
      push_cast
      ring
    rwa [e] at h
  · exact (JonesApproximation.isAlgebraic_two_mul_cos r).inv

/-- **Decoding.** Let `nb` be the number of coordinates. Some function computed in polynomial
time finds the number `g` from the numerators (absolute value and sign) and the denominators
of rational numbers `c i` and the numbers `N`, `E` and `e` in unary, as soon as
`∑ c i e ^ (π i i / r)` lies within `d ^ N / 2 ^ (e + 2)` of
`d ^ N (-1) ^ N ζ ^ E (1 - 2 g / 2 ^ e)`, where `d = 2 cos(π / r)` and
`ζ = e ^ (π i / (2 r))`. -/
theorem exists_polyTime_decode {r : ℕ} (hr : 3 ≤ r) (nb : ℕ) :
    ∃ dec : List (ℕ × Bool) → ℕ → ℕ → ℕ → ℕ,
      PolyTime (fun p : List (ℕ × Bool) × List Unit × List Unit × List Unit =>
        dec p.1 p.2.1.length p.2.2.1.length p.2.2.2.length) ∧
      ∀ (c : Fin nb → ℚ) (N E e g : ℕ), g ≤ 2 ^ e →
        ‖(∑ i : Fin nb, (c i : ℂ) * Complex.exp (Real.pi * Complex.I / r) ^ (i : ℕ)) -
            ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ N * (-1) ^ N *
              Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E *
              (1 - 2 * ((g : ℂ) / 2 ^ e))‖ ≤
          (2 * Real.cos (Real.pi / r)) ^ N / 2 ^ (e + 2) →
        dec ((List.finRange nb).flatMap fun i =>
            [((c i).num.natAbs, decide ((c i).num < 0)), ((c i).den, false)]) N E e = g := by
  obtain ⟨e₀, h⟩ := exists_polyTime_numerators_family
    (fun t => if t < 4 * r then Real.cos (Real.pi / (2 * r) * t)
      else (2 * Real.cos (Real.pi / r))⁻¹) (4 * r) fun t _ => isAlgebraic_decode_constant r t
  obtain ⟨cp, cn, hc⟩ := h e₀ le_rfl
  refine ⟨decode r nb e₀ cp cn, polyTime_decode (by omega) nb e₀ (fun t ht => (hc t ht).1)
    (fun t ht => (hc t ht).2.1), fun c N E e g _ hnorm => ?_⟩
  exact decode_eq hr (fun t ht => (hc t ht).2.2) c N E e g
    (abs_one_sub_sum_cos_le hr c N E e g hnorm)

end JonesCounting
