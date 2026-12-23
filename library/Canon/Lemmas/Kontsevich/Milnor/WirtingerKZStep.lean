/-
The integral operator of the Wirtinger–KZ system of a string picture and its fixed point.
-/
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integral form of the Wirtinger–KZ system

Integrating the Wirtinger–KZ system of a string picture along a string, from its top end, turns
it into a fixed point equation `Θ = kzStep Θ`: the value on an edge at a height is the variable
of the string plus the integrals of the right-hand side over the edges before it and over the
part of the edge already run through.  The coefficient of a word in a commutator of two series
without constant term only involves the coefficients of shorter words, so that iterating the
operator from zero the coefficient of a word of length `n` no longer changes after `n` steps:
the limit `kzSol` is a fixed point.  No condition on the picture is used here; in general the
integrals need not converge and `kzSol` is only a formal solution.

## Main definitions and statements

* `Kontsevich.Milnor.wordBracket_eq_sum_Ioo`: the commutator of two series without constant
  term, in terms of the proper cuts of the word.
* `StringPicture.startLevel`, `StringPicture.before`: the end at which an edge starts, and the
  edges before an edge on its string.
* `StringPicture.solRate`, `StringPicture.kzStep`: the right-hand side of the system cut off
  outside the heights of the edge, and the integral operator.
* `StringPicture.kzSol`, `StringPicture.kzStep_kzSol`: the fixed point.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ}

/-! ### Commutators and proper cuts -/

/-- The two parts of a proper cut of a word are shorter than the word and not empty. -/
theorem length_take_drop_of_mem_Ioo {w : List (Fin m)} {i : ℕ} (hi : i ∈ Finset.Ioo 0 w.length) :
    (0 < (w.take i).length ∧ (w.take i).length < w.length) ∧
      0 < (w.drop i).length ∧ (w.drop i).length < w.length := by
  rw [Finset.mem_Ioo] at hi
  rw [List.length_take, List.length_drop]
  omega

/-- The coefficient of a word in the commutator of two series without constant term is a sum
over the proper cuts of the word. -/
theorem wordBracket_eq_sum_Ioo {x y : List (Fin m) → ℂ} (hx : x [] = 0) (hy : y [] = 0)
    (w : List (Fin m)) :
    wordBracket x y w = ∑ i ∈ Finset.Ioo 0 w.length,
      (x (w.take i) * y (w.drop i) - y (w.take i) * x (w.drop i)) := by
  unfold wordBracket wordMul
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (fun i hi => ?_) fun i hi hni => ?_
  · rw [Finset.mem_Ioo] at hi
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hi
    rw [Finset.mem_Ioo] at hni
    have h : i = 0 ∨ i = w.length := by omega
    rcases h with rfl | rfl
    · rw [List.take_zero, hx, hy, zero_mul, zero_mul, sub_zero]
    · rw [List.drop_length, hx, hy, mul_zero, mul_zero, sub_zero]

/-- The commutator of two series has no constant term. -/
theorem wordBracket_nil (x y : List (Fin m) → ℂ) : wordBracket x y [] = 0 := by
  simp [wordBracket, wordMul, mul_comm]

/-- The coefficient of a word in the commutator of two series without constant term only
depends on the coefficients of the shorter words. -/
theorem wordBracket_congr {x y x' y' : List (Fin m) → ℂ} (hx : x [] = 0) (hy : y [] = 0)
    (hx' : x' [] = 0) (hy' : y' [] = 0) {w : List (Fin m)}
    (h : ∀ u : List (Fin m), u.length < w.length → x u = x' u ∧ y u = y' u) :
    wordBracket x y w = wordBracket x' y' w := by
  rw [wordBracket_eq_sum_Ioo hx hy, wordBracket_eq_sum_Ioo hx' hy']
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨⟨-, h1⟩, -, h2⟩ := length_take_drop_of_mem_Ioo hi
  rw [(h _ h1).1, (h _ h1).2, (h _ h2).1, (h _ h2).2]

/-- A bound of the coefficient of a word in the commutator of two series without constant term
by a bound of the terms of its proper cuts. -/
theorem norm_wordBracket_le_of_cuts {x y : List (Fin m) → ℂ} (hx : x [] = 0) (hy : y [] = 0)
    {w : List (Fin m)} {n : ℕ} (hn : w.length ≤ n) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ i ∈ Finset.Ioo 0 w.length,
      ‖x (w.take i) * y (w.drop i) - y (w.take i) * x (w.drop i)‖ ≤ T) :
    ‖wordBracket x y w‖ ≤ n * T := by
  rw [wordBracket_eq_sum_Ioo hx hy]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
  refine mul_le_mul_of_nonneg_right ?_ hT
  exact_mod_cast (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

/-- A bound of the commutator of two series without constant term whose coefficients on the
shorter words are at most `K`. -/
theorem norm_wordBracket_le {x y : List (Fin m) → ℂ} (hx : x [] = 0) (hy : y [] = 0)
    {w : List (Fin m)} {n : ℕ} (hn : w.length ≤ n) {K : ℝ} (hK : 0 ≤ K)
    (hxK : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → ‖x u‖ ≤ K)
    (hyK : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → ‖y u‖ ≤ K) :
    ‖wordBracket x y w‖ ≤ n * (2 * K ^ 2) := by
  refine norm_wordBracket_le_of_cuts hx hy hn (by positivity) fun i hi => ?_
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := length_take_drop_of_mem_Ioo hi
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have e1 := mul_le_mul (hxK _ h0 h1) (hyK _ h2 h3) (norm_nonneg _) hK
  have e2 := mul_le_mul (hyK _ h0 h1) (hxK _ h2 h3) (norm_nonneg _) hK
  nlinarith

/-- A bound of the commutator of two series without constant term whose coefficients on the
shorter words are at most `K` and differ by at most `δ`. -/
theorem norm_wordBracket_le_of_sub {x y : List (Fin m) → ℂ} (hx : x [] = 0) (hy : y [] = 0)
    {w : List (Fin m)} {n : ℕ} (hn : w.length ≤ n) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hxK : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → ‖x u‖ ≤ K)
    (hxy : ∀ u : List (Fin m), 0 < u.length → u.length < w.length → ‖x u - y u‖ ≤ δ) :
    ‖wordBracket x y w‖ ≤ n * (2 * K * δ) := by
  refine norm_wordBracket_le_of_cuts hx hy hn (by positivity) fun i hi => ?_
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := length_take_drop_of_mem_Ioo hi
  have e : x (w.take i) * y (w.drop i) - y (w.take i) * x (w.drop i) =
      (x (w.take i) - y (w.take i)) * x (w.drop i) -
        x (w.take i) * (x (w.drop i) - y (w.drop i)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have e1 := mul_le_mul (hxy _ h0 h1) (hxK _ h2 h3) (norm_nonneg _) hδ
  have e2 := mul_le_mul (hxK _ h0 h1) (hxy _ h2 h3) (norm_nonneg _) hK
  nlinarith

namespace StringPicture

open Invariance

variable (N : StringPicture m)

/-! ### The integral operator -/

/-- The end of the interval of heights at which an edge starts, when its string is run through
from its top end: the lower end of an ascending edge and the upper end of a descending edge. -/
def startLevel (e : Fin N.c) : ℝ := if N.up e then N.lo e else N.hi e

/-- The edges before the edge `e` on its string. -/
def before (e : Fin N.c) : Finset (Fin N.c) :=
  Finset.univ.filter fun e' => e' < e ∧ N.strand e' = N.strand e

open Classical in
/-- The right-hand side of the Wirtinger–KZ system on the edge `e`, cut off outside the heights
of the edge. -/
def solRate (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (s : ℝ) (w : List (Fin m)) : ℂ :=
  if N.Alive e s then N.kzRate Θ e s w else 0

/-- The integral operator of the Wirtinger–KZ system: the variable of the string of the edge,
plus the integrals of the right-hand side over the edges before the edge on its string, plus
its integral over the edge from its start to the height `t`. -/
def kzStep (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (t : ℝ) (w : List (Fin m)) : ℂ :=
  wordGen (N.strand e) w
    + (∑ e' ∈ N.before e, ∫ s in N.startLevel e'..N.tipLevel e', N.solRate Θ e' s w)
    + ∫ s in N.startLevel e..t, N.solRate Θ e s w

/-- The iterates of the integral operator, from zero. -/
def kzIter : ℕ → Fin N.c → ℝ → List (Fin m) → ℂ
  | 0 => fun _ _ _ => 0
  | k + 1 => N.kzStep (kzIter k)

/-- The fixed point of the integral operator of the Wirtinger–KZ system: the coefficient of a
word of length `n` is its coefficient in the `n`-th iterate of the operator. -/
def kzSol (e : Fin N.c) (t : ℝ) (w : List (Fin m)) : ℂ := N.kzIter w.length e t w

variable {N}

/-- The right-hand side of the Wirtinger–KZ system has no constant term. -/
theorem kzRate_nil (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (t : ℝ) :
    N.kzRate Θ e t [] = 0 := by
  simp [kzRate, wordBracket_nil]

/-- The coefficient of a word in the right-hand side of the Wirtinger–KZ system only depends on
the coefficients of the shorter words, for series without constant term. -/
theorem kzRate_congr {Θ Θ' : Fin N.c → ℝ → List (Fin m) → ℂ} (h0 : ∀ e t, Θ e t [] = 0)
    (h0' : ∀ e t, Θ' e t [] = 0) {w : List (Fin m)}
    (h : ∀ u : List (Fin m), u.length < w.length → ∀ e t, Θ e t u = Θ' e t u) (e : Fin N.c)
    (t : ℝ) : N.kzRate Θ e t w = N.kzRate Θ' e t w := by
  unfold kzRate
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [wordBracket_congr (h0 e t) (h0 f t) (h0' e t) (h0' f t) fun u hu => ⟨h u hu e t, h u hu f t⟩]

/-- The cut-off right-hand side of the Wirtinger–KZ system has no constant term. -/
theorem solRate_nil (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (s : ℝ) :
    N.solRate Θ e s [] = 0 := by
  simp [solRate, kzRate_nil]

/-- The coefficient of a word in the cut-off right-hand side of the Wirtinger–KZ system only
depends on the coefficients of the shorter words, for series without constant term. -/
theorem solRate_congr {Θ Θ' : Fin N.c → ℝ → List (Fin m) → ℂ} (h0 : ∀ e t, Θ e t [] = 0)
    (h0' : ∀ e t, Θ' e t [] = 0) {w : List (Fin m)}
    (h : ∀ u : List (Fin m), u.length < w.length → ∀ e t, Θ e t u = Θ' e t u) (e : Fin N.c)
    (s : ℝ) : N.solRate Θ e s w = N.solRate Θ' e s w := by
  unfold solRate
  rw [kzRate_congr h0 h0' h]

/-- The integral operator produces series without constant term. -/
theorem kzStep_nil (Θ : Fin N.c → ℝ → List (Fin m) → ℂ) (e : Fin N.c) (t : ℝ) :
    N.kzStep Θ e t [] = 0 := by
  simp [kzStep, solRate_nil, wordGen]

/-- The coefficient of a word in the image of the integral operator only depends on the
coefficients of the shorter words, for series without constant term. -/
theorem kzStep_congr {Θ Θ' : Fin N.c → ℝ → List (Fin m) → ℂ} (h0 : ∀ e t, Θ e t [] = 0)
    (h0' : ∀ e t, Θ' e t [] = 0) {w : List (Fin m)}
    (h : ∀ u : List (Fin m), u.length < w.length → ∀ e t, Θ e t u = Θ' e t u) (e : Fin N.c)
    (t : ℝ) : N.kzStep Θ e t w = N.kzStep Θ' e t w := by
  unfold kzStep
  simp only [solRate_congr h0 h0' h]

/-- The iterates of the integral operator have no constant term. -/
theorem kzIter_nil (k : ℕ) (e : Fin N.c) (t : ℝ) : N.kzIter k e t [] = 0 := by
  cases k with
  | zero => rfl
  | succ k => exact kzStep_nil _ e t

/-- The coefficient of a word of length `n` in the iterates of the integral operator does not
change after `n` steps. -/
theorem kzIter_eq_of_le : ∀ (n : ℕ) (w : List (Fin m)), w.length = n → ∀ k : ℕ, n ≤ k →
    ∀ (e : Fin N.c) (t : ℝ), N.kzIter k e t w = N.kzIter n e t w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw k hk e t
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff] at hw
      rw [hw, kzIter_nil, kzIter_nil]
    | succ l =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine kzStep_congr (fun e t => kzIter_nil _ e t) (fun e t => kzIter_nil _ e t)
        (fun u hu e t => ?_) e t
      rw [ih u.length (by omega) u rfl k' (by omega) e t,
        ih u.length (by omega) u rfl l (by omega) e t]

/-- The series `kzSol` have no constant term. -/
theorem kzSol_nil (e : Fin N.c) (t : ℝ) : N.kzSol e t [] = 0 := rfl

/-- The series `kzSol` are a fixed point of the integral operator of the Wirtinger–KZ system. -/
theorem kzStep_kzSol (e : Fin N.c) (t : ℝ) (w : List (Fin m)) :
    N.kzStep N.kzSol e t w = N.kzSol e t w := by
  cases w with
  | nil => rw [kzStep_nil, kzSol_nil]
  | cons a v =>
    refine kzStep_congr (fun e t => kzSol_nil e t) (fun e t => kzIter_nil _ e t)
      (fun u hu e t => ?_) e t
    rw [List.length_cons] at hu
    exact (kzIter_eq_of_le u.length u rfl v.length (by omega) e t).symm

end StringPicture

end Milnor

end Kontsevich

end
