/-
The double bracket behind the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The double bracket of the gap formulas

Each crossing number of two gaps is a sum over their end points, and each end point belongs to a
letter.  So Goldman's bracket of two words is a sum over pairs of letters, which is the class map
applied to a double bracket: a map `κ` of two elements of the free group with values in the pairs
of elements, a derivation in each variable.

## Main definitions and results

* `GoldmanTuraev.Gap.doubleBracket`: `κ`.
* `GoldmanTuraev.Gap.doubleBracket_mul_left`, `GoldmanTuraev.Gap.doubleBracket_mul_right`,
  `GoldmanTuraev.Gap.doubleBracket_swap`: its rules.
-/

open FreeGroup (of mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- The element of a letter. -/
abbrev letter (l : Letter n) : FreeGroup (Fin n) := FreeGroup.mk [l]

/-- Half a sign, in the field. -/
def halfSign (t : ℤ) : K := (SignType.sign t : ℤ) / 2

/-- Formal sums of pairs of elements. -/
abbrev Pairs (n : ℕ) : Type _ := FreeGroup (Fin n) × FreeGroup (Fin n) →₀ K

variable {α β γ : Type*}

/-- The linear extension of a map of index sets. -/
abbrev push (f : α → β) : (α →₀ K) →ₗ[K] (β →₀ K) := Finsupp.lmapDomain K K f

theorem push_single (f : α → β) (a : α) (c : K) :
    push K f (Finsupp.single a c) = Finsupp.single (f a) c := Finsupp.mapDomain_single

theorem push_push (g : β → γ) (f : α → β) (u : α →₀ K) :
    push K g (push K f u) = push K (g ∘ f) u := Finsupp.mapDomain_comp.symm

theorem push_id (f : α → α) (hf : ∀ a, f a = a) (u : α →₀ K) : push K f u = u := by
  rw [show f = id from funext hf]
  exact Finsupp.mapDomain_id

/-- Multiplication of the first entry from the left. -/
def outL (a : FreeGroup (Fin n)) :
    FreeGroup (Fin n) × FreeGroup (Fin n) → FreeGroup (Fin n) × FreeGroup (Fin n) :=
  fun z => (a * z.1, z.2)

/-- Multiplication of the second entry from the right. -/
def outR (a : FreeGroup (Fin n)) :
    FreeGroup (Fin n) × FreeGroup (Fin n) → FreeGroup (Fin n) × FreeGroup (Fin n) :=
  fun z => (z.1, z.2 * a)

/-- Multiplication of the second entry from the left. -/
def inL (a : FreeGroup (Fin n)) :
    FreeGroup (Fin n) × FreeGroup (Fin n) → FreeGroup (Fin n) × FreeGroup (Fin n) :=
  fun z => (z.1, a * z.2)

/-- Multiplication of the first entry from the right. -/
def inR (a : FreeGroup (Fin n)) :
    FreeGroup (Fin n) × FreeGroup (Fin n) → FreeGroup (Fin n) × FreeGroup (Fin n) :=
  fun z => (z.1 * a, z.2)

/-- The double bracket of two letters: one term for each pair of their sides. -/
def letterBracket (x y : Letter n) : Pairs K n :=
  -(halfSign K (exit y - exit x) • Finsupp.single (letter x, letter y) 1) +
    halfSign K (entry y - exit x) • Finsupp.single (letter x * letter y, 1) 1 +
    halfSign K (exit y - entry x) • Finsupp.single (1, letter y * letter x) 1 -
    halfSign K (entry y - entry x) • Finsupp.single (letter y, letter x) 1

/-- The double bracket of a letter and a word. -/
def letterWordBracket (x : Letter n) : List (Letter n) → Pairs K n
  | [] => 0
  | y :: v => push K (inR (mk v)) (letterBracket K x y) +
      push K (inL (letter y)) (letterWordBracket x v)

/-- The double bracket of two words. -/
def wordBracket : List (Letter n) → List (Letter n) → Pairs K n
  | [], _ => 0
  | x :: w, v => push K (outR (mk w)) (letterWordBracket K x v) +
      push K (outL (letter x)) (wordBracket w v)

/-- The double bracket of two elements. -/
def doubleBracket (a b : FreeGroup (Fin n)) : Pairs K n :=
  wordBracket K a.toWord b.toWord

variable {K}

theorem halfSign_neg (t : ℤ) : halfSign K (-t) = -halfSign K t := by
  rw [halfSign, halfSign, Left.sign_neg, SignType.coe_neg, Int.cast_neg, neg_div]

theorem halfSign_zero : halfSign K 0 = 0 := by simp [halfSign]

theorem halfSign_of_pos {t : ℤ} (h : 0 < t) : halfSign K t = 1 / 2 := by
  simp [halfSign, sign_pos h]

theorem halfSign_of_neg {t : ℤ} (h : t < 0) : halfSign K t = -(1 / 2) := by
  rw [← neg_neg t, halfSign_neg, halfSign_of_pos (by omega)]

theorem letter_inv (i : Fin n) (b : Bool) : (letter (i, b))⁻¹ = letter (i, !b) := by
  simp [letter, FreeGroup.inv_mk, FreeGroup.invRev]

theorem mk_cons (x : Letter n) (w : List (Letter n)) :
    (mk (x :: w) : FreeGroup (Fin n)) = letter x * mk w := by
  rw [letter, FreeGroup.mul_mk]
  rfl

theorem mk_nil : (mk [] : FreeGroup (Fin n)) = 1 := rfl

/-- The double bracket of letters is skew. -/
theorem letterBracket_swap (x y : Letter n) :
    letterBracket K y x = -push K Prod.swap (letterBracket K x y) := by
  simp only [letterBracket, map_add, map_sub, map_neg, map_smul, push_single, Prod.swap_prod_mk]
  rw [← neg_sub (exit y) (exit x), ← neg_sub (exit y) (entry x), ← neg_sub (entry y) (exit x),
    ← neg_sub (entry y) (entry x), halfSign_neg, halfSign_neg, halfSign_neg, halfSign_neg]
  module

theorem letterWordBracket_append (x : Letter n) (u v : List (Letter n)) :
    letterWordBracket K x (u ++ v) = push K (inR (mk v)) (letterWordBracket K x u) +
      push K (inL (mk u)) (letterWordBracket K x v) := by
  induction u with
  | nil =>
    rw [List.nil_append, letterWordBracket, map_zero, zero_add,
      push_id K _ fun z => by simp [inL, mk_nil]]
  | cons y u ih =>
    rw [List.cons_append, letterWordBracket, letterWordBracket, ih, map_add, map_add]
    simp only [push_push, Function.comp_def, inL, inR, mk_cons y u, ← FreeGroup.mul_mk, mul_assoc]
    unfold inL inR
    simp only [mul_assoc]
    abel

theorem wordBracket_nil_right (w : List (Letter n)) : wordBracket K w [] = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [wordBracket, letterWordBracket, ih, map_zero, map_zero, add_zero]

theorem wordBracket_append_left (u w v : List (Letter n)) :
    wordBracket K (u ++ w) v = push K (outR (mk w)) (wordBracket K u v) +
      push K (outL (mk u)) (wordBracket K w v) := by
  induction u with
  | nil =>
    rw [List.nil_append, wordBracket, map_zero, zero_add,
      push_id K _ fun z => by simp [outL, mk_nil]]
  | cons x u ih =>
    rw [List.cons_append, wordBracket, wordBracket, ih, map_add, map_add]
    simp only [push_push, Function.comp_def, outL, outR, mk_cons x u, ← FreeGroup.mul_mk, mul_assoc]
    unfold outL outR
    simp only [mul_assoc]
    abel

theorem wordBracket_append_right (w u v : List (Letter n)) :
    wordBracket K w (u ++ v) = push K (inR (mk v)) (wordBracket K w u) +
      push K (inL (mk u)) (wordBracket K w v) := by
  induction w with
  | nil => simp [wordBracket]
  | cons x w ih =>
    rw [wordBracket, wordBracket, wordBracket, ih, letterWordBracket_append]
    simp only [map_add, push_push, Function.comp_def, outL, outR, inL, inR, mul_assoc]
    abel

theorem wordBracket_singleton (x y : Letter n) : wordBracket K [x] [y] = letterBracket K x y := by
  rw [wordBracket, wordBracket, map_zero, add_zero, letterWordBracket, letterWordBracket, map_zero,
    add_zero, push_push, push_id K _ fun z => by simp [inR, outR, mk_nil]]

/-- The double bracket of words is skew. -/
theorem wordBracket_swap (w v : List (Letter n)) :
    wordBracket K v w = -push K Prod.swap (wordBracket K w v) := by
  induction w with
  | nil => rw [wordBracket_nil_right, wordBracket, map_zero, neg_zero]
  | cons x w ih =>
    rw [show x :: w = [x] ++ w from rfl, wordBracket_append_right, wordBracket_append_left, ih,
      map_add, map_neg]
    have h1 : ∀ v, wordBracket K v [x] = -push K Prod.swap (wordBracket K [x] v) := fun v => by
      induction v with
      | nil => rw [wordBracket_nil_right, wordBracket, map_zero, neg_zero]
      | cons y v ihv =>
        rw [show y :: v = [y] ++ v from rfl, wordBracket_append_left, wordBracket_append_right,
          ihv, wordBracket_singleton, wordBracket_singleton, letterBracket_swap x y]
        simp only [map_add, map_neg, push_push, Function.comp_def, outL, outR, inL, inR,
          Prod.swap]
        abel
    rw [h1 v]
    simp only [map_neg, push_push, Function.comp_def, outL, outR, inL, inR, Prod.swap]
    abel

theorem halfSign_sides {i j : Fin n} (hij : i ≠ j) (b c : Bool) :
    halfSign K (exit (j, c) - exit (i, b)) = halfSign K ((j : ℤ) - i) ∧
      halfSign K (entry (j, c) - exit (i, b)) = halfSign K ((j : ℤ) - i) ∧
      halfSign K (exit (j, c) - entry (i, b)) = halfSign K ((j : ℤ) - i) ∧
      halfSign K (entry (j, c) - entry (i, b)) = halfSign K ((j : ℤ) - i) := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · simp only [entry, exit]
    cases b <;> cases c <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
      rw [halfSign_of_pos, halfSign_of_pos] <;> omega
  · simp only [entry, exit]
    cases b <;> cases c <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
      rw [halfSign_of_neg, halfSign_of_neg] <;> omega

/-- The double bracket of letters of different rays. -/
theorem letterBracket_of_ne {i j : Fin n} (hij : i ≠ j) (b c : Bool) :
    letterBracket K (i, b) (j, c) = halfSign K ((j : ℤ) - i) •
      (-Finsupp.single (letter (i, b), letter (j, c)) 1 +
        Finsupp.single (letter (i, b) * letter (j, c), 1) 1 +
        Finsupp.single (1, letter (j, c) * letter (i, b)) 1 -
        Finsupp.single (letter (j, c), letter (i, b)) 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := halfSign_sides (K := K) hij b c
  rw [letterBracket, h1, h2, h3, h4]
  module

/-- A cancelling pair of letters has no double bracket with a letter. -/
theorem push_letterBracket_cancel (i : Fin n) (b : Bool) (y : Letter n) :
    push K (outR (letter (i, !b))) (letterBracket K (i, b) y) +
      push K (outL (letter (i, b))) (letterBracket K (i, !b) y) = 0 := by
  obtain ⟨j, c⟩ := y
  by_cases hij : i = j
  · subst hij
    have hf : letter (i, false) = (letter (i, true))⁻¹ := (letter_inv i true).symm
    cases b <;> cases c <;>
      simp only [letterBracket, entry, exit, Bool.not_true, Bool.not_false, hf, map_add, map_sub,
        map_neg, map_smul, push_single, outL, outR, mul_inv_cancel, inv_mul_cancel, mul_one,
        one_mul, mul_inv_cancel_right, mul_inv_cancel_left, inv_mul_cancel_left,
        inv_mul_cancel_right] <;>
      simp [halfSign] <;> module
  · rw [letterBracket_of_ne hij, letterBracket_of_ne hij]
    simp only [show letter (i, !b) = (letter (i, b))⁻¹ from (letter_inv i b).symm,
      map_add, map_sub, map_neg, map_smul, push_single, outL, outR, mul_inv_cancel,
      mul_one, one_mul, mul_inv_cancel_left, mul_assoc]
    module

theorem letterWordBracket_cancel (i : Fin n) (b : Bool) (v : List (Letter n)) :
    wordBracket K [(i, b), (i, !b)] v = 0 := by
  induction v with
  | nil => exact wordBracket_nil_right _
  | cons y v ih =>
    rw [show y :: v = [y] ++ v from rfl, wordBracket_append_right, ih, map_zero, add_zero,
      show [(i, b), (i, !b)] = [(i, b)] ++ [(i, !b)] from rfl, wordBracket_append_left,
      wordBracket_singleton, wordBracket_singleton]
    exact (congrArg _ (push_letterBracket_cancel i b y)).trans (map_zero _)

/-- A reduction step does not change the double bracket. -/
theorem wordBracket_step {w w' : List (Letter n)} (h : FreeGroup.Red.Step w w')
    (v : List (Letter n)) : wordBracket K w v = wordBracket K w' v := by
  obtain @⟨L₁, L₂, i, b⟩ := h
  rw [show L₁ ++ (i, b) :: (i, !b) :: L₂ = L₁ ++ ([(i, b), (i, !b)] ++ L₂) from rfl,
    wordBracket_append_left, wordBracket_append_left L₁ L₂,
    wordBracket_append_left [(i, b), (i, !b)], letterWordBracket_cancel, map_zero, zero_add]
  have h1 : (mk [(i, b), (i, !b)] : FreeGroup (Fin n)) = 1 := by
    rw [mk_cons, ← letter, ← letter_inv, mul_inv_cancel]
  rw [← FreeGroup.mul_mk, h1, one_mul, push_id K (outL (1 : FreeGroup (Fin n))) fun z => by
    simp [outL]]

theorem wordBracket_red {w w' : List (Letter n)} (h : FreeGroup.Red w w')
    (v : List (Letter n)) : wordBracket K w v = wordBracket K w' v := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (wordBracket_step h v)

/-- The double bracket on representatives. -/
theorem doubleBracket_mk (w v : List (Letter n)) :
    doubleBracket K (mk w) (mk v) = wordBracket K w v := by
  rw [doubleBracket, FreeGroup.toWord_mk, FreeGroup.toWord_mk,
    ← wordBracket_red FreeGroup.reduce.red, wordBracket_swap (K := K) (FreeGroup.reduce v) w,
    ← wordBracket_red FreeGroup.reduce.red, ← wordBracket_swap]

/-- **Skewness.** -/
theorem doubleBracket_swap (a b : FreeGroup (Fin n)) :
    doubleBracket K b a = -push K Prod.swap (doubleBracket K a b) :=
  wordBracket_swap _ _

/-- **The left product rule.** -/
theorem doubleBracket_mul_left (a b c : FreeGroup (Fin n)) :
    doubleBracket K (a * b) c = push K (outR b) (doubleBracket K a c) +
      push K (outL a) (doubleBracket K b c) := by
  rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b),
    ← FreeGroup.mk_toWord (x := c), FreeGroup.mul_mk, doubleBracket_mk, doubleBracket_mk,
    doubleBracket_mk, wordBracket_append_left]

/-- **The right product rule.** -/
theorem doubleBracket_mul_right (a b c : FreeGroup (Fin n)) :
    doubleBracket K a (b * c) = push K (inR c) (doubleBracket K a b) +
      push K (inL b) (doubleBracket K a c) := by
  rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b),
    ← FreeGroup.mk_toWord (x := c), FreeGroup.mul_mk, doubleBracket_mk, doubleBracket_mk,
    doubleBracket_mk, wordBracket_append_right]

theorem doubleBracket_one_left (a : FreeGroup (Fin n)) : doubleBracket K 1 a = 0 := by
  rw [← FreeGroup.mk_toWord (x := a), ← mk_nil, doubleBracket_mk]
  rfl

/-- The double bracket of an inverse. -/
theorem doubleBracket_inv_left (a c : FreeGroup (Fin n)) :
    doubleBracket K a⁻¹ c = -push K (outL a⁻¹ ∘ outR a⁻¹) (doubleBracket K a c) := by
  have h := doubleBracket_mul_left (K := K) a a⁻¹ c
  rw [mul_inv_cancel, doubleBracket_one_left] at h
  have h' := congrArg (push K (outL a⁻¹)) h.symm
  rw [map_add, map_zero, push_push, push_push, push_id K (outL a⁻¹ ∘ outL a) fun z => by
    simp [outL]] at h'
  exact eq_neg_of_add_eq_zero_right h'

/-- The double bracket of two generators on the same ray. -/
theorem doubleBracket_of_self (i : Fin n) :
    doubleBracket K (of i) (of i) = (1 / 2 : K) •
      (-Finsupp.single (of i * of i, 1) 1 + Finsupp.single (1, of i * of i) 1) := by
  rw [show (of i : FreeGroup (Fin n)) = mk [(i, true)] from rfl, doubleBracket_mk,
    wordBracket_singleton, letterBracket,
    show exit (i, true) - exit (i, true) = 0 by ring,
    show entry (i, true) - entry (i, true) = 0 by ring,
    show entry (i, true) - exit (i, true) = -1 by simp [entry, exit],
    show exit (i, true) - entry (i, true) = 1 by simp [entry, exit], halfSign_zero, halfSign_neg,
    halfSign_of_pos one_pos]
  module

/-- The double bracket of generators on different rays. -/
theorem doubleBracket_of_ne {i j : Fin n} (hij : i ≠ j) :
    doubleBracket K (of i) (of j) = halfSign K ((j : ℤ) - i) •
      (-Finsupp.single (of i, of j) 1 + Finsupp.single (of i * of j, 1) 1 +
        Finsupp.single (1, of j * of i) 1 - Finsupp.single (of j, of i) 1) := by
  rw [show doubleBracket K (of i) (of j) = doubleBracket K (mk [(i, true)]) (mk [(j, true)]) from
    rfl, doubleBracket_mk, wordBracket_singleton, letterBracket_of_ne hij]
  rfl

end GoldmanTuraev.Gap

end
