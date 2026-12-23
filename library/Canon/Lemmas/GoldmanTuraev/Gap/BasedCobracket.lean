/-
The cobracket of based elements behind the gap formula, and both operations on classes.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.DoubleBracket
import Mathlib.Tactic.Group

/-!
# Bracket and cobracket of conjugacy classes

The crossings of two pieces of one word give a map of an element of the free group to sums of a
class and an element, whose value on a product is determined by those on the factors and the
double bracket.  Forgetting the base point and making it skew gives the cobracket; forgetting it
in the double bracket gives the bracket.  Both depend on conjugacy classes alone.

## Main definitions and results

* `GoldmanTuraev.Gap.basedCobracket`, `GoldmanTuraev.Gap.basedCobracket_mul`.
* `GoldmanTuraev.Gap.classBracket`, `GoldmanTuraev.Gap.classCobracket`: the operations on classes.
-/

open FreeGroup (of mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- Multiplication of the based entry from the left. -/
def loopL (a : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →
      ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) :=
  fun z => (z.1, a * z.2)

/-- Multiplication of the based entry from the right. -/
def loopR (a : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →
      ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) :=
  fun z => (z.1, z.2 * a)

/-- The second entry as a free loop beside the first. -/
def splitLoop (z : FreeGroup (Fin n) × FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) :=
  (ConjClasses.mk z.2, z.1)

/-- The based cobracket of a letter. -/
def letterCobracket (x : Letter n) : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  halfSign K (exit x - entry x) • (Finsupp.single (ConjClasses.mk (letter x), 1) 1 -
    Finsupp.single (ConjClasses.mk 1, letter x) 1)

/-- The based cobracket of a word. -/
def wordCobracket : List (Letter n) → (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K)
  | [] => 0
  | x :: w => push K (loopR (mk w)) (letterCobracket K x) +
      push K (loopL (letter x)) (wordCobracket w) + push K splitLoop (wordBracket K [x] w)

/-- The based cobracket of an element. -/
def basedCobracket (a : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  wordCobracket K a.toWord

/-- Forgetting the base point and making skew. -/
def skewClasses : (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) →ₗ[K]
    (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  push K (fun z => (z.1, ConjClasses.mk z.2)) - push K fun z => (ConjClasses.mk z.2, z.1)

variable {K}

theorem conjClasses_mk_mul_comm (a b : FreeGroup (Fin n)) :
    ConjClasses.mk (a * b) = ConjClasses.mk (b * a) :=
  ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨a⁻¹, by group⟩)

theorem push_congr {α β : Type*} {f g : α → β} (h : ∀ a, f a = g a) (u : α →₀ K) :
    push K f u = push K g u := by rw [funext h]

theorem wordCobracket_append (u w : List (Letter n)) :
    wordCobracket K (u ++ w) = push K (loopR (mk w)) (wordCobracket K u) +
      push K (loopL (mk u)) (wordCobracket K w) + push K splitLoop (wordBracket K u w) := by
  induction u with
  | nil =>
    rw [List.nil_append, wordCobracket, wordBracket, map_zero, map_zero, zero_add, add_zero,
      push_id K _ fun z => by simp [loopL, mk_nil]]
  | cons x u ih =>
    have hin : push K splitLoop (push K (inL (mk u)) (wordBracket K [x] w)) =
        push K splitLoop (push K (outR (mk u)) (wordBracket K [x] w)) := by
      rw [push_push, push_push]
      refine push_congr (K := K) (f := splitLoop ∘ inL (mk u)) (g := splitLoop ∘ outR (mk u))
        (fun z => Prod.ext ?_ rfl) _
      exact conjClasses_mk_mul_comm _ _
    rw [List.cons_append, wordCobracket, wordCobracket, ih, wordBracket_append_right,
      show x :: u = [x] ++ u from rfl, wordBracket_append_left]
    simp only [map_add]
    rw [hin]
    simp only [push_push, Function.comp_def]
    unfold loopL loopR outL outR inR splitLoop
    simp only [← FreeGroup.mul_mk, ← mul_assoc]
    abel

theorem halfSign_exit_sub_entry (i : Fin n) (b : Bool) :
    halfSign K (exit (i, b) - entry (i, b)) = if b then 1 / 2 else -(1 / 2) := by
  cases b
  · rw [show exit (i, false) - entry (i, false) = -1 by simp [entry, exit], halfSign_neg,
      halfSign_of_pos one_pos]
    rfl
  · rw [show exit (i, true) - entry (i, true) = 1 by simp [entry, exit], halfSign_of_pos one_pos]
    rfl

theorem wordCobracket_cancel (i : Fin n) (b : Bool) :
    wordCobracket K [(i, b), (i, !b)] = 0 := by
  have hf : (FreeGroup.mk [(i, false)] : FreeGroup (Fin n)) = (FreeGroup.mk [(i, true)])⁻¹ :=
    (letter_inv i true).symm
  rw [wordCobracket, wordCobracket, wordCobracket, letterCobracket, letterCobracket,
    halfSign_exit_sub_entry, halfSign_exit_sub_entry]
  cases b <;>
    simp only [wordBracket_singleton, wordBracket_nil_right,
      letterBracket, map_zero, add_zero, map_add, map_sub, map_neg,
      map_smul, push_single, loopL, loopR, splitLoop, mk_nil, letter, hf, Bool.not_true,
      Bool.not_false, mul_one, one_mul, inv_mul_cancel, mul_inv_cancel, Bool.false_eq_true,
      if_true, if_false, entry, exit] <;>
    simp only [sub_self, add_sub_cancel_left, sub_add_cancel_left, halfSign_zero, halfSign_neg,
      halfSign_of_pos one_pos] <;>
    module

theorem wordCobracket_step {w w' : List (Letter n)} (h : FreeGroup.Red.Step w w') :
    wordCobracket K w = wordCobracket K w' := by
  obtain @⟨L₁, L₂, i, b⟩ := h
  have h1 : (mk [(i, b), (i, !b)] : FreeGroup (Fin n)) = 1 := by
    rw [mk_cons, ← letter, ← letter_inv, mul_inv_cancel]
  rw [show L₁ ++ (i, b) :: (i, !b) :: L₂ = L₁ ++ ([(i, b), (i, !b)] ++ L₂) from rfl,
    wordCobracket_append, wordCobracket_append L₁ L₂, wordCobracket_append [(i, b), (i, !b)],
    wordCobracket_cancel, letterWordBracket_cancel, map_zero, map_zero, zero_add, add_zero,
    wordBracket_append_right, wordBracket_swap (K := K) [(i, b), (i, !b)] L₁,
    letterWordBracket_cancel, map_zero, neg_zero, map_zero, zero_add, ← FreeGroup.mul_mk, h1,
    one_mul, push_id K (loopL (1 : FreeGroup (Fin n))) fun z => by simp [loopL],
    push_id K (inL (1 : FreeGroup (Fin n))) fun z => by simp [inL]]

theorem wordCobracket_red {w w' : List (Letter n)} (h : FreeGroup.Red w w') :
    wordCobracket K w = wordCobracket K w' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (wordCobracket_step h)

/-- The based cobracket on representatives. -/
theorem basedCobracket_mk (w : List (Letter n)) :
    basedCobracket K (mk w) = wordCobracket K w := by
  rw [basedCobracket, FreeGroup.toWord_mk, ← wordCobracket_red FreeGroup.reduce.red]

/-- **The product rule of the based cobracket.** -/
theorem basedCobracket_mul (a b : FreeGroup (Fin n)) :
    basedCobracket K (a * b) = push K (loopR b) (basedCobracket K a) +
      push K (loopL a) (basedCobracket K b) + push K splitLoop (doubleBracket K a b) := by
  rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b), FreeGroup.mul_mk,
    basedCobracket_mk, basedCobracket_mk, basedCobracket_mk, doubleBracket_mk,
    wordCobracket_append]

theorem basedCobracket_one : basedCobracket K (1 : FreeGroup (Fin n)) = 0 := by
  rw [← mk_nil, basedCobracket_mk]
  rfl

theorem basedCobracket_of (i : Fin n) :
    basedCobracket K (of i) = (1 / 2 : K) • (Finsupp.single (ConjClasses.mk (of i), 1) 1 -
      Finsupp.single (ConjClasses.mk 1, of i) 1) := by
  rw [show (of i : FreeGroup (Fin n)) = mk [(i, true)] from rfl, basedCobracket_mk, wordCobracket,
    wordCobracket, wordBracket_nil_right, map_zero, map_zero, add_zero, add_zero,
    push_id K (loopR (mk [])) fun z => by simp [loopR, mk_nil], letterCobracket,
    halfSign_exit_sub_entry]
  rfl

theorem push_doubleBracket_mul_comm (a b c : FreeGroup (Fin n)) :
    push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K (a * b) c) =
      push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K (b * a) c) := by
  rw [doubleBracket_mul_left, doubleBracket_mul_left, map_add, map_add, push_push, push_push,
    push_push, push_push, add_comm]
  congr 1 <;> refine push_congr (fun z => ?_) _
  · show ConjClasses.mk (a * z.1 * z.2) = ConjClasses.mk (z.1 * (z.2 * a))
    rw [mul_assoc, conjClasses_mk_mul_comm, mul_assoc]
  · show ConjClasses.mk (z.1 * (z.2 * b)) = ConjClasses.mk (b * z.1 * z.2)
    rw [mul_assoc b, conjClasses_mk_mul_comm b, mul_assoc]

theorem push_doubleBracket_conj (a g c : FreeGroup (Fin n)) :
    push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K (g * a * g⁻¹) c) =
      push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K a c) := by
  rw [push_doubleBracket_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem push_doubleBracket_swap (a c : FreeGroup (Fin n)) :
    push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K c a) =
      -push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K a c) := by
  rw [doubleBracket_swap, map_neg, push_push]
  exact congrArg Neg.neg (push_congr (fun z => conjClasses_mk_mul_comm _ _) _)

theorem skewClasses_mul_comm (a b : FreeGroup (Fin n)) :
    skewClasses K (basedCobracket K (a * b)) = skewClasses K (basedCobracket K (b * a)) := by
  have hLR : ∀ (c : FreeGroup (Fin n))
      (u : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K),
      skewClasses K (push K (loopL c) u) = skewClasses K (push K (loopR c) u) := fun c u => by
    simp only [skewClasses, LinearMap.sub_apply, push_push]
    congr 1 <;> refine push_congr (fun z => ?_) u <;>
      simp only [Function.comp_apply, loopL, loopR, conjClasses_mk_mul_comm c]
  have hsplit : skewClasses K (push K splitLoop (doubleBracket K b a)) =
      skewClasses K (push K splitLoop (doubleBracket K a b)) := by
    rw [doubleBracket_swap]
    simp only [map_neg, skewClasses, LinearMap.sub_apply, push_push, neg_sub]
    rfl
  rw [basedCobracket_mul, basedCobracket_mul, map_add, map_add, map_add, map_add, hLR, hLR, hsplit]
  abel

variable (K)

/-- Goldman's bracket of two classes. -/
def classBracket : ConjClasses (FreeGroup (Fin n)) → ConjClasses (FreeGroup (Fin n)) →
    (ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  Quotient.lift₂ (fun a c => push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K a c))
    fun a c a' c' h h' => by
      obtain ⟨g, rfl⟩ := isConj_iff.1 h
      obtain ⟨k, rfl⟩ := isConj_iff.1 h'
      rw [push_doubleBracket_conj, push_doubleBracket_swap (k * c * k⁻¹) a,
        push_doubleBracket_conj, ← push_doubleBracket_swap]

theorem classBracket_mk (a c : FreeGroup (Fin n)) :
    classBracket K (ConjClasses.mk a) (ConjClasses.mk c) =
      push K (fun z => ConjClasses.mk (z.1 * z.2)) (doubleBracket K a c) :=
  rfl

/-- The framed cobracket of a class. -/
def classCobracket : ConjClasses (FreeGroup (Fin n)) →
    (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  Quotient.lift (fun a => skewClasses K (basedCobracket K a)) fun a a' h => by
    obtain ⟨g, rfl⟩ := isConj_iff.1 h
    rw [skewClasses_mul_comm (g * a) g⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

theorem classCobracket_mk (a : FreeGroup (Fin n)) :
    classCobracket K (ConjClasses.mk a) = skewClasses K (basedCobracket K a) :=
  rfl

end GoldmanTuraev.Gap

end
