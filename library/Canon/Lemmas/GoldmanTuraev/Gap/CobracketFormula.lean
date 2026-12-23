/-
Turaev's cobracket of a word as the skew class of the based cobracket.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.BracketFormula
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators

/-!
# The cobracket of words

The gap formula for the cobracket, collected by the letters at the end points of the pieces, is
the based cobracket made skew on classes, so it depends on the conjugacy class of the word alone.
A pair of adjacent letters splits off a trivial loop on one side, which accounts for the multiple
of `1 ∧ |w|` in the formula.

## Main result

* `GoldmanTuraev.Gap.classCobracket_wordClass`: the gap formula is the cobracket of the class.
-/

open FreeGroup (mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- The basis vector of the classes of two elements. -/
abbrev classPair (a b : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K :=
  Finsupp.single (ConjClasses.mk a, ConjClasses.mk b) 1

/-- The four splittings of a word at an end point of each of two letters. -/
def splitTerm (w : List (Letter n)) (j k : ℕ) (x y : Letter n) :
    ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K :=
  -(halfSign K (exit y - exit x) •
      classPair K (shortArc w (j + 1) (k + 1)) (shortArc w (k + 1) (j + 1))) +
    halfSign K (entry y - exit x) • classPair K (shortArc w (j + 1) k) (longArc w k (j + 1)) +
    halfSign K (exit y - entry x) • classPair K (longArc w j (k + 1)) (shortArc w (k + 1) j) -
    halfSign K (entry y - entry x) • classPair K (shortArc w j k) (shortArc w k j)

variable {K}

theorem push_swap_splitTerm (w : List (Letter n)) (j k : ℕ) (x y : Letter n) :
    push K Prod.swap (splitTerm K w j k x y) = -splitTerm K w k j y x := by
  simp only [splitTerm, classPair, map_add, map_sub, map_neg, map_smul, push_single,
    Prod.swap_prod_mk]
  rw [← neg_sub (exit y) (exit x), ← neg_sub (exit y) (entry x), ← neg_sub (entry y) (exit x),
    ← neg_sub (entry y) (entry x), halfSign_neg, halfSign_neg, halfSign_neg, halfSign_neg]
  module

theorem skewClasses_apply (u : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) :
    skewClasses K u = push K (fun z => (z.1, ConjClasses.mk z.2)) u -
      push K Prod.swap (push K (fun z => (z.1, ConjClasses.mk z.2)) u) := by
  rw [skewClasses, LinearMap.sub_apply, push_push]
  rfl

/-- The based cobracket of a word by its letters and pairs of letters. -/
theorem wordCobracket_eq_sum (w : List (Letter n)) :
    wordCobracket K w = ∑ j : Fin w.length,
        push K (fun z => (z.1, mk (w.take j) * z.2 * mk (w.drop (j + 1))))
          (letterCobracket K w[j.val]) +
      ∑ j : Fin w.length, ∑ k : Fin w.length, if j.val < k.val then
        push K (fun z => (ConjClasses.mk (mk ((w.drop (j + 1)).take (k - (j + 1))) * z.2),
            mk (w.take j) * z.1 * mk (w.drop (k + 1)))) (letterBracket K w[j.val] w[k.val])
        else 0 := by
  induction w with
  | nil => simp [wordCobracket]
  | cons x w ih =>
    have h1 : (∑ j : Fin (x :: w).length,
        push K (fun z => (z.1, mk ((x :: w).take j) * z.2 * mk ((x :: w).drop (j + 1))))
          (letterCobracket K (x :: w)[j.val])) =
        push K (loopR (mk w)) (letterCobracket K x) +
          push K (loopL (letter x)) (∑ j : Fin w.length,
            push K (fun z => (z.1, mk (w.take j) * z.2 * mk (w.drop (j + 1))))
              (letterCobracket K w[j.val])) := by
      rw [map_sum]
      refine (Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · congr 2
        funext z
        simp [loopR, mk_nil]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [push_push]
        congr 2
        funext z
        simp only [Function.comp_apply, loopL, Fin.val_succ, List.take_succ_cons,
          List.drop_succ_cons, mk_cons x (w.take j.val), mul_assoc]
    have h2 : (∑ j : Fin (x :: w).length, ∑ k : Fin (x :: w).length, if j.val < k.val then
        push K (fun z => (ConjClasses.mk (mk (((x :: w).drop (j + 1)).take (k - (j + 1))) * z.2),
            mk ((x :: w).take j) * z.1 * mk ((x :: w).drop (k + 1))))
          (letterBracket K (x :: w)[j.val] (x :: w)[k.val]) else 0) =
        push K splitLoop (wordBracket K [x] w) +
          push K (loopL (letter x)) (∑ j : Fin w.length, ∑ k : Fin w.length,
            if j.val < k.val then
              push K (fun z => (ConjClasses.mk (mk ((w.drop (j + 1)).take (k - (j + 1))) * z.2),
                  mk (w.take j) * z.1 * mk (w.drop (k + 1))))
                (letterBracket K w[j.val] w[k.val])
              else 0) := by
      rw [wordBracket, wordBracket, map_zero, add_zero, letterWordBracket_eq_sum, map_sum, map_sum,
        map_sum]
      refine (Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine (Fin.sum_univ_succ _).trans ((congrArg₂ (· + ·) ?_ ?_).trans (zero_add _))
        · simp
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [push_push, push_push, if_pos (by simp)]
          congr 2
          funext z
          simp [outR, splitLoop, mk_nil]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine (Fin.sum_univ_succ _).trans ((congrArg₂ (· + ·) ?_ ?_).trans (zero_add _))
        · simp
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
          split_ifs
          · rw [push_push]
            congr 2
            funext z
            simp only [Function.comp_apply, loopL, List.take_succ_cons, List.drop_succ_cons,
              mk_cons x (w.take j.val), Nat.add_sub_add_right, mul_assoc]
          · rw [map_zero]
    rw [h1, h2, wordCobracket, ih, map_add]
    abel

/-- Two letters of a word: the splitting of their double bracket is the sum of the four terms. -/
theorem push_letterBracket_eq_splitTerm (w : List (Letter n)) {j k : ℕ} (hjk : j < k)
    (hk : k < w.length) :
    push K (fun z => (ConjClasses.mk (mk ((w.drop (j + 1)).take (k - (j + 1))) * z.2),
        ConjClasses.mk (mk (w.take j) * z.1 * mk (w.drop (k + 1)))))
      (letterBracket K w[j] w[k]) = splitTerm K w j k w[j] w[k] := by
  have hj : j < w.length := hjk.trans hk
  rw [splitTerm, letterBracket]
  simp only [map_add, map_sub, map_neg, map_smul, push_single, classPair]
  have h1 : shortArc w (j + 1) (k + 1) =
      mk ((w.drop (j + 1)).take (k - (j + 1))) * letter w[k] := by
    rw [shortArc_of_le w (by omega) (by omega) (by omega) (by omega), mk_take_succ_sub w hjk hk]
  have h2 : shortArc w (k + 1) (j + 1) =
      mk (w.drop (k + 1)) * (mk (w.take j) * letter w[j]) := by
    rw [shortArc_of_lt w (by omega) (by omega), mk_take_succ w hj]
  have h3 : shortArc w (j + 1) k = mk ((w.drop (j + 1)).take (k - (j + 1))) := by
    rw [shortArc_of_le w hjk (by omega) (by omega) hk.le]
  have h4 : longArc w k (j + 1) =
      letter w[k] * mk (w.drop (k + 1)) * (mk (w.take j) * letter w[j]) := by
    rw [longArc_of_le w hjk hk, mk_take_succ w hj, mk_drop_eq w hk]
  have h5 : longArc w j (k + 1) =
      letter w[j] * (mk ((w.drop (j + 1)).take (k - (j + 1))) * letter w[k]) := by
    rw [longArc_of_lt w (by omega) (by omega), mk_drop_take w (by omega : j < k + 1) hj,
      mk_take_succ_sub w hjk hk]
  have h6 : shortArc w (k + 1) j = mk (w.drop (k + 1)) * mk (w.take j) := by
    rw [shortArc_of_lt w (by omega) (by omega)]
  have h7 : shortArc w j k = letter w[j] * mk ((w.drop (j + 1)).take (k - (j + 1))) := by
    rw [shortArc_of_le w hjk.le hj (by omega) hk.le, mk_drop_take w hjk hj]
  have h8 : shortArc w k j = letter w[k] * mk (w.drop (k + 1)) * mk (w.take j) := by
    rw [shortArc_of_lt w hjk hk.le, mk_drop_eq w hk]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [mul_one, conjClasses_mk_mul_comm (letter w[j]), mul_assoc,
    conjClasses_mk_mul_comm (mk (w.take j))]

/-- A single letter of a word, made skew. -/
theorem skewClasses_letterCobracket (w : List (Letter n)) {j : ℕ} (hj : j < w.length) :
    skewClasses K (push K (fun z => (z.1, mk (w.take j) * z.2 * mk (w.drop (j + 1))))
        (letterCobracket K w[j])) = splitTerm K w j j w[j] w[j] -
      halfSign K (exit w[j] - entry w[j]) •
        (classPair K 1 (mk w) - classPair K (mk w) 1) := by
  have h1 : shortArc w (j + 1) j = mk (w.drop (j + 1)) * mk (w.take j) :=
    shortArc_of_lt w (by omega) hj
  have h2 : longArc w j (j + 1) = letter w[j] := by
    rw [longArc_of_lt w (by omega) hj, mk_drop_take w (by omega) hj, Nat.sub_self, List.take_zero,
      mk_nil, mul_one]
  have h3 : mk (w.take j) * letter w[j] * mk (w.drop (j + 1)) = mk w := by
    rw [← mk_take_succ w hj, FreeGroup.mul_mk, List.take_append_drop]
  rw [skewClasses_apply, splitTerm, letterCobracket]
  simp only [map_sub, map_smul, push_single, classPair, Prod.swap_prod_mk, mul_one, h3, sub_self,
    halfSign_zero, zero_smul, neg_zero, zero_add, sub_zero, h1, h2,
    conjClasses_mk_mul_comm (mk (w.take j)) (mk (w.drop (j + 1)))]
  rw [← neg_sub (exit w[j]) (entry w[j]), halfSign_neg]
  module

theorem sum_halfSign_exit_sub_entry (w : List (Letter n)) :
    ∑ j : Fin w.length, halfSign K (exit w[j.val] - entry w[j.val]) =
      (exponentSum w : K) / 2 := by
  induction w with
  | nil => simp [exponentSum]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    refine (Fin.sum_univ_succ _).trans ?_
    have hs : exponentSum ((i, b) :: w) = (if b then 1 else -1) + exponentSum w := by
      simp [exponentSum]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih, halfSign_exit_sub_entry, hs]
    cases b <;> push_cast <;> simp <;> ring

variable (K)

/-- The sum of the four terms over all pairs of letters, by gaps. -/
theorem sum_splitTerm (w : List (Letter n)) :
    ∑ j : Fin w.length, ∑ k : Fin w.length, splitTerm K w j k w[j.val] w[k.val] =
      (∑ P : Fin w.length, ∑ Q : Fin w.length, if P = Q then 0 else
        Finsupp.single (wordClass (between w P Q), wordClass (between w Q P))
          ((linking (gapStart w P) (gapEnd w P) (gapStart w Q) (gapEnd w Q) : K) / 2)) +
      (∑ P : Fin w.length, halfSign K (gapEnd w P - gapStart w P)) •
        (classPair K 1 (mk w) - classPair K (mk w) 1) := by
  let G : ℕ → ℕ → (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
    fun p q => classPair K (shortArc w p q) (shortArc w q p)
  let GP : ℕ → ℕ → (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
    fun p q => classPair K (shortArc w p q) (longArc w q p)
  let GM : ℕ → ℕ → (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
    fun p q => classPair K (longArc w p q) (shortArc w q p)
  have hA : ∑ P : Fin w.length, ∑ Q : Fin w.length,
      halfSign K (gapStart w Q - gapStart w P) • G P Q = ∑ j : Fin w.length, ∑ k : Fin w.length,
        halfSign K (exit w[k.val] - exit w[j.val]) • G (j + 1) (k + 1) := by
    rw [sum_gaps w (fun a p => ∑ Q : Fin w.length, halfSign K (gapStart w Q - a) • G p Q)
      fun a p => by simp only [G, shortArc_mod_left, shortArc_mod_right]]
    exact Finset.sum_congr rfl fun j _ => sum_gaps w
      (fun c q => halfSign K (c - exit w[j.val]) • G (j + 1) q)
      fun c q => by simp only [G, shortArc_mod_left, shortArc_mod_right]
  have hB : ∑ P : Fin w.length, ∑ Q : Fin w.length,
      halfSign K (gapEnd w Q - gapStart w P) • GP P Q = ∑ j : Fin w.length, ∑ k : Fin w.length,
        halfSign K (entry w[k.val] - exit w[j.val]) • GP (j + 1) k :=
    sum_gaps w (fun a p => ∑ Q : Fin w.length, halfSign K (gapEnd w Q - a) • GP p Q)
      fun a p => by simp only [GP, shortArc_mod_left, longArc_mod_right]
  have hC : ∑ P : Fin w.length, ∑ Q : Fin w.length,
      halfSign K (gapStart w Q - gapEnd w P) • GM P Q = ∑ j : Fin w.length, ∑ k : Fin w.length,
        halfSign K (exit w[k.val] - entry w[j.val]) • GM j (k + 1) :=
    Finset.sum_congr rfl fun j _ => sum_gaps w
      (fun c q => halfSign K (c - entry w[j.val]) • GM j q)
      fun c q => by simp only [GM, shortArc_mod_left, longArc_mod_right]
  have hw : ∀ P : Fin w.length, ConjClasses.mk (longArc w P P) = ConjClasses.mk (mk w) :=
    fun P => by
    rw [longArc_self w P P.isLt, conjClasses_mk_mul_comm, FreeGroup.mul_mk, List.take_append_drop]
  have hGP : ∀ P Q : Fin w.length, GP P Q = G P Q +
      if P = Q then classPair K 1 (mk w) - classPair K 1 1 else 0 := fun P Q => by
    by_cases h : P = Q
    · subst h
      simp only [GP, G, classPair, if_true, shortArc_self w P P.isLt, hw]
      abel
    · simp only [GP, G, if_neg h, add_zero,
        longArc_eq_shortArc w Q.isLt P.isLt fun hh => h (Fin.ext hh).symm]
  have hGM : ∀ P Q : Fin w.length, GM P Q = G P Q +
      if P = Q then classPair K (mk w) 1 - classPair K 1 1 else 0 := fun P Q => by
    by_cases h : P = Q
    · subst h
      simp only [GM, G, classPair, if_true, shortArc_self w P P.isLt, hw]
      abel
    · simp only [GM, G, if_neg h, add_zero,
        longArc_eq_shortArc w P.isLt Q.isLt fun hh => h (Fin.ext hh)]
  calc ∑ j : Fin w.length, ∑ k : Fin w.length, splitTerm K w j k w[j.val] w[k.val]
      = (-∑ P : Fin w.length, ∑ Q : Fin w.length,
            halfSign K (gapStart w Q - gapStart w P) • G P Q) +
          (∑ P : Fin w.length, ∑ Q : Fin w.length,
            halfSign K (gapEnd w Q - gapStart w P) • GP P Q) +
          (∑ P : Fin w.length, ∑ Q : Fin w.length,
            halfSign K (gapStart w Q - gapEnd w P) • GM P Q) -
          ∑ P : Fin w.length, ∑ Q : Fin w.length,
            halfSign K (gapEnd w Q - gapEnd w P) • G P Q := by
        rw [hA, hB, hC]
        simp only [splitTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        rfl
    _ = (∑ P : Fin w.length, ∑ Q : Fin w.length,
          (-(halfSign K (gapStart w Q - gapStart w P) • G P Q) +
            halfSign K (gapEnd w Q - gapStart w P) • G P Q +
            halfSign K (gapStart w Q - gapEnd w P) • G P Q -
            halfSign K (gapEnd w Q - gapEnd w P) • G P Q)) +
        (∑ P : Fin w.length, halfSign K (gapEnd w P - gapStart w P)) •
          (classPair K 1 (mk w) - classPair K (mk w) 1) := by
        simp only [hGP, hGM, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, Finset.sum_smul]
        simp only [← neg_sub (gapEnd w _) (gapStart w _), halfSign_neg, smul_sub, neg_smul,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib]
        abel
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
        rw [single_linking]
        by_cases h : P = Q
        · subst h
          rw [if_pos rfl, sub_self, sub_self, halfSign_zero, zero_smul, neg_zero, zero_add,
            sub_zero, ← neg_sub (gapEnd w P) (gapStart w P), halfSign_neg, neg_smul,
            add_neg_cancel]
        · rw [if_neg h, wordClass_between, wordClass_between]

/-- **The gap formula is the cobracket of the class.** -/
theorem classCobracket_wordClass (w : List (Letter n)) :
    classCobracket K (wordClass w) = cobracket K w := by
  have hD : ∀ j k : Fin w.length,
      (skewClasses K (if j.val < k.val then
        push K (fun z => (ConjClasses.mk (mk ((w.drop (j + 1)).take (k - (j + 1))) * z.2),
            mk (w.take j) * z.1 * mk (w.drop (k + 1)))) (letterBracket K w[j.val] w[k.val])
        else 0)) = (if j.val < k.val then splitTerm K w j k w[j.val] w[k.val] else 0) +
          if j.val < k.val then splitTerm K w k j w[k.val] w[j.val] else 0 := fun j k => by
    split_ifs with h
    · rw [skewClasses_apply, push_push]
      simp only [Function.comp_def]
      rw [push_letterBracket_eq_splitTerm w h k.isLt, push_swap_splitTerm, sub_neg_eq_add]
    · rw [map_zero, add_zero]
  rw [wordClass, classCobracket_mk, basedCobracket_mk, wordCobracket_eq_sum, map_add, map_sum,
    map_sum]
  simp only [map_sum, hD, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => skewClasses_letterCobracket w j.isLt,
    Finset.sum_sub_distrib, ← Finset.sum_smul,
    Finset.sum_comm (f := fun j k : Fin w.length =>
      if j.val < k.val then splitTerm K w k j w[k.val] w[j.val] else 0),
    sum_halfSign_exit_sub_entry]
  have hall : (∑ j : Fin w.length, splitTerm K w j j w[j.val] w[j.val]) +
      ((∑ j : Fin w.length, ∑ k : Fin w.length,
          if j.val < k.val then splitTerm K w j k w[j.val] w[k.val] else 0) +
        ∑ j : Fin w.length, ∑ k : Fin w.length,
          if k.val < j.val then splitTerm K w j k w[j.val] w[k.val] else 0) =
      ∑ j : Fin w.length, ∑ k : Fin w.length, splitTerm K w j k w[j.val] w[k.val] := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_ite_eq Finset.univ j
      (fun k : Fin w.length => splitTerm K w j k w[j.val] w[k.val]) |>.trans (if_pos (by simp)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j.val k.val with h | h | h
    · rw [if_neg (by simp [Fin.ext_iff]; omega), if_pos h, if_neg (by omega), zero_add, add_zero]
    · rw [if_pos (Fin.ext h), if_neg (by omega), if_neg (by omega), zero_add, add_zero]
    · rw [if_neg (by simp [Fin.ext_iff]; omega), if_neg (by omega), if_pos h, zero_add, zero_add]
  have hcoef : (((∑ P : Fin w.length, (SignType.sign (gapEnd w P - gapStart w P) : ℤ)) -
      exponentSum w : ℤ) : K) / 2 =
      (∑ P : Fin w.length, halfSign K (gapEnd w P - gapStart w P)) - (exponentSum w : K) / 2 := by
    simp only [halfSign]
    push_cast
    rw [sub_div, Finset.sum_div]
  rw [sub_add_eq_add_sub, hall, sum_splitTerm, cobracket, hcoef, wordClass, sub_smul,
    add_sub_assoc]

end GoldmanTuraev.Gap

end
