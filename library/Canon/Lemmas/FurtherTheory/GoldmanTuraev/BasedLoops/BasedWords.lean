/-
The crossings of two based words are their double bracket.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.Surface
import Canon.Lemmas.GoldmanTuraev.Geometry.SideLinking

/-!
# Crossings of based words

The letters of a based word cut it into pieces, the first of which starts and the last of which
ends at a base point to the right of all rays.  The crossing numbers of the pieces of two such
words, one with the nearer base point, add up to the double bracket of the words.

## Main result

* `FurtherTheory.GoldmanTuraev.sum_endLinking_eq_neg_intersectionBracket`.
-/

open FreeGroup (mk)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- Half the order of two ends. -/
def halfOrder (p q : ℤ × ℝ) : K := (endSign p q : K) / 2

/-- The two loops that join two words at a crossing after `i` letters of the first and `j` letters
of the second. -/
def joined (w v : List (Letter n)) (i j : ℕ) : Pairs K n :=
  Finsupp.single (mk (v.take j) * mk (w.drop i), mk (w.take i) * mk (v.drop j)) 1

variable {K}

/-- Differences at the two ends of the pieces, collected at the letters. -/
theorem sum_pieces {M E : Type*} [AddCommGroup M] (k : ℕ) (a b : ℕ → E) (F : E → ℕ → M) :
    ∑ i ∈ Finset.range (k + 1), (F (b i) i - F (a i) i) = F (b k) k - F (a 0) 0 +
      ∑ i ∈ Finset.range k, (F (b i) i - F (a (i + 1)) (i + 1)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_sub_distrib]
  abel

theorem halfOrder_of_lt {p q : ℤ × ℝ} (h : p.1 < q.1) : halfOrder K p q = -(1 / 2) := by
  rw [halfOrder, endSign, if_neg h.ne, sign_neg (sub_neg.2 h)]
  simp [neg_div]

theorem halfOrder_of_gt {p q : ℤ × ℝ} (h : q.1 < p.1) : halfOrder K p q = 1 / 2 := by
  rw [halfOrder, endSign, if_neg h.ne', sign_pos (sub_pos.2 h)]
  simp

theorem entry_lt (l : Letter n) : entry l < 2 * n := by
  obtain ⟨i, b⟩ := l
  have := i.isLt
  cases b <;> simp only [entry, Bool.false_eq_true, if_false, if_true] <;> omega

theorem exit_lt (l : Letter n) : exit l < 2 * n := by
  obtain ⟨i, b⟩ := l
  have := i.isLt
  cases b <;> simp only [exit, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The four terms at a pair of letters are the double bracket of the letters, whatever their
heights. -/
theorem letter_terms (w v : List (Letter n)) {i j : ℕ} (hi : i < w.length) (hj : j < v.length)
    (s t : ℝ) :
    halfOrder K (exit v[j], t) (exit w[i], s) • joined K w v (i + 1) (j + 1) -
        halfOrder K (entry v[j], t) (exit w[i], s) • joined K w v (i + 1) j -
        halfOrder K (exit v[j], t) (entry w[i], s) • joined K w v i (j + 1) +
        halfOrder K (entry v[j], t) (entry w[i], s) • joined K w v i j =
      -push K (fun z => (mk (v.take j) * z.2 * mk (w.drop (i + 1)),
        mk (w.take i) * z.1 * mk (v.drop (j + 1)))) (letterBracket K w[i] v[j]) := by
  have hT : joined K w v (i + 1) (j + 1) = Finsupp.single (mk (v.take j) * letter v[j] *
        mk (w.drop (i + 1)), mk (w.take i) * letter w[i] * mk (v.drop (j + 1))) 1 ∧
      joined K w v (i + 1) j = Finsupp.single (mk (v.take j) * 1 * mk (w.drop (i + 1)),
        mk (w.take i) * (letter w[i] * letter v[j]) * mk (v.drop (j + 1))) 1 ∧
      joined K w v i (j + 1) = Finsupp.single (mk (v.take j) * (letter v[j] * letter w[i]) *
        mk (w.drop (i + 1)), mk (w.take i) * 1 * mk (v.drop (j + 1))) 1 ∧
      joined K w v i j = Finsupp.single (mk (v.take j) * letter w[i] *
        mk (w.drop (i + 1)), mk (w.take i) * letter v[j] * mk (v.drop (j + 1))) 1 := by
    simp only [joined, mk_take_succ w hi, mk_take_succ v hj, mk_drop_eq w hi, mk_drop_eq v hj,
      mul_assoc, one_mul, and_self]
  have hsplit : ∀ p q : ℤ × ℝ, halfOrder K p q =
      halfSign K (p.1 - q.1) + (endCorrection p q : K) / 2 := fun p q => by
    simp only [halfOrder, halfSign, endCorrection]
    push_cast
    ring
  have h1 : (endCorrection (exit v[j], t) (exit w[i], s) : K) •
      (joined K w v (i + 1) (j + 1) - joined K w v i j) = 0 := by
    by_cases h : v[j] = w[i]
    · rw [hT.1, hT.2.2.2, h, sub_self, smul_zero]
    · rw [endCorrection_of_ne (exit_eq_exit_iff.not.2 h), Int.cast_zero, zero_smul]
  have h2 : (endCorrection (exit v[j], t) (entry w[i], s) : K) •
      (joined K w v (i + 1) j - joined K w v i (j + 1)) = 0 := by
    by_cases h : w[i] = (v[j].1, !v[j].2)
    · rw [hT.2.1, hT.2.2.1, h, show letter (v[j].1, !v[j].2) = (letter v[j])⁻¹ from
        (letter_inv _ _).symm, mul_inv_cancel, inv_mul_cancel, sub_self, smul_zero]
    · rw [endCorrection_of_ne fun e => h (entry_eq_exit_iff.1 e.symm), Int.cast_zero, zero_smul]
  have hb : push K (fun z => (mk (v.take j) * z.2 * mk (w.drop (i + 1)),
        mk (w.take i) * z.1 * mk (v.drop (j + 1)))) (letterBracket K w[i] v[j]) =
      -(halfSign K (exit v[j] - exit w[i]) • joined K w v (i + 1) (j + 1)) +
        halfSign K (entry v[j] - exit w[i]) • joined K w v (i + 1) j +
        halfSign K (exit v[j] - entry w[i]) • joined K w v i (j + 1) -
        halfSign K (entry v[j] - entry w[i]) • joined K w v i j := by
    simp only [letterBracket, map_add, map_sub, map_neg, map_smul, push_single, hT.1, hT.2.1,
      hT.2.2.1, hT.2.2.2]
  rw [hb, hsplit, hsplit, hsplit, hsplit, endCorrection_exit_exit v[j] w[i] t s,
    endCorrection_exit_entry v[j] w[i] t s]
  rw [endCorrection_exit_exit v[j] w[i] t s] at h1
  rw [endCorrection_exit_entry v[j] w[i] t s] at h2
  push_cast at h1 h2 ⊢
  linear_combination (norm := module) (1 / 2 : K) • h1 + (1 / 2 : K) • h2

theorem swappedBracket_mk (w v : List (Letter n)) :
    swappedBracket K (mk w) (mk v) = ∑ i : Fin w.length, ∑ j : Fin v.length,
      push K (fun z => (mk (v.take j) * z.2 * mk (w.drop (i + 1)),
        mk (w.take i) * z.1 * mk (v.drop (j + 1)))) (letterBracket K w[i.val] v[j.val]) := by
  rw [swappedBracket, doubleBracket_mk, wordBracket_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => push_push _ _ _ _

/-- **The crossings of two based words are their double bracket.**  The pieces of the words start
at `a i`, `c j` and stop at `b i`, `d j`. -/
theorem sum_endLinking_eq_neg_intersectionBracket (w v : List (Letter n)) {a b c d : ℕ → ℤ × ℝ}
    {o o' : ℤ × ℝ} (ho' : 2 * n ≤ o'.1) (ho : o'.1 < o.1) {h g : ℕ → ℝ}
    (ha0 : a 0 = o) (ha : ∀ i (hi : i < w.length), a (i + 1) = (exit w[i], h i))
    (hbk : b w.length = o) (hb : ∀ i (hi : i < w.length), b i = (entry w[i], h i))
    (hc0 : c 0 = o') (hc : ∀ j (hj : j < v.length), c (j + 1) = (exit v[j], g j))
    (hdl : d v.length = o') (hd : ∀ j (hj : j < v.length), d j = (entry v[j], g j)) :
    ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      ((endLinking (a i) (b i) (c j) (d j) : K) / 2) • joined K w v i j =
        -intersectionBracket K (mk w) (mk v) := by
  set T := joined K w v with hT
  let F : ℤ × ℝ → ℕ → Pairs K n := fun x i => ∑ j ∈ Finset.range (v.length + 1),
    (halfOrder K (c j) x - halfOrder K (d j) x) • T i j
  have hF : ∀ x i, F x i = halfOrder K o' x • T i 0 - halfOrder K o' x • T i v.length +
      ∑ j : Fin v.length, (halfOrder K (exit v[j.val], g j) x • T i (j + 1) -
        halfOrder K (entry v[j.val], g j) x • T i j) := fun x i => by
    have e := sum_pieces v.length c d fun y j => halfOrder K y x • T i j
    rw [hc0, hdl, Finset.sum_range fun j => halfOrder K (d j) x • T i j -
      halfOrder K (c (j + 1)) x • T i (j + 1)] at e
    simp only [F, sub_smul]
    rw [← neg_inj, ← Finset.sum_neg_distrib, neg_add, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
    rw [e]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [hc j j.isLt, hd j j.isLt]
  have hFo : ∀ i, F o i = 0 := fun i => by
    have e := Finset.sum_range_sub (T i) v.length
    rw [Finset.sum_range fun j => T i (j + 1) - T i j] at e
    rw [hF, halfOrder_of_lt ho, Finset.sum_congr rfl fun j _ => by
      rw [halfOrder_of_lt ((exit_lt _).trans_le (ho'.trans ho.le)),
        halfOrder_of_lt ((entry_lt _).trans_le (ho'.trans ho.le)), ← smul_sub],
      ← Finset.smul_sum, e]
    module
  have hsum : ∑ i ∈ Finset.range (w.length + 1), ∑ j ∈ Finset.range (v.length + 1),
      ((endLinking (a i) (b i) (c j) (d j) : K) / 2) • T i j =
      ∑ i ∈ Finset.range (w.length + 1), (F (b i) i - F (a i) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul]
    congr 1
    simp only [endLinking, halfOrder]
    push_cast
    ring
  have hpair : ∀ i : Fin w.length, F (b i) i - F (a (i + 1)) (i + 1) =
      (1 / 2 : K) • (T (i + 1) v.length - T (i + 1) 0 - (T i v.length - T i 0)) +
      ∑ j : Fin v.length, push K (fun z => (mk (v.take j) * z.2 * mk (w.drop (i + 1)),
        mk (w.take i) * z.1 * mk (v.drop (j + 1)))) (letterBracket K w[i.val] v[j.val]) :=
    fun i => by
      rw [hF, hF, ha i i.isLt, hb i i.isLt, halfOrder_of_gt ((entry_lt _).trans_le ho'),
        halfOrder_of_gt ((exit_lt _).trans_le ho'), add_sub_add_comm, ← Finset.sum_sub_distrib]
      refine congrArg₂ (· + ·) (by module) (Finset.sum_congr rfl fun j _ => ?_)
      have e := letter_terms (K := K) w v i.isLt j.isLt (h i) (g j)
      rw [← neg_eq_iff_eq_neg] at e
      rw [← e]
      module
  have htel := Finset.sum_range_sub (fun i => T i v.length - T i 0) w.length
  rw [Finset.sum_range fun i => T (i + 1) v.length - T (i + 1) 0 - (T i v.length - T i 0)] at htel
  rw [hsum, sum_pieces w.length a b F, ha0, hbk, hFo, hFo, sub_zero, zero_add, Finset.sum_range,
    Finset.sum_congr rfl fun i _ => hpair i, Finset.sum_add_distrib, ← Finset.smul_sum, htel,
    ← swappedBracket_mk, intersectionBracket]
  simp only [hT, joined, List.take_zero, List.drop_zero, List.take_length, List.drop_length,
    ← FreeGroup.one_eq_mk, one_mul, mul_one]
  module

end FurtherTheory.GoldmanTuraev

end
