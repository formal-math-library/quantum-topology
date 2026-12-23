/-
The self-crossings of a based word are its self-intersection map.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.BasedWords
import Canon.Lemmas.GoldmanTuraev.Bialgebra.SelfIntersection

/-!
# Self-crossings of a based word

The letters of a word from a base point to one on its left, both to the right of all rays, cut it
into pieces.  The crossing numbers of different pieces, with the number of self-crossings that the
turning of the velocity leaves to the single pieces, add up to minus the self-intersection map.

## Main result

* `FurtherTheory.GoldmanTuraev.sum_endLinking_eq_neg_selfIntersection`.
-/

open FreeGroup (mk)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} (K : Type*) [Field K]

/-- The free loop that a word runs through between `i` and `j` letters, and the rest of it. -/
def cutLoop (w : List (Letter n)) (i j : ℕ) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  Finsupp.single (ConjClasses.mk (mk ((w.drop i).take (j - i))), mk (w.take i) * mk (w.drop j)) 1

variable {K}

theorem cutLoop_self (w : List (Letter n)) (i : ℕ) :
    cutLoop K w i i = Finsupp.single (ConjClasses.mk 1, mk w) 1 := by
  rw [cutLoop, Nat.sub_self, List.take_zero, mk_nil, FreeGroup.mul_mk, List.take_append_drop]

/-- The four terms at a pair of letters. -/
theorem cutLoop_terms (w : List (Letter n)) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    (s t : ℝ) :
    (halfOrder K (exit w[j], t) (entry w[i], s) • cutLoop K w i (j + 1) -
        halfOrder K (exit w[j], t) (exit w[i], s) • cutLoop K w (i + 1) (j + 1)) -
      (halfOrder K (entry w[j], t) (entry w[i], s) • cutLoop K w i j -
        halfOrder K (entry w[j], t) (exit w[i], s) • cutLoop K w (i + 1) j) =
      push K (fun z => (ConjClasses.mk (mk ((w.drop (i + 1)).take (j - (i + 1))) * z.2),
        mk (w.take i) * z.1 * mk (w.drop (j + 1)))) (letterBracket K w[i] w[j]) := by
  have hi : i < w.length := hij.trans hj
  have h := congrArg (push K fun z : FreeGroup (Fin n) × FreeGroup (Fin n) =>
    (ConjClasses.mk (mk ((w.drop (i + 1)).take (j - (i + 1))) * z.1),
      mk (w.take i) * z.2 * mk (w.drop (j + 1))))
    (letter_terms (K := K) [w[i]] [w[j]] (i := 0) (j := 0) (by simp) (by simp) s t)
  have h1 : cutLoop K w i (j + 1) = Finsupp.single (ConjClasses.mk
      (mk ((w.drop (i + 1)).take (j - (i + 1))) * (letter w[j] * letter w[i])),
        mk (w.take i) * 1 * mk (w.drop (j + 1))) 1 := by
    rw [cutLoop, mk_take_succ_sub w hij.le hj, mk_drop_take w hij hi, mul_one, mul_assoc,
      conjClasses_mk_mul_comm, mul_assoc]
  have h2 : cutLoop K w (i + 1) (j + 1) = Finsupp.single (ConjClasses.mk
      (mk ((w.drop (i + 1)).take (j - (i + 1))) * letter w[j]),
        mk (w.take i) * letter w[i] * mk (w.drop (j + 1))) 1 := by
    rw [cutLoop, mk_take_succ_sub w hij hj, mk_take_succ w hi]
  have h3 : cutLoop K w i j = Finsupp.single (ConjClasses.mk
      (mk ((w.drop (i + 1)).take (j - (i + 1))) * letter w[i]),
        mk (w.take i) * letter w[j] * mk (w.drop (j + 1))) 1 := by
    rw [cutLoop, mk_drop_take w hij hi, mk_drop_eq w hj, conjClasses_mk_mul_comm, mul_assoc]
  have h4 : cutLoop K w (i + 1) j = Finsupp.single (ConjClasses.mk
      (mk ((w.drop (i + 1)).take (j - (i + 1))) * 1),
        mk (w.take i) * (letter w[i] * letter w[j]) * mk (w.drop (j + 1))) 1 := by
    rw [cutLoop, mk_take_succ w hi, mk_drop_eq w hj, mul_one]
    simp only [mul_assoc]
  simp only [joined, map_add, map_sub, map_smul, map_neg, push_single, push_push,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, mk_nil, one_mul,
    mul_one, Nat.zero_add, List.getElem_cons_zero, Function.comp_def] at h
  rw [← neg_eq_iff_eq_neg] at h
  rw [h1, h2, h3, h4, ← h]
  simp only [letter, mul_one]
  abel

theorem halfOrder_self (p : ℤ × ℝ) : halfOrder K p p = 0 := by
  simp [halfOrder, endSign]

theorem halfOrder_exit_entry (l : Letter n) (t : ℝ) :
    halfOrder K (exit l, t) (entry l, t) = halfSign K (exit l - entry l) := by
  by_cases h : exit l = entry l <;> simp [halfOrder, endSign, halfSign, h]

/-- **The self-crossings of a based word are its self-intersection map.**  The pieces of the word
start at `a i` and stop at `b i`. -/
theorem sum_endLinking_eq_neg_selfIntersection (w : List (Letter n)) {a b : ℕ → ℤ × ℝ}
    {o o' : ℤ × ℝ} (ho' : 2 * n ≤ o'.1) (ho : o'.1 < o.1) {h : ℕ → ℝ}
    (ha0 : a 0 = o) (ha : ∀ i (hi : i < w.length), a (i + 1) = (exit w[i], h i))
    (hbm : b w.length = o') (hb : ∀ i (hi : i < w.length), b i = (entry w[i], h i)) :
    ∑ j ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range j,
        ((endLinking (a i) (b i) (a j) (b j) : K) / 2) • cutLoop K w i j +
      (((∑ i ∈ Finset.range (w.length + 1), endSign (b i) (a i) : ℤ) - exponentSum w + 1 : K) / 2) •
        cutLoop K w 0 0 = -selfIntersection K (mk w) := by
  set V := cutLoop K w with hV
  let H : ℤ × ℝ → ℕ → (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) := fun x j =>
    ∑ i ∈ Finset.range (j + 1), halfOrder K x (a i) • V i j -
      ∑ i ∈ Finset.range j, halfOrder K x (b i) • V i j
  have hH : ∀ x j, H x j = halfOrder K x o • V 0 j - ∑ i ∈ Finset.range j,
      (halfOrder K x (b i) • V i j - halfOrder K x (a (i + 1)) • V (i + 1) j) := fun x j => by
    simp only [H]
    rw [Finset.sum_range_succ', ha0, Finset.sum_sub_distrib]
    abel
  have hcol : ∀ j, ∑ i ∈ Finset.range j,
      ((endLinking (a i) (b i) (a j) (b j) : K) / 2) • V i j + halfOrder K (b j) (a j) • V j j =
        H (b j) j - H (a j) j := fun j => by
    have e : ∀ i ∈ Finset.range j, ((endLinking (a i) (b i) (a j) (b j) : K) / 2) • V i j =
        (halfOrder K (b j) (a i) • V i j - halfOrder K (a j) (a i) • V i j) -
          (halfOrder K (b j) (b i) • V i j - halfOrder K (a j) (b i) • V i j) := fun i _ => by
      simp only [← sub_smul]
      congr 1
      simp only [endLinking, halfOrder]
      push_cast
      ring
    simp only [H]
    rw [Finset.sum_congr rfl e, Finset.sum_range_succ, Finset.sum_range_succ, halfOrder_self,
      zero_smul, add_zero, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel
  have hpair : ∀ j : Fin w.length, H (b j) j - H (a (j + 1)) (j + 1) =
      (1 / 2 : K) • (V 0 (j + 1) - V 0 j) +
        halfSign K (exit w[j.val] - entry w[j.val]) • V j (j + 1) +
      ∑ i : Fin w.length, if i.val < j.val then
        push K (fun z => (ConjClasses.mk (mk ((w.drop (i + 1)).take (j - (i + 1))) * z.2),
            mk (w.take i) * z.1 * mk (w.drop (j + 1)))) (letterBracket K w[i.val] w[j.val])
        else 0 := fun j => by
    have hlt : ∀ x : ℤ, x < 2 * n → ∀ t : ℝ, halfOrder K (x, t) o = -(1 / 2) := fun x hx t =>
      halfOrder_of_lt (hx.trans_le (ho'.trans ho.le))
    let E : ℕ → (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) := fun i =>
      (halfOrder K (exit w[j.val], h j) (b i) • V i (j + 1) -
          halfOrder K (exit w[j.val], h j) (a (i + 1)) • V (i + 1) (j + 1)) -
        (halfOrder K (entry w[j.val], h j) (b i) • V i j -
          halfOrder K (entry w[j.val], h j) (a (i + 1)) • V (i + 1) j)
    have hE : ∀ i : Fin w.length, (if i.val < j.val then
        push K (fun z => (ConjClasses.mk (mk ((w.drop (i + 1)).take (j - (i + 1))) * z.2),
            mk (w.take i) * z.1 * mk (w.drop (j + 1)))) (letterBracket K w[i.val] w[j.val])
        else 0) = if i.val < j.val then E i else 0 := fun i => by
      split_ifs with hij
      · rw [← cutLoop_terms w hij j.isLt (h i) (h j)]
        simp only [E, ha i i.isLt, hb i i.isLt, hV]
      · rfl
    have hfilter : (Finset.range w.length).filter (· < j.val) = Finset.range j := by
      ext i
      have := j.isLt
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl fun i _ => hE i,
      Fin.sum_univ_eq_sum_range (fun i => if i < j.val then E i else 0), ← Finset.sum_filter,
      hfilter, hH, hH, ha j j.isLt, hb j j.isLt, hlt _ (entry_lt _), hlt _ (exit_lt _),
      Finset.sum_range_succ, ha j j.isLt, hb j j.isLt, halfOrder_exit_entry, halfOrder_self,
      zero_smul, sub_zero]
    simp only [E, Finset.sum_sub_distrib]
    module
  have hself : ∀ j, V j j = V 0 0 := fun j => by rw [hV, cutLoop_self, cutLoop_self]
  have hletter : ∀ j : Fin w.length,
      push K (fun z => (z.1, mk (w.take j) * z.2 * mk (w.drop (j + 1))))
          (letterCobracket K w[j.val]) =
        halfSign K (exit w[j.val] - entry w[j.val]) • (V j (j + 1) - V 0 0) := fun j => by
    have h1 : mk (w.take j) * letter w[j.val] * mk (w.drop (j + 1)) = mk w := by
      rw [← mk_take_succ w j.isLt, FreeGroup.mul_mk, List.take_append_drop]
    have h2 : mk ((w.drop j).take (j + 1 - j)) = letter w[j.val] := by
      rw [mk_take_succ_sub w le_rfl j.isLt, Nat.sub_self, List.take_zero, mk_nil, one_mul]
    rw [letterCobracket, map_smul, map_sub, push_single, push_single, h1, mul_one, hV,
      cutLoop_self, cutLoop, h2]
  have hend : H o' w.length =
      -(1 / 2 : K) • V 0 w.length + (1 / 2 : K) • (V 0 0 - V 0 w.length) := by
    have e := Finset.sum_range_sub (fun i => V i w.length) w.length
    have e' : ∀ i ∈ Finset.range w.length, halfOrder K o' (b i) • V i w.length -
        halfOrder K o' (a (i + 1)) • V (i + 1) w.length =
          -(1 / 2 : K) • (V (i + 1) w.length - V i w.length) := fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [ha i hi, hb i hi, halfOrder_of_gt ((entry_lt _).trans_le ho'),
        halfOrder_of_gt ((exit_lt _).trans_le ho')]
      module
    rw [hH, halfOrder_of_lt ho, Finset.sum_congr rfl e', ← Finset.smul_sum, e, hself]
    module
  have hsum : ∑ j ∈ Finset.range (w.length + 1), ∑ i ∈ Finset.range j,
      ((endLinking (a i) (b i) (a j) (b j) : K) / 2) • V i j =
      ∑ j ∈ Finset.range (w.length + 1), (H (b j) j - H (a j) j) -
        ((∑ i ∈ Finset.range (w.length + 1), endSign (b i) (a i) : ℤ) / 2 : K) • V 0 0 := by
    rw [← Finset.sum_congr rfl fun j _ => hcol j, Finset.sum_add_distrib, eq_sub_iff_add_eq]
    simp only [hself, ← Finset.sum_smul, halfOrder, Int.cast_sum, Finset.sum_div]
  have htel := Finset.sum_range_sub (fun j => V 0 j) w.length
  rw [Finset.sum_range fun j => V 0 (j + 1) - V 0 j] at htel
  have hH0 : H o 0 = 0 := by simp [H, ha0, halfOrder_self]
  have hV0 : V 0 w.length = Finsupp.single (ConjClasses.mk (mk w), 1) 1 := by
    simp [hV, cutLoop, ← FreeGroup.one_eq_mk]
  rw [hsum, sum_pieces w.length a b H, ha0, hbm, hH0, hend, Finset.sum_range,
    Finset.sum_congr rfl fun j _ => hpair j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, htel, selfIntersection, basedCobracket_mk, wordCobracket_eq_sum,
    Finset.sum_congr rfl fun j _ => hletter j, Finset.sum_comm]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_halfSign_exit_sub_entry]
  rw [← hV0, ← cutLoop_self w 0, ← hV]
  module

end FurtherTheory.GoldmanTuraev

end
