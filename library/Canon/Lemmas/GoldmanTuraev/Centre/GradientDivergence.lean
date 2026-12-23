/-
The divergence of a cyclic gradient is the divergence cobracket.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceCocycle
import Canon.Lemmas.GoldmanTuraev.Algebra.Gradient
import Canon.Lemmas.GoldmanTuraev.Centre.Gradient

/-!
# The divergence of a cyclic gradient

A pair of occurrences of one letter in a cyclic word is a pair of words `p`, `q` that are read as
`p a q`, where `a` is the first letter of `p`.  So the tangential divergence of the cyclic
gradient of a series of cyclic words is its divergence cobracket.

## Main results

* `GoldmanTuraev.pairClass_tdivLift_cyclicGradient`.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- A coefficient of the cyclic word of `w`, times the symmetry of the word. -/
def rotationWeight (j : CyclicSeries K (Fin n)) (w : List (Fin n)) : K :=
  rotationCount w * j ↑w

theorem rotationWeight_rotate (j : CyclicSeries K (Fin n)) (w : List (Fin n)) (i : ℕ) :
    rotationWeight j (w.rotate i) = rotationWeight j w := by
  rw [rotationWeight, rotationWeight, rotationCount_rotate, coe_rotate]

/-- The weights of the pairs of words `p`, `q` of two cyclic words, read `p a q` with `a` the
first letter of `p`. -/
def repeatSum (j : CyclicSeries K (Fin n)) (c d : Cycle (Fin n)) : K :=
  ∑ p ∈ c.lists.toFinset, ∑ q ∈ d.lists.toFinset,
    if p = [] then 0 else rotationWeight j (p ++ p.take 1 ++ q)

/-- **The pairs of equal letters in the words of the series are the pairs of words read with a
repeated first letter.** -/
theorem sum_cyclicWords_repeat (j : CyclicSeries K (Fin n)) (c d : Cycle (Fin n)) :
    ∑ u ∈ cyclicWords n (c.length + d.length + 1), ∑ w ∈ u.lists.toFinset,
      ∑ k ∈ range (c.length + d.length),
        (if w[k + 1]? = w[0]? ∧ (↑(w.take (k + 1)) : Cycle (Fin n)) = c ∧
            (↑(w.drop (k + 2)) : Cycle (Fin n)) = d then rotationWeight j w else 0) =
      repeatSum j c d := by
  have hmem : ∀ {u : Cycle (Fin n)} {w : List (Fin n)},
      w ∈ u.lists.toFinset ↔ (↑w : Cycle (Fin n)) = u := by
    intro u w
    rw [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq]
  rw [repeatSum, ← sum_product' c.lists.toFinset d.lists.toFinset fun p q =>
      if p = [] then 0 else rotationWeight j (p ++ p.take 1 ++ q),
    sum_congr rfl fun (x : List (Fin n) × List (Fin n)) _ =>
      (ite_not (x.1 = []) (rotationWeight j (x.1 ++ x.1.take 1 ++ x.2)) 0).symm,
    ← sum_filter, sum_congr rfl fun u _ => sum_sigma' u.lists.toFinset
      (fun _ => range (c.length + d.length)) fun w k =>
        if w[k + 1]? = w[0]? ∧ (↑(w.take (k + 1)) : Cycle (Fin n)) = c ∧
          (↑(w.drop (k + 2)) : Cycle (Fin n)) = d then rotationWeight j w else 0,
    sum_sigma', ← sum_filter]
  refine sum_nbij' (fun a => (a.2.1.take (a.2.2 + 1), a.2.1.drop (a.2.2 + 2)))
    (fun x => ⟨↑(x.1 ++ x.1.take 1 ++ x.2), x.1 ++ x.1.take 1 ++ x.2, x.1.length - 1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, w, k⟩ h
    simp only [mem_filter, mem_sigma, mem_product, hmem, mem_cyclicWords, mem_range] at h ⊢
    obtain ⟨⟨hu, hw, hk⟩, -, hc, hd⟩ := h
    refine ⟨⟨hc, hd⟩, List.ne_nil_of_length_pos ?_⟩
    rw [List.length_take, ← Cycle.length_coe w, hw, hu]
    omega
  · rintro ⟨p, q⟩ h
    simp only [mem_filter, mem_sigma, mem_product, hmem, mem_cyclicWords, mem_range] at h ⊢
    obtain ⟨⟨hp, hq⟩, hne⟩ := h
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    subst hp hq
    simp only [Cycle.length_coe]
    simp [List.drop_append]
    exact ⟨by omega, by rw [List.drop_of_length_le (by omega), List.nil_append]⟩
  · rintro ⟨u, w, k⟩ h
    simp only [mem_filter, mem_sigma, hmem, mem_cyclicWords, mem_range] at h
    obtain ⟨⟨hu, hw, hk⟩, he, hc, hd⟩ := h
    have hlen : w.length = c.length + d.length + 1 := by rw [← Cycle.length_coe w, hw, hu]
    have e : w.take (k + 1) ++ (w.take (k + 1)).take 1 ++ w.drop (k + 2) = w := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil
        (List.ne_nil_of_length_pos (l := w) (by omega))
      have ht : t[k]'(by simp at hlen; omega) = a := by
        simpa [List.getElem?_eq_getElem (show k < t.length by simp at hlen; omega)] using he
      simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.cons_append,
        List.append_assoc, List.nil_append]
      rw [← ht, ← List.drop_eq_getElem_cons (show k < t.length by simp at hlen; omega)]
      simp [List.take_append_drop]
    simp only [e, hw, List.length_take, Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨p, q⟩ h
    simp only [mem_filter] at h
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h.2
    simp [List.drop_append]
  · rintro ⟨u, w, k⟩ h
    simp only [mem_filter, mem_sigma, hmem, mem_cyclicWords, mem_range] at h
    obtain ⟨⟨hu, hw, hk⟩, he, hc, hd⟩ := h
    have hlen : w.length = c.length + d.length + 1 := by rw [← Cycle.length_coe w, hw, hu]
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (l := w) (by omega))
    have ht : t[k]'(by simp at hlen; omega) = a := by
      simpa [List.getElem?_eq_getElem (show k < t.length by simp at hlen; omega)] using he
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.cons_append,
      List.append_assoc, List.nil_append]
    rw [← ht, ← List.drop_eq_getElem_cons (show k < t.length by simp at hlen; omega)]
    simp [List.take_append_drop]

/-- The divergence cobracket by the pairs of words read with a repeated first letter. -/
theorem divCobracket_eq_repeatSum (j : CyclicSeries K (Fin n)) (c d : Cycle (Fin n)) :
    divCobracket j (c, d) = repeatSum j c d - repeatSum j d c := by
  rw [← sum_cyclicWords_repeat, ← sum_cyclicWords_repeat, add_comm d.length c.length,
    ← sum_sub_distrib, divCobracket, extendCobracket]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_sub_distrib]
  have hlen : (cycleWord u).length = c.length + d.length + 1 := by
    rw [length_cycleWord, mem_cyclicWords.1 hu]
  let F : List (Fin n) → K := fun w => ∑ k ∈ range (c.length + d.length),
    ((if w[k + 1]? = w[0]? ∧ (↑(w.take (k + 1)) : Cycle (Fin n)) = c ∧
        (↑(w.drop (k + 2)) : Cycle (Fin n)) = d then (1 : K) else 0) -
      if w[k + 1]? = w[0]? ∧ (↑(w.take (k + 1)) : Cycle (Fin n)) = d ∧
        (↑(w.drop (k + 2)) : Cycle (Fin n)) = c then 1 else 0)
  have hF : wordCobracket (cycleWord u) (c, d) =
      ∑ i ∈ range (cycleWord u).length, F ((cycleWord u).rotate i) := by
    rw [wordCobracket, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun i _ => ?_
    have hl : ((cycleWord u).rotate i).length = c.length + d.length + 1 := by
      rw [List.length_rotate, hlen]
    obtain ⟨x, A, hA⟩ := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (l := (cycleWord u).rotate i) (by omega))
    rw [hA] at hl ⊢
    simp only [List.length_cons, add_left_inj] at hl
    dsimp only [F]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, hl]
    refine sum_congr rfl fun k _ => ?_
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.take_succ_cons,
      List.drop_succ_cons, Prod.mk.injEq]
    by_cases hx : A[k]? = some x
    · simp only [hx, if_true, true_and]
      congr 1
      exact if_congr and_comm rfl rfl
    · simp [hx]
  rw [hF, sum_range_rotate, coe_cycleWord, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have hwu : (↑w : Cycle (Fin n)) = u :=
    Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)
  obtain ⟨i, hi⟩ : ∃ i, cycleWord u = w.rotate i := by
    rw [← hwu]
    exact exists_cycleWord_eq_rotate w
  rw [nsmul_eq_mul, hi, rotationCount_rotate, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [rotationWeight, hwu]
  split_ifs <;> ring

/-- **The divergence of a cyclic gradient is the divergence cobracket.** -/
theorem pairClass_tdivLift_cyclicGradient (j : CyclicSeries K (Fin n)) :
    pairClass (tdivLift (cyclicGradient j)) = divCobracket j := by
  funext cd
  obtain ⟨c, d⟩ := cd
  rw [pairClass_apply, tdivLift_apply, divCobracket_eq_repeatSum, repeatSum, repeatSum,
    sum_comm (s := d.lists.toFinset), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [extend_gen, coeff_sum_commutator, coeff_doubleDeriv]
  rw [sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun q _ => ?_
    cases p with
    | nil => simp
    | cons a t =>
      simp [coeff_cyclicGradient, rotationWeight, List.append_assoc]
  · refine sum_nbij' (fun q => q.rotate (q.length - 1)) (fun q => q.rotate 1) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hq ⊢
      rw [coe_rotate, hq]
    · intro q hq
      simp only [Multiset.mem_toFinset, Cycle.mem_lists_iff_coe_eq] at hq ⊢
      rw [coe_rotate, hq]
    · intro q _
      rw [List.rotate_rotate]
      rcases eq_or_ne q [] with rfl | hq
      · simp
      · rw [Nat.sub_add_cancel (List.length_pos_iff.2 hq), List.rotate_length]
    · intro q _
      rw [List.rotate_rotate, List.length_rotate]
      rcases eq_or_ne q [] with rfl | hq
      · simp
      · rw [Nat.add_sub_cancel' (List.length_pos_iff.2 hq), List.rotate_length]
    · intro q _
      rcases List.eq_nil_or_concat q with rfl | ⟨l, a, rfl⟩
      · simp
      rw [List.concat_eq_append, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.rotate_append_length_eq, List.singleton_append, if_neg (List.cons_ne_nil _ _),
        List.getLast?_concat, List.dropLast_concat]
      simp only [Option.some.injEq, sum_ite_eq, mem_univ, if_true, coeff_cyclicGradient,
        List.take_succ_cons, List.take_zero]
      rw [show a :: l ++ [a] ++ p = (a :: l) ++ (a :: p) by simp,
        show (rotationCount (a :: (p ++ a :: l)) : K) * j ↑(a :: (p ++ a :: l)) =
          rotationWeight j ((a :: p) ++ (a :: l)) from rfl,
        ← List.rotate_append_length_eq (a :: l) (a :: p), rotationWeight_rotate]

end GoldmanTuraev

end
