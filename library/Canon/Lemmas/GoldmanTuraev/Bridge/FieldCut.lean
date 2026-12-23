/-
The exponential field of the gradient of the value of a word.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.Transport
import Canon.Lemmas.GoldmanTuraev.Bridge.Cut

/-!
# The components of the exponential field of a word

The component at `k` of the exponential field of the gradient of the value of a word is a sum over
the letters of the cuts before and after them, and, forgetting `T`, of the values of the turned
word, each counted by how often its gap passes the side `2 k`.

## Main definitions

* `GoldmanTuraev.Gap.below k a`: whether the side `a` is at most `2 k`.

## Main results

* `GoldmanTuraev.forgetExtra_expField_thetaExp`: the components.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

/-- `1` if the side `a` is at most `2 k`. -/
def Gap.below (k : ℕ) (a : ℤ) : ℤ :=
  if a ≤ 2 * (k : ℤ) then 1 else 0

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A series linear in `T` that commutes with the exponential of a letter vanishes. -/
theorem eq_zero_of_commute_exp_gen {c : Ass K (Fin (n + 1))} (hc : IsLinearExtra c) (k : Fin n)
    (h : exp (Ass.gen k.castSucc : Ass K (Fin (n + 1))) * c =
      c * exp (Ass.gen k.castSucc)) : c = 0 := by
  have h1 := commute_of_commute_exp
    (show Ass.coeff [] (Ass.gen k.castSucc : Ass K (Fin (n + 1))) = 0 by simp [Ass.coeff_gen]) h
  refine Ass.ext fun v => ?_
  rw [map_zero]
  by_contra hv
  have hmem : Fin.last n ∈ v := List.count_pos_iff.1 (by rw [hc v hv]; exact Nat.one_pos)
  exact hv (Ass.coeff_eq_zero_of_gen_mul_eq h1
    ⟨Fin.last n, hmem, (Fin.castSucc_ne_last k).symm⟩)

/-- The value of a word cut before the letter `i`, with the sides of the cut exchanged as in the
gradient: first the letters from `i` on, then `T`, then the letters before `i`. -/
def cutTerm (w : List (Gap.Letter n)) (i : ℕ) : Ass K (Fin (n + 1)) :=
  extend (thetaExp (FreeGroup.mk (w.drop i))) * extra *
    extend (thetaExp (FreeGroup.mk (w.take i)))

/-- Exchanging the sides of `T` gives the value of the word, in its order, with `T` in the cut. -/
theorem swapSides_eq_cutTerm (w : List (Gap.Letter n)) (i : ℕ) :
    swapSides (extend (thetaExp (FreeGroup.mk (w.take i))) * extra *
      extend (thetaExp (FreeGroup.mk (w.drop i)))) = cutTerm (K := K) w i :=
  swapSides_extend_extra_extend _ _

theorem hasExtraDegree_cutTerm (w : List (Gap.Letter n)) (i : ℕ) :
    HasExtraDegree 1 (cutTerm (K := K) w i) :=
  (isLinearExtra_extra.extend_mul_extend _ _).hasExtraDegree

theorem forgetExtra_cutTerm (w : List (Gap.Letter n)) {i : ℕ} (h : i ≤ w.length) :
    forgetExtra (cutTerm (K := K) w i) = thetaExp (FreeGroup.mk (w.rotate i)) := by
  rw [cutTerm, forgetExtra_mul_extend, forgetExtra_extend_mul, forgetExtra_extra, mul_one,
    thetaExp_rotate w h]

/-- A letter passes through the cuts before and after it. -/
theorem cutTerm_mul_letter (w : List (Gap.Letter n)) (P : Fin w.length) :
    cutTerm (K := K) w P.val * extend (thetaExp (letterElt w[P.val])) =
      extend (thetaExp (letterElt w[P.val])) * cutTerm w (P.val + 1) := by
  rw [cutTerm, cutTerm, List.drop_eq_getElem_cons P.isLt, mk_cons, map_mul, extend_mul,
    List.take_succ_eq_append_getElem P.isLt, ← FreeGroup.mul_mk, map_mul, extend_mul]
  simp only [mul_assoc, letterElt]

/-- The moments on the value of a word. -/
theorem partialMoment_thetaExp (m : ℕ) (w : List (Gap.Letter n)) :
    partialMoment (fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w))) m =
      ∑ P : Fin w.length, if (w[P.val].1 : ℕ) < m then cutTerm w P - cutTerm w (P + 1) else 0 := by
  rw [partialMoment_extraGradient, leibniz_thetaExp (cutDer_mul m), map_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [cutDer_letterElt]
  split_ifs with h
  · have e : ∀ a b c : Ass K (Fin (n + 1)), a * (extra * b - b * extra) * c =
        a * extra * (b * c) - a * b * extra * c := fun a b c => by
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [e, ← extend_mul, ← extend_mul, ← map_mul, ← mk_cons, ← List.drop_eq_getElem_cons P.isLt,
      ← map_mul (thetaExp (K := K)) (FreeGroup.mk _), letterElt, FreeGroup.mul_mk,
      ← List.take_succ_eq_append_getElem P.isLt, map_sub, swapSides_eq_cutTerm,
      swapSides_eq_cutTerm]
  · simp

/-- The share of a letter in the component `k` of the field. -/
def fieldTerm (w : List (Gap.Letter n)) (k : Fin n) (P : Fin w.length) : Ass K (Fin (n + 1)) :=
  if (w[P.val].1 : ℕ) < k then cutTerm w (P + 1) - cutTerm w P
  else if w[P.val].1 = k then (if w[P.val].2 then -cutTerm w P else cutTerm w (P + 1))
  else 0

/-- **The components of the field of a word.** -/
theorem expField_thetaExp (w : List (Gap.Letter n)) (k : Fin n) :
    expField (fun j => extraGradient j (thetaExp (K := K) (FreeGroup.mk w))) k.castSucc =
      ∑ P, fieldTerm w k P := by
  set v := fun j => extraGradient j (thetaExp (K := K) (FreeGroup.mk w))
  set c : Ass K (Fin (n + 1)) := exp (Ass.gen k.castSucc) with hc
  set c' : Ass K (Fin (n + 1)) := exp (-Ass.gen k.castSucc) with hc'
  have hk : Ass.coeff [] (Ass.gen k.castSucc : Ass K (Fin (n + 1))) = 0 := by
    simp [Ass.coeff_gen]
  have hcc : c * c' = 1 := Ass.exp_mul_exp_neg hk
  have hlin : HasExtraDegree 1 (expField v k.castSucc - ∑ P, fieldTerm w k P) := by
    refine (HasExtraDegree.expField
      (fun j => (isLinearExtra_extraGradient j _).hasExtraDegree) _).sub
      (HasExtraDegree.sum _ fun P _ => ?_)
    rw [fieldTerm]
    split_ifs
    · exact (hasExtraDegree_cutTerm _ _).sub (hasExtraDegree_cutTerm _ _)
    · exact (hasExtraDegree_cutTerm _ _).neg
    · exact hasExtraDegree_cutTerm _ _
    · exact HasExtraDegree.zero 1
  have hE : c * expField v k.castSucc - expField v k.castSucc * c =
      partialMoment v k * c - c * partialMoment v ((k : ℕ) + 1) := by
    rw [← tupleDer_exp_gen (expField v) k.castSucc, tupleDer_expField_exp_gen]
  have hP : ∀ P : Fin w.length,
      c * fieldTerm w k P - fieldTerm w k P * c =
        (if (w[P.val].1 : ℕ) < k then cutTerm w P - cutTerm w (P + 1) else 0) * c -
          c * (if (w[P.val].1 : ℕ) < k + 1 then cutTerm w P - cutTerm w (P + 1) else 0) := by
    intro P
    have hl := cutTerm_mul_letter (K := K) w P
    rw [thetaExp_letterElt] at hl
    rw [fieldTerm]
    rcases lt_trichotomy ((w[P.val].1 : ℕ)) k with h | h | h
    · rw [if_pos h, if_pos h, if_pos (Nat.lt_succ_of_lt h)]
      simp only [mul_sub, sub_mul]
      abel
    · have hi : w[P.val].1 = k := Fin.ext h
      have n1 : ¬(w[P.val].1 : ℕ) < k := by omega
      have n2 : (w[P.val].1 : ℕ) < k + 1 := by omega
      rw [if_neg n1, if_pos hi, if_neg n1, if_pos n2, zero_mul, zero_sub]
      cases hb : w[P.val].2 with
      | true =>
        rw [hb, if_pos rfl, hi, extend_exp_gen, ← hc] at hl
        have e : ∀ A B : Ass K (Fin (n + 1)), A * c = c * B →
            c * -A - -A * c = -(c * (A - B)) := fun A B hAB => by
          refine Subtype.ext ?_
          have := congrArg Subtype.val hAB
          simp only [Subalgebra.coe_mul] at this
          simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_neg, mul_neg, neg_mul,
            this, mul_sub]
          abel
        simpa using e _ _ hl
      | false =>
        have hne : extend (exp (-Ass.gen k) : Ass K (Fin n)) = c' := by
          rw [hc', extend, (Ass.isFilteredAlgHom_subst _).map_exp (by simp [Ass.coeff_gen]),
            map_neg]
          exact congrArg (fun x => exp (-x)) (extend_gen k)
        rw [hb, if_neg Bool.false_ne_true, hi, hne] at hl
        have hl' : c * cutTerm w P.val = cutTerm w (P.val + 1) * c := by
          have h1 := congrArg (fun x => c * x * c) hl
          simp only [mul_assoc] at h1
          rw [show c' * c = 1 from Ass.exp_neg_mul_exp hk, mul_one, ← mul_assoc c c', hcc,
            one_mul] at h1
          exact h1
        rw [if_neg Bool.false_ne_true, mul_sub, hl', neg_sub]
    · have n1 : ¬(w[P.val].1 : ℕ) < k := by omega
      have n2 : ¬(w[P.val].1 : ℕ) < k + 1 := by omega
      have n3 : ¬w[P.val].1 = k := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [if_neg n1, if_neg n3, if_neg n1, if_neg n2]
      simp
  refine sub_eq_zero.1 (eq_zero_of_commute_exp_gen hlin.isLinearExtra k ?_)
  rw [← sub_eq_zero, mul_sub, sub_mul, sub_sub_sub_comm, hE, mul_sum, sum_mul,
    ← sum_sub_distrib, sum_congr rfl fun P _ => hP P, sum_sub_distrib, ← sum_mul, ← mul_sum,
    ← partialMoment_thetaExp, ← partialMoment_thetaExp, sub_self]

/-- **The components of the field of a word, forgetting `T`**: the turned words, counted by how
often their gaps pass the side `2 k`. -/
theorem forgetExtra_expField_thetaExp (w : List (Gap.Letter n)) (k : Fin n) :
    forgetExtra (expField (fun j => extraGradient j (thetaExp (K := K) (FreeGroup.mk w)))
        k.castSucc) =
      ∑ P : Fin w.length, (Gap.below k (Gap.exit w[P.val]) •
          thetaExp (K := K) (FreeGroup.mk (w.rotate (P + 1))) -
        Gap.below k (Gap.entry w[P.val]) • thetaExp (FreeGroup.mk (w.rotate P))) := by
  rw [expField_thetaExp, map_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [fieldTerm]
  rcases hl : w[P.val] with ⟨i, b⟩
  have hik : i = k ↔ (i : ℕ) = (k : ℕ) := Fin.ext_iff
  rcases lt_trichotomy (i : ℕ) k with h | h | h
  · have h1 : Gap.below k (Gap.exit (i, b)) = 1 ∧ Gap.below k (Gap.entry (i, b)) = 1 := by
      cases b <;> simp [Gap.below, Gap.exit, Gap.entry] <;> omega
    simp [h, h1.1, h1.2, forgetExtra_cutTerm w P.isLt.le, forgetExtra_cutTerm w P.isLt]
  · cases b <;>
      simp [Gap.below, Gap.exit, Gap.entry, hik, h, forgetExtra_cutTerm w P.isLt.le,
        forgetExtra_cutTerm w P.isLt]
  · have h1 : Gap.below k (Gap.exit (i, b)) = 0 ∧ Gap.below k (Gap.entry (i, b)) = 0 := by
      cases b <;> simp [Gap.below, Gap.exit, Gap.entry] <;> omega
    simp [h.not_gt, hik, h.ne', h1.1, h1.2]

end GoldmanTuraev

end
