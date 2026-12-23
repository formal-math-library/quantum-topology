/-
The greatest element of a Coxeter group in the weak order.
-/
import Canon.Lemmas.Links3.Coxeter.Matsumoto
import Canon.Published3.Coxeter.WeakOrder

/-!
# Longest elements

* `Published3.Coxeter.le_of_forall_isLeftDescent`: an element with all simple reflections as left
  descents is the greatest element in the weak order.
-/

namespace Published3.Coxeter

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Every reduced word is the beginning of a reduced word of an element that has all simple
reflections as left descents. -/
theorem exists_isReduced_append {u : W} (h : ∀ i, cs.IsLeftDescent u i) {ω : List B}
    (hω : cs.IsReduced ω) : ∃ ω', cs.IsReduced (ω ++ ω') ∧ cs.wordProd (ω ++ ω') = u := by
  induction ω with
  | nil =>
    obtain ⟨ω', hr, he⟩ := cs.exists_isReduced u
    exact ⟨ω', hr, he.symm⟩
  | cons i ω ih =>
    obtain ⟨ω', hr, he⟩ := ih (hω.drop 1)
    obtain ⟨j, hj, hij⟩ := exists_eraseIdx_of_isLeftDescent cs (he.symm ▸ h i)
    rw [List.length_append] at hj
    have hj' : ω.length ≤ j := by
      by_contra hlt
      rw [not_le] at hlt
      rw [List.eraseIdx_append_of_lt_length hlt, wordProd_append, wordProd_append, ← mul_assoc,
        mul_left_inj, ← wordProd_cons] at hij
      have h1 := cs.length_wordProd_le (ω.eraseIdx j)
      rw [← hij, hω.eq, List.length_eraseIdx_of_lt hlt, List.length_cons] at h1
      omega
    rw [List.eraseIdx_append_of_length_le hj', he] at hij
    have he' : cs.wordProd (i :: ω ++ ω'.eraseIdx (j - ω.length)) = u := by
      rw [List.cons_append, wordProd_cons, ← hij, cs.simple_mul_simple_cancel_left]
    refine ⟨_, ?_, he'⟩
    rw [CoxeterSystem.IsReduced, he', ← he, hr.eq, List.length_append, List.length_append,
      List.length_cons, List.length_eraseIdx_of_lt (by omega)]
    omega

/-- An element that has all simple reflections as left descents is the greatest one in the weak
order. -/
theorem le_of_forall_isLeftDescent {u : W} (h : ∀ i, cs.IsLeftDescent u i) (w : W) :
    (weakOrder cs).le w u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨ω', hr, rfl⟩ := exists_isReduced_append h hω
  have h1 : cs.IsReduced ω' := by
    have h1 := hr.drop ω.length
    rwa [List.drop_left] at h1
  change _ + _ = _
  rw [hr.eq, wordProd_append, inv_mul_cancel_left, hω.eq, h1.eq, List.length_append]

end Published3.Coxeter
