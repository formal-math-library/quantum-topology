import Canon.GroupTheory.Coxeter.Parabolic
import Canon.Lemmas.Links3.Coxeter.Matsumoto

/-!
# Standard parabolic subgroups and minimal coset representatives

Let `T` be a set of indices of a Coxeter system. An element of the parabolic subgroup `W_T` has a
reduced word with letters in `T`. An element `w` without right descents in `T` is the shortest
element of its coset `w W_T`, and lengths add in this coset.

* `Published3.Coxeter.exists_isReduced_of_mem_parabolicSubgroup`: reduced words of `W_T`.
* `Published3.Coxeter.simple_mem_parabolicSubgroup_iff`: the simple reflections in `W_T`.
* `Published3.Coxeter.length_mul_of_mem_parabolicSubgroup`: lengths add.
* `Published3.Coxeter.simple_mul_eq_mul_simple_of_isRightDescent`: Deodhar's lemma.
-/

namespace Published3.Coxeter

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {T : Set B}

/-- Every word has a reduced subword with the same value. -/
theorem exists_isReduced_sublist (ω : List B) :
    ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  induction ω with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [CoxeterSystem.IsReduced], rfl⟩
  | cons i ω ih =>
    obtain ⟨u, hu, hr, he⟩ := ih
    by_cases hd : cs.IsLeftDescent (cs.wordProd u) i
    · obtain ⟨j, hj, hje⟩ := exists_eraseIdx_of_isLeftDescent cs hd
      refine ⟨u.eraseIdx j, ((List.eraseIdx_sublist u j).trans hu).cons i, ?_, ?_⟩
      · rw [cs.isLeftDescent_iff, hr.eq] at hd
        rw [CoxeterSystem.IsReduced, ← hje, List.length_eraseIdx_of_lt hj]
        omega
      · rw [← hje, he, wordProd_cons]
    · refine ⟨i :: u, hu.cons_cons i, ?_, by rw [wordProd_cons, he, wordProd_cons]⟩
      rw [cs.not_isLeftDescent_iff] at hd
      rw [CoxeterSystem.IsReduced, wordProd_cons, hd, hr.eq, List.length_cons]

/-- A word with letters in `T` has its value in `W_T`. -/
theorem wordProd_mem_parabolicSubgroup {ω : List B} (h : ∀ x ∈ ω, x ∈ T) :
    cs.wordProd ω ∈ cs.parabolicSubgroup T :=
  list_prod_mem fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨t, h t ht, rfl⟩

/-- An element of `W_T` has a reduced word with letters in `T`. -/
theorem exists_isReduced_of_mem_parabolicSubgroup {w : W} (hw : w ∈ cs.parabolicSubgroup T) :
    ∃ ω : List B, (∀ x ∈ ω, x ∈ T) ∧ cs.IsReduced ω ∧ cs.wordProd ω = w := by
  have key : ∃ ω : List B, (∀ x ∈ ω, x ∈ T) ∧ cs.wordProd ω = w := by
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨[t], by simpa using ht, by simp⟩
    | one => exact ⟨[], by simp, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u ++ v, fun x hx => (List.mem_append.1 hx).elim (hu x) (hv x), wordProd_append ..⟩
    | inv x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u.reverse, fun x hx => hu x (List.mem_reverse.1 hx), cs.wordProd_reverse u⟩
  obtain ⟨ω, hω, rfl⟩ := key
  obtain ⟨u, hu, hr, he⟩ := exists_isReduced_sublist cs ω
  exact ⟨u, fun x hx => hω x (hu.subset hx), hr, he⟩

/-- A simple reflection lies in `W_T` only when its index lies in `T`. -/
theorem simple_mem_parabolicSubgroup_iff {s : B} :
    cs.simple s ∈ cs.parabolicSubgroup T ↔ s ∈ T := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure ⟨s, h, rfl⟩⟩
  obtain ⟨ω, hT, hr, he⟩ := exists_isReduced_of_mem_parabolicSubgroup cs h
  have hlen : ω.length = 1 := by rw [← hr.eq, he, cs.length_simple]
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hlen
  rw [wordProd_singleton] at he
  rw [← simple_injective cs he]
  exact hT t (List.mem_singleton_self t)

/-- In the coset of a shortest element lengths add. -/
theorem length_mul_of_le {w u : W} (hw : ∀ v ∈ cs.parabolicSubgroup T, cs.length w ≤ cs.length (w * v))
    (hu : u ∈ cs.parabolicSubgroup T) : cs.length (w * u) = cs.length w + cs.length u := by
  obtain ⟨ω, hT, hr, rfl⟩ := exists_isReduced_of_mem_parabolicSubgroup cs hu
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced w
  clear hu
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω t ih =>
    have hr' : cs.IsReduced ω := by
      have := hr.take ω.length
      rwa [List.take_left] at this
    have ih' := ih (fun x hx => hT x (List.mem_append_left _ hx)) hr'
    have hl := hr.eq
    rw [hr'.eq] at ih'
    rw [List.length_append, List.length_singleton] at hl
    rw [hl]
    rw [wordProd_append, wordProd_singleton, ← mul_assoc]
    by_cases hd : cs.IsRightDescent (cs.wordProd (α ++ ω)) t
    · exfalso
      obtain ⟨j, hj, he⟩ := cs.exists_eraseIdx_of_isRightDescent hd
      by_cases hja : j < α.length
      · rw [List.eraseIdx_append_of_lt_length hja, wordProd_append, wordProd_append] at he
        have h1 : cs.wordProd (α.eraseIdx j) = cs.wordProd α *
            (cs.wordProd ω * cs.simple t * (cs.wordProd ω)⁻¹) := by
          rw [← mul_assoc, ← mul_assoc, he, mul_inv_cancel_right]
        have h2 := hw (cs.wordProd ω * cs.simple t * (cs.wordProd ω)⁻¹)
          (mul_mem (mul_mem (wordProd_mem_parabolicSubgroup cs fun x hx =>
            hT x (List.mem_append_left _ hx)) (Subgroup.subset_closure ⟨t, hT t (by simp), rfl⟩))
            (inv_mem (wordProd_mem_parabolicSubgroup cs fun x hx =>
              hT x (List.mem_append_left _ hx))))
        rw [← h1, hα.eq] at h2
        have h3 := cs.length_wordProd_le (α.eraseIdx j)
        rw [List.length_eraseIdx_of_lt hja] at h3
        omega
      · rw [List.eraseIdx_append_of_length_le (by omega), wordProd_append, wordProd_append,
          mul_assoc, mul_right_inj] at he
        have h1 := cs.length_wordProd_le (ω.eraseIdx (j - α.length))
        rw [← he, ← wordProd_singleton, ← wordProd_append, hl] at h1
        have := List.length_eraseIdx_le ω (j - α.length)
        omega
    · rw [cs.not_isRightDescent_iff, wordProd_append] at hd
      rw [hd, ih', add_assoc]

/-- An element without right descents in `T` is the shortest element of its coset of `W_T`. -/
theorem length_le_length_mul {w u : W} (hw : ∀ t ∈ T, ¬cs.IsRightDescent w t)
    (hu : u ∈ cs.parabolicSubgroup T) : cs.length w ≤ cs.length (w * u) := by
  obtain ⟨v, hv, hmin⟩ : ∃ v ∈ cs.parabolicSubgroup T, ∀ v' ∈ cs.parabolicSubgroup T,
      cs.length (w * v) ≤ cs.length (w * v') := by
    obtain ⟨v, hv, h⟩ := WellFounded.has_min (measure fun v => cs.length (w * v)).wf
      (cs.parabolicSubgroup T : Set W) ⟨1, one_mem _⟩
    exact ⟨v, hv, fun v' hv' => not_lt.1 (h v' hv')⟩
  have hadd : ∀ x ∈ cs.parabolicSubgroup T,
      cs.length (w * v * x) = cs.length (w * v) + cs.length x := fun x hx =>
    length_mul_of_le cs (fun y hy => by rw [mul_assoc]; exact hmin _ (mul_mem hv hy)) hx
  have hv1 : v⁻¹ = 1 := by
    by_contra hne
    obtain ⟨ω, hT, hr, he⟩ := exists_isReduced_of_mem_parabolicSubgroup cs (inv_mem hv)
    rcases List.eq_nil_or_concat' ω with rfl | ⟨ω', t, rfl⟩
    · exact hne (by rw [← he, wordProd_nil])
    · have ht : t ∈ T := hT t (by simp)
      refine hw t ht ?_
      have h1 := hadd v⁻¹ (inv_mem hv)
      have h2 := hadd (v⁻¹ * cs.simple t)
        (mul_mem (inv_mem hv) (Subgroup.subset_closure ⟨t, ht, rfl⟩))
      rw [mul_inv_cancel_right] at h1
      rw [← mul_assoc, mul_inv_cancel_right] at h2
      have h3 : v⁻¹ * cs.simple t = cs.wordProd ω' := by
        rw [← he, wordProd_append, wordProd_singleton, mul_assoc, cs.simple_mul_simple_self, mul_one]
      have h4 := cs.length_wordProd_le ω'
      rw [← he, hr.eq, List.length_append, List.length_singleton] at h1
      rw [h3] at h2
      rw [CoxeterSystem.IsRightDescent]
      omega
  have : v = 1 := inv_eq_one.1 hv1
  simpa [this] using hmin u hu

/-- In the coset of an element without right descents in `T` lengths add. -/
theorem length_mul_of_mem_parabolicSubgroup {w u : W} (hw : ∀ t ∈ T, ¬cs.IsRightDescent w t)
    (hu : u ∈ cs.parabolicSubgroup T) : cs.length (w * u) = cs.length w + cs.length u :=
  length_mul_of_le cs (fun _ hv => length_le_length_mul cs hw hv) hu

/-- **Deodhar's lemma**: if `w` has no right descent in `T` but `s w` has the right descent `t ∈ T`,
then `s w = w t`. -/
theorem simple_mul_eq_mul_simple_of_isRightDescent {w : W} (hw : ∀ t ∈ T, ¬cs.IsRightDescent w t)
    {s t : B} (ht : t ∈ T) (hd : cs.IsRightDescent (cs.simple s * w) t) :
    cs.simple s * w = w * cs.simple t := by
  have h1 := cs.not_isRightDescent_iff.1 (hw t ht)
  have h2 := cs.isRightDescent_iff.1 hd
  have h3 : cs.length (w * cs.simple t) ≤ cs.length (cs.simple s * w * cs.simple t) + 1 := by
    have := cs.length_mul_le (cs.simple s) (cs.simple s * w * cs.simple t)
    rw [cs.length_simple, ← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul] at this
    omega
  rcases cs.length_simple_mul w s with h | h
  · exact cs.simple_mul_eq_mul_simple_of_length h h1 (by omega)
  · omega

end Published3.Coxeter
