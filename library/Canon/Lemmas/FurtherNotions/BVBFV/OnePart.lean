/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Mathlib.Data.List.Duplicate
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Formal functions on one vector space

On a vector space whose coordinates are even a formal function is a sequence of symmetric
multilinear forms, and on one whose coordinates are odd a sequence of alternating forms.

## Main results

* `FurtherNotions.OnePart.mem_formalFunctionals_iff_symmetric`
* `FurtherNotions.OnePart.mem_formalFunctionals_iff_alternating`
-/

open BVBFV Function

universe u

namespace FurtherNotions.OnePart

variable {V : Type u} {n : ℕ}

/-- The word with the letters `v`. -/
def word (v : Fin n → V) : List (Σ _ : PUnit.{u + 1}, V) :=
  List.ofFn fun k => ⟨.unit, v k⟩

/-- Every word has this form. -/
theorem exists_word (l : List (Σ _ : PUnit.{u + 1}, V)) : ∃ v : Fin l.length → V, word v = l :=
  ⟨fun k => (l.get k).2, List.ofFn_get l⟩

/-- Changing a letter. -/
theorem word_update [DecidableEq (Fin n)] (v : Fin n → V) (i : Fin n) (x : V) :
    word (update v i x) = (word v).set i ⟨.unit, x⟩ := by
  refine List.ext_getElem (by simp [word]) fun k h _ => ?_
  rw [List.getElem_set]
  simp only [word, List.getElem_ofFn, update_apply, Fin.ext_iff, @eq_comm ℕ k]
  split_ifs <;> rfl

/-- A word with the letter of a given place replaced. -/
theorem word_update_eq_append [DecidableEq (Fin n)] (v : Fin n → V) (i : Fin n) (x : V) :
    word (update v i x) = (word v).take i ++ ⟨.unit, x⟩ :: (word v).drop (i + 1) := by
  rw [word_update, List.set_eq_take_append_cons_drop, if_pos (by simp [word])]

/-- Exchanging two neighbouring letters is a transposition of the places. -/
theorem exists_word_swap (pre post : List (Σ _ : PUnit.{u + 1}, V)) (x y : Σ _ : PUnit.{u + 1}, V) :
    ∃ (n : ℕ) (v : Fin n → V) (i j : Fin n), i ≠ j ∧ pre ++ x :: y :: post = word v ∧
      pre ++ y :: x :: post = word (v ∘ Equiv.swap i j) := by
  obtain ⟨v, hv⟩ := exists_word (pre ++ x :: y :: post)
  have hi : pre.length < (pre ++ x :: y :: post).length := by simp
  have hj : pre.length + 1 < (pre ++ x :: y :: post).length := by simp
  have hget : ∀ k, (⟨.unit, v k⟩ : Σ _ : PUnit.{u + 1}, V) = (pre ++ x :: y :: post)[k] :=
    fun k => by
      have h := List.getElem_of_eq hv (i := k) (by simpa only [word, List.length_ofFn] using k.2)
      exact (List.getElem_ofFn _).symm.trans h
  refine ⟨_, v, ⟨pre.length, hi⟩, ⟨pre.length + 1, hj⟩, by simp, hv.symm, ?_⟩
  rw [Equiv.comp_swap_eq_update, word_update, word_update, hget, hget, hv]
  simp

/-- If exchanging neighbouring letters multiplies a function of words by `ε`, rearranging the
letters multiplies it by a power of `ε`. -/
theorem exists_pow_of_perm {f : List (Σ _ : PUnit.{u + 1}, V) → ℝ} {ε : ℝ}
    (h : ∀ pre post x y, f (pre ++ x :: y :: post) = ε * f (pre ++ y :: x :: post))
    {l l' : List (Σ _ : PUnit.{u + 1}, V)} (hl : l.Perm l') :
    ∃ k : ℕ, ∀ pre, f (pre ++ l) = ε ^ k * f (pre ++ l') := by
  induction hl with
  | nil => exact ⟨0, by simp⟩
  | cons x _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, fun pre => by simpa using hk (pre ++ [x])⟩
  | swap x y l => exact ⟨1, fun pre => by rw [pow_one, h]⟩
  | trans _ _ ih ih' =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := ih'
    exact ⟨k + k', fun pre => by rw [hk, hk', pow_add, mul_assoc]⟩

variable [AddCommGroup V] [Module ℝ V] {d : ℤ}

/-- A function of words is linear in every letter when its values on the words of each length are
those of a multilinear form. -/
theorem exists_multilinearMap_iff (f : List (Σ _ : PUnit.{u + 1}, V) → ℝ) :
    ((∀ (pre post) (i : PUnit) (v v' : V),
        f (pre ++ ⟨i, v + v'⟩ :: post) = f (pre ++ ⟨i, v⟩ :: post) + f (pre ++ ⟨i, v'⟩ :: post)) ∧
      ∀ (pre post) (i : PUnit) (c : ℝ) (v : V),
        f (pre ++ ⟨i, c • v⟩ :: post) = c • f (pre ++ ⟨i, v⟩ :: post)) ↔
    ∃ φ : ∀ n, MultilinearMap ℝ (fun _ : Fin n => V) ℝ, ∀ n v, f (word v) = φ n v := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun n =>
      { toFun := fun v => f (word v)
        map_update_add' := fun v i x y => ?_
        map_update_smul' := fun v i c x => ?_ }, fun n v => rfl⟩
    · simp only [word_update_eq_append, h₁]
    · simp only [word_update_eq_append, h₂]
  · rintro ⟨φ, h⟩
    have key : ∀ (pre post : List (Σ _ : PUnit.{u + 1}, V)), ∃ (n : ℕ) (v : Fin n → V) (i : Fin n),
        ∀ x, pre ++ ⟨.unit, x⟩ :: post = word (update v i x) := fun pre post => by
      obtain ⟨v, hv⟩ := exists_word (pre ++ ⟨.unit, 0⟩ :: post)
      refine ⟨_, v, ⟨pre.length, by simp⟩, fun x => ?_⟩
      rw [word_update, hv, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
    refine ⟨fun pre post _ v v' => ?_, fun pre post _ c v => ?_⟩
    · obtain ⟨n, w, i, hw⟩ := key pre post
      rw [hw, hw, hw, h, h, h, (φ n).map_update_add]
    · obtain ⟨n, w, i, hw⟩ := key pre post
      rw [hw, hw, h, h, (φ n).map_update_smul]

/-- **On a space with even coordinates a formal function is a sequence of symmetric multilinear
forms.** -/
theorem mem_formalFunctionals_iff_symmetric (hd : Even d)
    (f : List (⟨PUnit, fun _ => V, fun _ => d⟩ : GradedSpace.{u}).Point → ℝ) :
    f ∈ formalFunctionals _ ℝ ↔ ∃ φ : ∀ n, MultilinearMap ℝ (fun _ : Fin n => V) ℝ,
      (∀ n v (σ : Equiv.Perm (Fin n)), φ n (v ∘ σ) = φ n v) ∧ ∀ n v, f (word v) = φ n v := by
  have hs : koszulSign ℝ d d = 1 := koszulSign_of_even d hd
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨φ, hφ⟩ := (exists_multilinearMap_iff f).1 ⟨h₁, h₂⟩
    refine ⟨φ, fun n v σ => ?_, hφ⟩
    obtain ⟨k, hk⟩ := exists_pow_of_perm (f := f) (ε := 1) (fun pre post x y => by
      rw [h₃, hs]) (σ.ofFn_comp_perm fun k => (⟨.unit, v k⟩ : Σ _ : PUnit.{u + 1}, V))
    have h := hk []
    rw [one_pow, one_mul] at h
    rw [← hφ, ← hφ]
    exact h
  · rintro ⟨φ, hσ, hφ⟩
    obtain ⟨h₁, h₂⟩ := (exists_multilinearMap_iff f).2 ⟨φ, hφ⟩
    refine ⟨h₁, h₂, fun pre post x y => ?_⟩
    obtain ⟨n, v, i, j, -, h, h'⟩ := exists_word_swap pre post x y
    rw [h, h', hs, one_mul, hφ, hφ, hσ]

/-- **On a space with odd coordinates a formal function is a sequence of alternating forms.** -/
theorem mem_formalFunctionals_iff_alternating (hd : Odd d)
    (f : List (⟨PUnit, fun _ => V, fun _ => d⟩ : GradedSpace.{u}).Point → ℝ) :
    f ∈ formalFunctionals _ ℝ ↔
      ∃ φ : ∀ n, V [⋀^Fin n]→ₗ[ℝ] ℝ, ∀ n v, f (word v) = φ n v := by
  have hs : koszulSign ℝ d d = -1 := by simp [koszulSign, Int.negOnePow_odd _ (hd.mul hd)]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨φ, hφ⟩ := (exists_multilinearMap_iff f).1 ⟨h₁, h₂⟩
    refine ⟨fun n => { φ n with map_eq_zero_of_eq' := fun v i j hij hne => ?_ }, hφ⟩
    have hdup : ¬ (word v).Nodup := fun h =>
      hne (List.nodup_ofFn.1 h (Sigma.ext rfl (heq_of_eq hij)))
    obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.2 hdup
    obtain ⟨r, hr⟩ := (List.duplicate_iff_sublist.1 hx).exists_perm_append
    obtain ⟨k, hk⟩ := exists_pow_of_perm (f := f) (ε := koszulSign ℝ d d)
      (fun pre post x y => h₃ pre post x y) hr
    have h0 : f (x :: x :: r) = 0 := by
      have h := h₃ [] r x x
      rw [hs, neg_one_mul, List.nil_append] at h
      exact self_eq_neg.1 h
    exact (hφ n v).symm.trans ((hk []).trans (by simpa using Or.inr h0))
  · rintro ⟨φ, hφ⟩
    obtain ⟨h₁, h₂⟩ := (exists_multilinearMap_iff f).2 ⟨fun n => (φ n).toMultilinearMap, hφ⟩
    refine ⟨h₁, h₂, fun pre post x y => ?_⟩
    obtain ⟨n, v, i, j, hij, h, h'⟩ := exists_word_swap pre post x y
    rw [h, h', hs, hφ, hφ, (φ n).map_swap v hij]
    simp

end FurtherNotions.OnePart
