/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Combination
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.SymmetricWord

/-!
# The representation of the surface group by a symmetric model

A symmetric polygon model represents the group of the symmetric word of `B, g₀, …, g_(n-1)`: the
letter `g_i` is the side pairing of index `i (n + 1)` and `B` carries the band of index `0` onto
the band of index `n`.  By the combination theorem only the identity keeps the middle of each band
in its band; in particular the representation is faithful.

## Main statements

* `CircleModel.exists_hom`: the representation.
-/

open FreeGroup (of)

namespace GarsideBaxter.HigherTeichmuller

/-- The shifted boundary word is a conjugate of the product of the inverse letters. -/
theorem shiftWord_boundaryWord {m : ℕ} (hm : Even m) :
    shiftWord (m + 1) (boundaryWord (m + 1)) = chainLetter (m + 1) 0 *
      (List.ofFn fun i => (chainLetter (m + 1) i)⁻¹).prod * (chainLetter (m + 1) 0)⁻¹ := by
  have h : ∀ i : Fin m, shiftWord (m + 1) (chainLetter (m + 1) i.castSucc) =
      (chainLetter (m + 1) i.succ)⁻¹ := fun i => by
    have hi : ((i.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simp
    simp only [chainLetter, Fin.val_succ, Fin.val_castSucc, Nat.even_add_one]
    split_ifs with he <;> simp [shiftWord, Fin.succ]
  have hlast : shiftWord (m + 1) (chainLetter (m + 1) (Fin.last m)) =
      (chainLetter (m + 1) 0)⁻¹ := by
    simp [chainLetter, hm, shiftWord]
  rw [boundaryWord, map_list_prod,
    List.map_ofFn, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    List.ofFn_succ (f := fun i => (chainLetter (m + 1) i)⁻¹), List.prod_cons, mul_inv_cancel_left]
  simp [h, hlast]

namespace CircleModel

variable {G X : Type*} [Group G] [MulAction G X] {n : ℕ} (M : CircleModel G X n)

/-- The group of the symmetric word is represented by the model, only the identity keeping the
middle of each band in its band. -/
theorem exists_hom :
    ∃ ψ : PresentedGroup {symmetricWord (of : Fin (n + 1) → _)} →* G,
      (∀ i : Fin n, ψ (PresentedGroup.of i.succ) = M.gen (((i : ℕ) : ZMod (2 * n)) * (n + 1))) ∧
      ψ (PresentedGroup.of 0) = M.turn n * M.hyp * M.flip ∧
      ∀ γ, (∀ j, ψ γ • M.turn j • M.mid ∈ M.bandAt j) → γ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := M.three_le; omega⟩
  have hm : Even m := by simpa [Nat.odd_add_one] using M.odd
  set rels : Set (FreeGroup (Fin (m + 1 + 1))) := {symmetricWord of}
  set x : Fin (m + 1 + 1) → G := Fin.cons (M.toFree (chainLetter (m + 1) 0)⁻¹ * M.glue)
    fun i => M.toFree (chainLetter (m + 1) i) with hx
  have hrel : ∀ r ∈ rels, FreeGroup.lift x r = 1 := by
    rintro r rfl
    rw [map_symmetricWord]
    simp only [FreeGroup.lift_apply_of]
    rw [symmetricWord, List.ofFn_succ, List.ofFn_succ (f := fun i => (x i)⁻¹)]
    simp only [hx, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    rw [show (List.ofFn fun i => M.toFree (chainLetter (m + 1) i)).prod =
        M.toFree (boundaryWord (m + 1)) by
      simp [boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def],
      show (List.ofFn fun i => (M.toFree (chainLetter (m + 1) i))⁻¹).prod =
        M.toFree (List.ofFn fun i => (chainLetter (m + 1) i)⁻¹).prod by
      simp [map_list_prod, List.map_ofFn, Function.comp_def]]
    have h := M.glue_conj_boundaryWord
    rw [shiftWord_boundaryWord hm] at h
    calc _ = (M.toFree (chainLetter (m + 1) 0))⁻¹ *
          (M.glue * M.toFree (boundaryWord (m + 1)) * M.glue⁻¹) * M.toFree (chainLetter (m + 1) 0) *
          M.toFree (List.ofFn fun i => (chainLetter (m + 1) i)⁻¹).prod := by
            simp only [map_inv]
            group
      _ = 1 := by
            rw [h]
            simp only [map_mul, map_inv]
            group
  set ψ : PresentedGroup rels →* G := PresentedGroup.toGroup hrel
  let f : FreeGroup (Fin (m + 1)) →* PresentedGroup rels := FreeGroup.lift fun i =>
    if Even (i : ℕ) then PresentedGroup.of i.succ else (PresentedGroup.of i.succ)⁻¹
  have hfc : ∀ i, f (chainLetter (m + 1) i) = PresentedGroup.of i.succ := fun i => by
    by_cases hi : Even (i : ℕ) <;> simp [f, chainLetter, hi]
  set b : PresentedGroup rels := PresentedGroup.of (Fin.succ 0) * PresentedGroup.of 0
  have hψ0 : ψ (PresentedGroup.of 0) = M.turn (m + 1 : ℕ) * M.hyp * M.flip := by
    have hk : -(((m + 1 : ℕ) : ZMod (2 * (m + 1))) + (m + 1 : ℕ) + 1) = -1 := by
      have h := half_add_half (n := m + 1) (0 : ZMod (2 * (m + 1)))
      rw [zero_add] at h
      rw [h, zero_add]
    simp only [ψ, PresentedGroup.toGroup.of, hx, Fin.cons_zero, map_inv, toFree_chainLetter,
      Fin.val_zero, Nat.cast_zero, zero_mul]
    rw [← gen_add_half, zero_add, gen, glue, hk, turn_neg, turn_one, mul_assoc, inv_mul_cancel_left,
      mul_assoc]
  have hψs : ∀ i : Fin (m + 1),
      ψ (PresentedGroup.of i.succ) = M.toFree (chainLetter (m + 1) i) := fun i => by simp [ψ, hx]
  have hb : b * f (boundaryWord (m + 1)) * b⁻¹ =
      (f (shiftWord (m + 1) (boundaryWord (m + 1))))⁻¹ := by
    have h1 : symmetricWord (fun i => (PresentedGroup.of i : PresentedGroup rels)) = 1 :=
      symmetricWord_of_eq_one
    simp only [symmetricWord] at h1
    rw [List.ofFn_succ, List.prod_cons,
      List.ofFn_succ (f := fun i => (PresentedGroup.of i : PresentedGroup rels)⁻¹),
      List.prod_cons] at h1
    rw [shiftWord_boundaryWord hm, eq_inv_iff_mul_eq_one, boundaryWord]
    simp only [map_mul, map_inv, map_list_prod, List.map_ofFn, Function.comp_def, hfc, b,
      mul_inv_rev]
    calc _ = (PresentedGroup.of (Fin.succ 0) : PresentedGroup rels) *
        (PresentedGroup.of 0 * (List.ofFn fun i : Fin (m + 1) => PresentedGroup.of i.succ).prod *
          ((PresentedGroup.of 0)⁻¹ *
            (List.ofFn fun i : Fin (m + 1) => (PresentedGroup.of i.succ)⁻¹).prod)) *
        (PresentedGroup.of (Fin.succ 0))⁻¹ := by
          group
      _ = 1 := by rw [h1]; group
  have hgen : f.range ⊔ Subgroup.zpowers b = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hs : ∀ j, (PresentedGroup.of (Fin.succ j) : PresentedGroup rels) ∈
        f.range ⊔ Subgroup.zpowers b := fun j =>
      Subgroup.mem_sup_left ⟨_, hfc j⟩
    refine Fin.cases ?_ hs i
    have h0 : (PresentedGroup.of 0 : PresentedGroup rels) =
        (PresentedGroup.of (Fin.succ 0))⁻¹ * b := by simp [b]
    rw [h0]
    exact mul_mem (inv_mem (hs 0)) (Subgroup.mem_sup_right (Subgroup.mem_zpowers b))
  have hf : ψ.comp f = M.toFree := by
    ext i
    by_cases hi : Even (i : ℕ) <;> simp [f, hi, hψs, chainLetter]
  have hψb : ψ b = M.glue := by
    simp [b, ψ, hx]
  exact ⟨ψ, fun i => (hψs i).trans (M.toFree_chainLetter i), hψ0,
    fun γ hγ => M.eq_one_of_forall_mem f b hb hgen ψ hf hψb hγ⟩

end CircleModel

end GarsideBaxter.HigherTeichmuller
