/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.MovesOn
import Canon.Lemmas.StateSum.Graded.PositionalFlip

/-!
# The move identities of the representatives for flat degrees

On the five vertices of a move let the degrees `H` be flat, let the weight of every edge vanish
off its degree and be the weight of the representatives on the edges through the simplex that
goes or comes.  Then the weights, read in both directions, satisfy the identities of the move
(`HQFT.StateSum.Reps.hasMoveIdentities`).
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v₁ u₁

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ) {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

/-- **The move identities of the representatives.**  For degrees flat on the five vertices of a
move, with values in the finite set, edge weights that vanish off the degrees and are those of
the representatives on the edges through one of the two simplices satisfy the identities, with
the dimension of the neutral component as the factor. -/
theorem Reps.hasMoveIdentities (hγ : γ.IsGFusion k) {D : (R.model hN).SwapData}
    (hD : ∀ j, R.incl F (D.star j) = R.star (R.incl F j)) (h1 : (1 : G) ∈ F) {s t : Finset ℕ}
    {H : ℕ → ℕ → G}
    (hflat : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, ∀ c ∈ s ∪ t, H a c = H b c * H a b)
    (hF : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a ≠ b → H a b ∈ F) {de : ℕ → ℕ → R.FinLabel F → k}
    (hold : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a < b → ∀ j, de a b j ≠ 0 → (R.incl F j).1 = H a b)
    (hnew : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a < b → s ⊆ {a, b} ∨ t ⊆ {a, b} → ∀ j,
      de a b j = if (R.incl F j).1 = H a b then R.weight (R.incl F j) else 0) :
    (R.model hN).HasMoveIdentities D.star de (PivotalCategoryB.categoryDim k (R.S 1)) s t := by
  intro u hu him
  have hm : ∀ i, u i ∈ s ∪ t := fun i => him ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
  have hinv : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, (H b a)⁻¹ = H a b := fun a ha b hb => by
    have haa : H a a = 1 := mul_left_cancel (a := H a a) (by
      rw [← hflat a ha a ha a ha, mul_one])
    exact inv_eq_of_mul_eq_one_right (by rw [← hflat a ha b hb a ha, haa])
  -- the label of an edge and that of the reversed edge
  have hrev : ∀ j, (R.incl F j).1 = (R.incl F (D.star.symm j)).1⁻¹ ∧
      R.weight (R.incl F (D.star.symm j)) = R.weight (R.incl F j) := fun j => by
    have h := hD (D.star.symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [h, R.fst_star, R.weight_star]
    exact ⟨rfl, rfl⟩
  have hsymm_old : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a ≠ b → ∀ j,
      _root_.StateSum.symmEdgeWeights D.star de a b j ≠ 0 → (R.incl F j).1 = H a b := by
    intro a ha b hb hab j hj
    unfold _root_.StateSum.symmEdgeWeights at hj
    split_ifs at hj with h
    · exact hold a ha b hb h j hj
    · rw [(hrev j).1, hold b hb a ha (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab)) _ hj,
        hinv a ha b hb]
  have hsymm_new : ∀ a ∈ s ∪ t, ∀ b ∈ s ∪ t, a ≠ b → s ⊆ {a, b} ∨ t ⊆ {a, b} → ∀ j,
      _root_.StateSum.symmEdgeWeights D.star de a b j =
        if (R.incl F j).1 = H a b then R.weight (R.incl F j) else 0 := by
    intro a ha b hb hab hst j
    unfold _root_.StateSum.symmEdgeWeights
    by_cases h : a < b
    · rw [if_pos h, hnew a ha b hb h hst]
    · rw [if_neg h, hnew b hb a ha (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab))
        (by rwa [Finset.pair_comm b a]), (hrev j).2]
      refine if_congr ?_ rfl rfl
      rw [(hrev j).1, ← hinv a ha b hb, inv_inj]
  have hij : ∀ i j : Fin 5, i < j → u i ≠ u j := fun i j h e => h.ne (hu e)
  have hsub : ∀ (i : Fin 5) (p : Finset ℕ), (s = p ∨ t = p) → u i ∈ p →
      ∀ q : Finset ℕ, p ⊆ q → s ⊆ q ∨ t ⊆ q := by
    rintro i p (rfl | rfl) - q hq
    exacts [Or.inl hq, Or.inr hq]
  have hold' : ∀ (i j : Fin 5) (a : R.FinLabel F), i < j →
      _root_.StateSum.symmEdgeWeights D.star de (u i) (u j) a ≠ 0 →
        (R.incl F a).1 = H (u i) (u j) :=
    fun i j a h => hsymm_old _ (hm i) _ (hm j) (hij i j h) a
  constructor
  · intro h13
    refine R.isTwoThreeOn hN (H := fun i j => H (u i) (u j))
      (fun i j l _ _ => hflat _ (hm i) _ (hm j) _ (hm l))
      (hF _ (hm 1) _ (hm 3) (hij 1 3 (by decide))) hold'
      (hsymm_new _ (hm 1) _ (hm 3) (hij 1 3 (by decide)) ?_)
    exact hsub 1 _ h13 (by simp) _ (Finset.Subset.refl _)
  · intro h1'
    refine R.isOneFourOn hN hγ (H := fun i j => H (u i) (u j))
      (fun i j l _ _ => hflat _ (hm i) _ (hm j) _ (hm l))
      (fun i j h => hF _ (hm i) _ (hm j) (hij i j h)) h1 hold'
      fun i j a h h' => hsymm_new _ (hm i) _ (hm j) (hij i j h) ?_ a
    refine hsub 1 _ h1' (by simp) _ ?_
    rcases h' with rfl | rfl <;> simp

end HQFT.StateSum
