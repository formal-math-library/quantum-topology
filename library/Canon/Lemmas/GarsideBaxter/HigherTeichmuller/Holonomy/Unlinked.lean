/-
Maps of the circle that do not link points keep or reverse the cyclic order.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Plane

/-!
# Unlinked points and the cyclic order

Let a tuple of points of the projective line be carried to another one so that two points that do
not separate two others are not carried to points that do.  Then the image of a tuple in positive
order is in positive order, or its reversal is.

## Main statement

* `GarsideBaxter.HigherTeichmuller.isInPositiveOrder_or_rev_of_unlinked`
-/

open Matrix FockGoncharov Projectivization
open scoped LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

open Anosov

variable {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} {w u : Fin n → Fin 2 → ℝ}

/-- The triples with first member `0` are all turned the same way. -/
theorem forall_triple_pos_or_neg {n : ℕ} {w u : Fin (n + 1) → Fin 2 → ℝ}
    (hw : ∀ i j, i < j → crossValue (w i) (w j) < 0)
    (hu : ∀ i j, i ≠ j → crossValue (u i) (u j) ≠ 0)
    (h : ∀ a b c d, 0 < crossValue (w b) (w a) * crossValue (w d) (w a) *
        (crossValue (w b) (w c) * crossValue (w d) (w c)) →
      0 ≤ crossValue (u b) (u a) * crossValue (u d) (u a) *
        (crossValue (u b) (u c) * crossValue (u d) (u c))) :
    (∀ i j, 0 < i → i < j →
      0 < crossValue (u 0) (u i) * crossValue (u 0) (u j) * crossValue (u i) (u j)) ∨
    ∀ i j, 0 < i → i < j →
      crossValue (u 0) (u i) * crossValue (u 0) (u j) * crossValue (u i) (u j) < 0 := by
  have hw' : ∀ i j, i < j → 0 < crossValue (w j) (w i) := fun i j hij => by
    rw [crossValue_swap]
    exact neg_pos.2 (hw i j hij)
  set O : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j =>
    crossValue (u 0) (u i) * crossValue (u 0) (u j) * crossValue (u i) (u j)
  have hO : ∀ i j, 0 < i → i < j → O i j ≠ 0 := fun i j hi hij =>
    mul_ne_zero (mul_ne_zero (hu _ _ hi.ne) (hu _ _ (hi.trans hij).ne)) (hu _ _ hij.ne)
  have r1 : ∀ i j k, 0 < i → i < j → j < k → 0 < O i j * O i k := by
    intro i j k hi hij hjk
    have hik := hij.trans hjk
    have h1 := h 0 j i k (mul_pos (mul_pos (hw' _ _ (hi.trans hij)) (hw' _ _ (hi.trans hik)))
      (mul_pos (hw' _ _ hij) (hw' _ _ hik)))
    refine lt_of_le_of_ne ?_ (mul_ne_zero (hO i j hi hij) (hO i k hi hik)).symm
    rw [crossValue_swap (u 0) (u j), crossValue_swap (u 0) (u k), crossValue_swap (u i) (u j),
      crossValue_swap (u i) (u k)] at h1
    have := mul_nonneg (sq_nonneg (crossValue (u 0) (u i))) h1
    simp only [O]
    linarith
  have r2 : ∀ i j k, 0 < i → i < j → j < k → 0 < O i k * O j k := by
    intro i j k hi hij hjk
    have hik := hij.trans hjk
    have h1 := h 0 i k j (mul_pos (mul_pos (hw' _ _ hi) (hw' _ _ (hi.trans hij)))
      (mul_pos_of_neg_of_neg (hw _ _ hik) (hw _ _ hjk)))
    refine lt_of_le_of_ne ?_ (mul_ne_zero (hO i k hi hik) (hO j k (hi.trans hij) hjk)).symm
    rw [crossValue_swap (u 0) (u i), crossValue_swap (u 0) (u j)] at h1
    have := mul_nonneg (sq_nonneg (crossValue (u 0) (u k))) h1
    simp only [O]
    linarith
  have s1 : ∀ i j k, 0 < i → i < j → j ≤ k → (0 < O i j ↔ 0 < O i k) := by
    intro i j k hi hij hjk
    rcases hjk.eq_or_lt with rfl | hjk
    · rfl
    · exact pos_iff_pos_of_mul_pos (r1 i j k hi hij hjk)
  have s2 : ∀ i j k, 0 < i → i < k → 0 < j → j < k → (0 < O i k ↔ 0 < O j k) := by
    intro i j k hi hik hj hjk
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact pos_iff_pos_of_mul_pos (r2 i j k hi hij hjk)
    · rfl
    · exact (pos_iff_pos_of_mul_pos (r2 j i k hj hij hik)).symm
  by_contra! hcon
  obtain ⟨⟨i, j, hi, hij, h1⟩, i', j', hi', hij', h2⟩ := hcon
  refine h1.not_gt ((s1 i j (max j j') hi hij (le_max_left _ _)).2
    ((s2 i i' _ hi (hij.trans_le (le_max_left _ _)) hi' (hij'.trans_le (le_max_right _ _))).2
      ((s1 i' j' _ hi' hij' (le_max_right _ _)).1 (lt_of_le_of_ne h2 (hO i' j' hi' hij').symm))))

/-- **A tuple that is not linked by a map is carried to a tuple in positive order**, or in the
opposite one. -/
theorem isInPositiveOrder_or_rev_of_unlinked {y : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hy : ∀ i, ∃ h, y i = mk ℝ (u i) h)
    (hw : ∀ i j, i < j → crossValue (w i) (w j) < 0)
    (hu : ∀ i j, i ≠ j → crossValue (u i) (u j) ≠ 0)
    (h : ∀ a b c d, 0 < crossValue (w b) (w a) * crossValue (w d) (w a) *
        (crossValue (w b) (w c) * crossValue (w d) (w c)) →
      0 ≤ crossValue (u b) (u a) * crossValue (u d) (u a) *
        (crossValue (u b) (u c) * crossValue (u d) (u c))) :
    IsInPositiveOrder y ∨ IsInPositiveOrder (y ∘ Fin.rev) := by
  rcases n with _ | n
  · exact .inl ((isInPositiveOrder_iff y).2 ⟨u, hy, fun i => i.elim0⟩)
  have key : ∀ σ : ℝ, σ ≠ 0 → (∀ i j, 0 < i → i < j → σ * (crossValue (u 0) (u i) *
      crossValue (u 0) (u j) * crossValue (u i) (u j)) < 0) →
      ∃ u' : Fin (n + 1) → Fin 2 → ℝ, (∀ i, ∃ h, y i = mk ℝ (u' i) h) ∧
        ∀ i j, i < j → σ * crossValue (u' i) (u' j) < 0 := by
    intro σ hσ hO
    have hsmul : ∀ (a b : ℝ) v v', crossValue (a • v) (b • v') = a * b * crossValue v v' :=
      fun a b v v' => by
        simp only [crossValue, Pi.smul_apply, smul_eq_mul]
        ring
    refine ⟨fun j => (if j = 0 then 1 else -σ * crossValue (u 0) (u j)) • u j, fun i => ?_,
      fun i j hij => ?_⟩
    · obtain ⟨h, e⟩ := hy i
      have hc : (if i = 0 then 1 else -σ * crossValue (u 0) (u i)) ≠ 0 := by
        split_ifs with hi
        · exact one_ne_zero
        · exact mul_ne_zero (neg_ne_zero.2 hσ) (hu 0 i (Ne.symm hi))
      exact ⟨smul_ne_zero hc h, e.trans ((mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨_, inv_smul_smul₀ hc _⟩)⟩
    · have hj : 0 < j := (Fin.zero_le i).trans_lt hij
      simp only [if_neg hj.ne', hsmul]
      rcases (Fin.zero_le i).eq_or_lt with rfl | hi
      · have := mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero (hu 0 j hj.ne))
        simp only [if_true]
        linarith
      · have := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) (hO i j hi hij)
        simp only [if_neg hi.ne']
        linarith
  rcases forall_triple_pos_or_neg hw hu h with hO | hO
  · obtain ⟨u', hu', hneg⟩ := key (-1) (by norm_num) fun i j hi hij => by linarith [hO i j hi hij]
    refine .inr ((isInPositiveOrder_iff _).2 ⟨u' ∘ Fin.rev, fun i => hu' _, fun i j hij => ?_⟩)
    have := hneg _ _ (Fin.rev_lt_rev.2 hij)
    rw [Function.comp_apply, Function.comp_apply, crossValue_swap]
    linarith
  · obtain ⟨u', hu', hneg⟩ := key 1 one_ne_zero fun i j hi hij => by linarith [hO i j hi hij]
    exact .inl ((isInPositiveOrder_iff _).2 ⟨u', hu', fun i j hij => by linarith [hneg i j hij]⟩)

end GarsideBaxter.HigherTeichmuller
