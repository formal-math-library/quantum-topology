import Canon.Lemmas.KLR.WStendhalPicture.Events
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reduced diagrams of red strands

Two red strands of a stack change their order exactly when they cross an odd number of times. So a
stack has as many crossings of red strands as its permutation has inversions exactly when no two of
them cross twice.

## Main statement

* `KLR.WStrandRow.Run.isReducedFor_iff`
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open WStendhalDiagram (Piece IsReducedFor redPerm inversions)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

namespace WStrandRow

variable {i : Seq ν} {r r' : WStrandRow l ν} {M : List (Sym2 (Strand l ν))}
  {E : List (Piece lam ν)} {e : Sym2 (Strand l ν)} {p : Piece lam ν} {a b : Fin l}

/-- The permutation of a stack takes the places at the bottom to those at the top. -/
theorem Run.red_eq (h : Run i r M E r') : r'.red = r.red * (redPerm E)⁻¹ := by
  induction h with
  | nil r => simp [redPerm]
  | @cons r r₁ r₂ e p M E h _ ih =>
    have h1 : r₁.red = r.red * p.redPerm⁻¹ := by
      cases h with
      | inl σ h => simp [Piece.redPerm]
      | redCross r σ m h => simp [Piece.redPerm, WStendhalDiagram.redCross, Equiv.Perm.mul_def]
    rw [ih, h1]
    simp [redPerm, mul_assoc]

/-- Two red strands change their order exactly when they cross. -/
theorem Draws.lt_iff (h : Draws i r e p r') (hab : a ≠ b) :
    (r.red.symm a < r.red.symm b ↔ r'.red.symm a < r'.red.symm b) ↔
      e ≠ s(Sum.inl a, Sum.inl b) := by
  cases h with
  | inl σ h => simpa using map_ne_red h σ a b
  | redCross r σ m h =>
    obtain ⟨x, rfl⟩ := σ.surjective a
    obtain ⟨y, rfl⟩ := σ.surjective b
    have hxy : (x : ℕ) ≠ y := fun h => hab (congrArg σ (Fin.ext h))
    have h1 (z : Fin l) : ((Equiv.swap (lo m) (hi m) z : Fin l) : ℕ) =
        if (z : ℕ) = (m : ℕ) then (m : ℕ) + 1 else if (z : ℕ) = (m : ℕ) + 1 then (m : ℕ)
          else (z : ℕ) := by
      rw [Equiv.swap_apply_def]
      simp only [Fin.ext_iff, apply_ite Fin.val]
      rfl
    simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_swap, ne_eq, Sym2.eq_iff,
      Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, Fin.lt_def, h1]
    simp only [lo, hi]
    split_ifs <;> omega

/-- Two red strands keep their order exactly when they cross an even number of times. -/
theorem Run.even_count_iff (h : Run i r M E r') (hab : a ≠ b) :
    Even (M.count s(Sum.inl a, Sum.inl b)) ↔
      (r.red.symm a < r.red.symm b ↔ r'.red.symm a < r'.red.symm b) := by
  induction h with
  | nil r => simp
  | cons h _ ih =>
    have h1 := h.lt_iff hab
    rw [List.count_cons]
    split_ifs with h2
    · have h2 := eq_of_beq h2
      rw [Nat.even_add_one]
      tauto
    · have h2 : ¬ _ = _ := fun h => h2 (beq_iff_eq.2 h)
      rw [add_zero]
      tauto

/-- An event is the crossing of at most one pair of red strands. -/
theorem Draws.redCount_eq (h : Draws i r e p r') : p.redCount =
    ∑ x : Fin l × Fin l with x.1 < x.2, if e = s(Sum.inl x.1, Sum.inl x.2) then 1 else 0 := by
  cases h with
  | inl σ h => exact (Finset.sum_eq_zero fun x _ => if_neg (map_ne_red h σ _ _)).symm
  | redCross r σ m h =>
    have key : ∀ {a b : Fin l}, a < b →
        (∑ x : Fin l × Fin l with x.1 < x.2,
          if s((Sum.inl a : Strand l ν), Sum.inl b) = s(Sum.inl x.1, Sum.inl x.2) then 1 else 0) =
          1 := fun {a b} hab => by
      rw [Finset.sum_eq_single (a, b) _ (by simp [hab]), if_pos rfl]
      intro x hx hx'
      refine if_neg fun h => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hx' (Prod.ext (Sum.inl.inj h1).symm (Sum.inl.inj h2).symm)
      · rw [← Sum.inl.inj h1, ← Sum.inl.inj h2] at hx
        exact hx.not_gt hab
    rcases lt_or_gt_of_ne (fun h => StrandRow.lo_ne_hi m (σ.injective h)) with h1 | h1
    · exact (key h1).symm
    · rw [Sym2.eq_swap]
      exact (key h1).symm

/-- The number of crossings of red strands is the sum over the pairs of red strands. -/
theorem Run.redCount_sum (h : Run i r M E r') : (E.map Piece.redCount).sum =
    ∑ x : Fin l × Fin l with x.1 < x.2, M.count s(Sum.inl x.1, Sum.inl x.2) := by
  induction h with
  | nil r => simp
  | cons h _ ih =>
    rw [List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_singleton, h.redCount_eq, List.count_cons,
      Finset.sum_add_distrib, beq_iff_eq]

/-- A red strand does not cross itself and has no dots. -/
theorem Run.count_self (h : Run i r M E r') : M.count s(Sum.inl a, Sum.inl a) = 0 := by
  rw [List.count_eq_zero]
  induction h with
  | nil r => simp
  | cons h _ ih =>
    rw [List.mem_cons, not_or]
    refine ⟨fun h1 => ?_, ih⟩
    cases h with
    | inl σ h => exact map_ne_red h σ _ _ h1.symm
    | redCross r σ m h =>
      refine StrandRow.lo_ne_hi m (σ.injective ?_)
      rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Sum.inl.inj (h2.symm.trans h3)
      · exact Sum.inl.inj (h3.symm.trans h2)

/-- **Reduced diagrams.** The red strands of a stack draw a reduced diagram of `w` exactly when they
have the right ends and no two of them cross twice. -/
theorem Run.isReducedFor_iff (h : Run i r M E r') (hr : r.red = w⁻¹) :
    IsReducedFor w E ↔ r'.red = 1 ∧ ∀ a b : Fin l, M.count s(Sum.inl a, Sum.inl b) ≤ 1 := by
  have h0 : redPerm E = w⁻¹ ↔ r'.red = 1 := by rw [h.red_eq, hr, mul_inv_eq_one, eq_comm]
  unfold IsReducedFor
  rw [h0]
  refine and_congr_right fun h1 => ?_
  have h2 {a b : Fin l} (hab : a < b) : Even (M.count s(Sum.inl a, Sum.inl b)) ↔ w a < w b := by
    have h3 := h.even_count_iff hab.ne
    rw [hr, h1] at h3
    exact h3.trans ⟨fun h => h.2 hab, fun h => iff_of_true h hab⟩
  have h3 (x : Fin l × Fin l) (hx : x ∈ Finset.univ.filter fun x : Fin l × Fin l => x.1 < x.2) :
      (if w x.2 < w x.1 then 1 else 0) ≤ M.count s(Sum.inl x.1, Sum.inl x.2) := by
    split_ifs with h4
    · exact (Nat.not_even_iff_odd.1 fun h5 => ((h2 (Finset.mem_filter.1 hx).2).1 h5).not_gt h4).pos
    · exact Nat.zero_le _
  rw [h.redCount_sum, inversions, ← Finset.filter_filter, Finset.card_filter, eq_comm,
    Finset.sum_eq_sum_iff_of_le h3]
  constructor
  · intro h4
    have key : ∀ {a b : Fin l}, a < b → M.count s(Sum.inl a, Sum.inl b) ≤ 1 := fun {a b} hab => by
      rw [← h4 (a, b) (by simp [hab])]
      split_ifs <;> simp
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact key hab
    · exact h.count_self.trans_le zero_le_one
    · rw [Sym2.eq_swap]
      exact key hab
  · intro h4 x hx
    refine (h3 x hx).antisymm ?_
    split_ifs with h5
    · exact h4 _ _
    · have h6 := (h2 (Finset.mem_filter.1 hx).2).2 (lt_of_le_of_ne (not_lt.1 h5) fun h =>
        (Finset.mem_filter.1 hx).2.ne (w.injective h))
      have h7 := h4 x.1 x.2
      rcases h6 with ⟨n, hn⟩
      omega

end WStrandRow

end KLR
