/-
Degenerate ends after small shifts.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.FrameFamilies
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TwistTerm

/-!
# Shifted ends

An end with a variable on which the term of order zero vanishes is not invertible.  After a small
shift to either side it is, and the two indices differ by one.

## Main results

* `ScaledHalfPlane.IsInvertibleEnd.exists_shift`: the indices after the shifts.
* `ScaledHalfPlane.exists_shift_reverse`: those of the end turned about.
-/

open Set
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {T T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

theorem consTerm_add_smul (c r : ℝ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (θ : ℝ) :
    consTerm (c + r) (fun θ => T θ + r • ContinuousLinearMap.id ℝ (Fin d → ℂ)) θ =
      consTerm c T θ + r • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [consTerm_apply, add_apply, add_apply, consTerm_apply]
  refine funext fun i => Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.tail, add_mul]

theorem conj_add_smul {P Q : (Fin d → ℂ) →L[ℂ] Fin d → ℂ} (hPQ : ∀ v, P (Q v) = v) (r : ℝ)
    (A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : (P.restrictScalars ℝ).comp
      ((A + r • ContinuousLinearMap.id ℝ (Fin d → ℂ)).comp (Q.restrictScalars ℝ)) =
        (P.restrictScalars ℝ).comp (A.comp (Q.restrictScalars ℝ)) +
          r • ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : (P.restrictScalars ℝ) (r • Q v) = r • v :=
    ((P.restrictScalars ℝ).map_smul r (Q v)).trans (congrArg (r • ·) (hPQ v))
  exact ((P.restrictScalars ℝ).map_add _ _).trans (congrArg (_ + ·) h)

/-- An end with a further variable without a term of order zero is invertible after a small shift,
and its index jumps by one. -/
theorem IsInvertibleEnd.exists_shift (hT : IsInvertibleEnd T)
    {S : ℝ → (Fin (d + 1) → ℂ) →L[ℝ] Fin (d + 1) → ℂ}
    {P Q : (Fin (d + 1) → ℂ) →L[ℂ] Fin (d + 1) → ℂ} (hPQ : ∀ v, P (Q v) = v)
    (hQP : ∀ v, Q (P v) = v) (hr : ∀ a ∈ CR.realSubspace (d + 1),
      P a ∈ CR.realSubspace (d + 1) ∧ Q a ∈ CR.realSubspace (d + 1))
    (hS : ∀ θ ∈ Icc 0 Real.pi, S θ =
      (P.restrictScalars ℝ).comp ((consTerm 0 T θ).comp (Q.restrictScalars ℝ))) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
      IsInvertibleEnd (fun θ => S θ + s • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) ∧
      endIndex (fun θ => S θ + s • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) = endIndex T + 1 ∧
      IsInvertibleEnd (fun θ => S θ - s • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) ∧
      endIndex (fun θ => S θ - s • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) = endIndex T := by
  obtain ⟨ε, hε, h⟩ := hT.exists_near
  have key (r : ℝ) (h0 : r ≠ 0) (hr' : |r| < min ε 1) :
      IsInvertibleEnd (fun θ => S θ + r • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) ∧
        endIndex (fun θ => S θ + r • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) =
          endIndex T + ⌊r⌋ + 1 := by
    obtain ⟨h₁, h₂⟩ := h (fun θ => T θ + r • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (hT.1.add continuousOn_const) fun θ _ => by
        rw [add_sub_cancel_left, norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (hr'.le.trans (min_le_left _ _))
    have hn (n : ℤ) : 0 + r ≠ n := by
      rw [zero_add]
      rintro rfl
      refine h0 (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ?_))
      exact_mod_cast hr'.trans_le (min_le_right _ _)
    obtain ⟨h₃, h₄⟩ := endIndex_consTerm hn h₁
    obtain ⟨h₅, h₆⟩ := isInvertibleEnd_conj hPQ hQP (fun a ha => (hr a ha).1)
      (fun a ha => (hr a ha).2) h₃
    obtain ⟨h₇, h₈⟩ := h₅.endIndex_congr
      (T' := fun θ => S θ + r • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) fun θ hθ => by
        dsimp only
        rw [consTerm_add_smul, conj_add_smul hPQ, hS θ hθ]
    exact ⟨h₇, by rw [h₈, h₆, h₄, h₂, zero_add]⟩
  refine ⟨min ε 1, lt_min hε one_pos, fun s hs => ?_⟩
  have hs₁ := hs.2.trans_le (min_le_right _ _)
  obtain ⟨h₁, h₂⟩ := key s hs.1.ne' (by rw [abs_of_pos hs.1]; exact hs.2)
  obtain ⟨h₃, h₄⟩ := key (-s) (neg_ne_zero.2 hs.1.ne')
    (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2)
  have hf : ⌊-s⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [hs.1]⟩
  have he : (fun θ => S θ + (-s) • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ)) =
      fun θ => S θ - s • ContinuousLinearMap.id ℝ (Fin (d + 1) → ℂ) :=
    funext fun θ => ContinuousLinearMap.ext fun v => by simp [sub_eq_add_neg]
  rw [he] at h₃ h₄
  exact ⟨h₁, by rw [h₂, Int.floor_eq_zero_iff.2 ⟨hs.1.le, hs₁⟩, add_zero], h₃,
    by rw [h₄, hf, neg_add_cancel_right]⟩

/-- Small shifts of the end turned about. -/
theorem exists_shift_reverse {n : ℤ} (h : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
      IsInvertibleEnd (fun θ => T θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ∧
      endIndex (fun θ => T θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) = n + 1 ∧
      IsInvertibleEnd (fun θ => T θ - s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ∧
      endIndex (fun θ => T θ - s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) = n)
    (hT' : ∀ θ ∈ Icc 0 Real.pi, T' θ = -T (Real.pi - θ)) : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
      IsInvertibleEnd (fun θ => T' θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ∧
      endIndex (fun θ => T' θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) = d - n ∧
      IsInvertibleEnd (fun θ => T' θ - s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ∧
      endIndex (fun θ => T' θ - s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) = d - n - 1 := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h s hs
  obtain ⟨h₅, h₆⟩ := h₁.reverse
  obtain ⟨h₇, h₈⟩ := h₃.reverse
  obtain ⟨k₁, k₂⟩ := h₅.endIndex_congr
    (T' := fun θ => T' θ - s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) fun θ hθ => by
      dsimp only
      rw [hT' θ hθ, neg_add, sub_eq_add_neg]
  obtain ⟨k₃, k₄⟩ := h₇.endIndex_congr
    (T' := fun θ => T' θ + s • ContinuousLinearMap.id ℝ (Fin d → ℂ)) fun θ hθ => by
      dsimp only
      rw [hT' θ hθ, neg_sub, neg_add_eq_sub]
  exact ⟨k₃, by rw [k₄, h₈, h₄], k₁, by rw [k₂, h₆, h₂]; ring⟩

end ScaledHalfPlane

end
