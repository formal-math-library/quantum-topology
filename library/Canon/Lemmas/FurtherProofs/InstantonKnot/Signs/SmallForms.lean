/-
Terms that are small as bilinear forms.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Terms that are small as bilinear forms

A linear equation that is bounded below stays so if we add a term whose products are small, although
its norm may be large.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_le_of_forms`
-/

open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- **Terms that are small as bilinear forms.** The equations `T f` for the unknowns `R f` have the
formal adjoint `T'`, for the unknowns `R' g`. The term `E` is bounded by `C'`, and its products are
smaller than `ε`. Then `T + E` is bounded below, as `T` is. -/
theorem exists_norm_le_of_forms {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] {R : E₁ → F₁} {T E : E₁ → F₂} {R' : E₂ → F₂}
      {T' : E₂ → F₁}, T.Surjective → T'.Surjective → (∀ f, ‖R f‖ ≤ C * ‖T f‖) →
      (∀ f g, ⟪T f, R' g⟫ = ⟪R f, T' g⟫) → (∀ f, ‖E f‖ ≤ C' * ‖R f‖) →
      (∀ f g, |⟪E f, R' g⟫| ≤ ε * ((‖R f‖ + ‖T f‖) * (‖R' g‖ + ‖T' g‖))) →
        ∀ f, ‖R f‖ ≤ (2 * C + 1) * ‖T f + E f‖ := by
  refine ⟨(2 * ((C + 1) * (C' + 1)))⁻¹, by positivity, fun {E₁ E₂ F₁ F₂} _ _ _ _ {R T E R' T'}
    hT hT' h1 h2 h3 h4 f => ?_⟩
  have h5 (g : E₂) : ‖R' g‖ ≤ C * ‖T' g‖ := by
    obtain ⟨f, hf⟩ := hT (R' g)
    have h5 := real_inner_le_norm (R f) (T' g)
    rw [← h2, hf, real_inner_self_eq_norm_sq] at h5
    have h6 := h1 f
    rw [hf] at h6
    have h7 := h5.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
    rcases (norm_nonneg (R' g)).eq_or_lt with h8 | h8
    · rw [← h8]
      positivity
    · refine le_of_mul_le_mul_right ?_ h8
      linarith
  obtain ⟨g, hg⟩ := hT' (R f)
  have h6 := h5 g
  rw [hg] at h6
  have h7 : ‖R f‖ ^ 2 = ⟪T f + E f, R' g⟫ - ⟪E f, R' g⟫ := by
    rw [inner_add_left, add_sub_cancel_right, h2, hg, real_inner_self_eq_norm_sq]
  have h8 := real_inner_le_norm (T f + E f) (R' g)
  have h9 := h4 f g
  have h10 : ‖T f‖ ≤ ‖T f + E f‖ + C' * ‖R f‖ :=
    (norm_le_add_norm_add _ _).trans (add_le_add_right (h3 f) _)
  rw [hg] at h9
  have h11 : |⟪E f, R' g⟫| ≤ 1 / 2 * ((‖R f‖ + ‖T f + E f‖) * ‖R f‖) := by
    refine h9.trans ?_
    have h11 : (‖R f‖ + ‖T f‖) * (‖R' g‖ + ‖R f‖) ≤
        ((C' + 1) * (‖R f‖ + ‖T f + E f‖)) * ((C + 1) * ‖R f‖) := by
      have := mul_nonneg hC' (norm_nonneg (T f + E f))
      gcongr <;> linarith
    refine (mul_le_mul_of_nonneg_left h11 (by positivity)).trans_eq ?_
    field_simp
  rcases (norm_nonneg (R f)).eq_or_lt with h12 | h12
  · rw [← h12]
    positivity
  · refine le_of_mul_le_mul_right ?_ h12
    have h13 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (T f + E f))
    linarith [neg_abs_le ⟪E f, R' g⟫]

end FurtherProofs.InstantonKnot
