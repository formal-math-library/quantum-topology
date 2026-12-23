/-
Steps round strictly convex polygons as steps round cycles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareCycle

/-!
# Strictly convex polygon steps

A step round a convex polygon without straight angles is a step round the cycle of its corners:
every other segment at a corner leaves the polygon.

* `FloerLinks.exists_isCycleStep_of_strict`: the step round the cycle.
-/

namespace FloerLinks

open GlFoam

/-- **A strictly convex polygon step is a cycle step.** -/
theorem exists_isCycleStep_of_strict {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ}
    {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {σ : ℝ} (h : IsPolygonStep Γ Γ' m P C)
    (hcorner : ∀ j, 0 < σ * det2 (P (j + 1) - P j) (P (j - 1) - P j)) :
    ∃ left, IsCycleStep Γ Γ' m P left := by
  obtain ⟨τ, hτ⟩ := h.convex
  have out : ∀ j q, q ≠ P (j + 1) → q ≠ P (j - 1) → Γ.Joins (P j) q ∨ Γ'.Joins (P j) q →
      0 < σ * det2 (q - P j) (P (j + 1) - P j) ∨ 0 < σ * det2 (P (j - 1) - P j) (q - P j) := by
    intro j q h₁ h₂ hq
    by_contra hno
    simp only [not_or, not_lt] at hno
    obtain ⟨h₃, h₄⟩ := hno
    set a := P (j + 1) - P j
    set b := P (j - 1) - P j
    set v := q - P j
    have hab : 0 < σ * det2 a b := hcorner j
    have hne : det2 a b ≠ 0 := fun e => by rw [e, mul_zero] at hab; exact lt_irrefl _ hab
    refine h.not_into (s := det2 v b / det2 a b) (t := det2 a v / det2 a b) (u := 0)
      ⟨j + 1, rfl⟩ ⟨j - 1, rfl⟩ hq ⟨h₁, h₂⟩ ?_ ?_ le_rfl ?_
    · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hab.ne'),
        show σ * det2 v b = -(σ * det2 b v) by simp [det2]; ring]
      exact div_nonneg (neg_nonneg.2 h₄) hab.le
    · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hab.ne'),
        show σ * det2 a v = -(σ * det2 v a) by simp [det2]; ring]
      exact div_nonneg (neg_nonneg.2 h₃) hab.le
    · show v = (det2 v b / det2 a b) • a + (det2 a v / det2 a b) • b + (0 : ℝ) • _
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        zero_mul, add_zero] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne] <;>
        simp only [det2] <;> ring
  rcases lt_trichotomy 0 σ with hσ | hσ | hσ
  · refine ⟨true, h.pos, hτ.three_le, hτ.injective, h.step, h.meet,
      fun j q h₁ h₂ hq => ?_, h.valence⟩
    have hab := pos_of_mul_pos_right (hcorner j) hσ.le
    rw [if_pos rfl]
    rcases out j q h₁ h₂ hq with h' | h' <;> replace h' := pos_of_mul_pos_right h' hσ.le
    exacts [Or.inr (Or.inr ⟨h', hab⟩), Or.inl ⟨hab, h'⟩]
  · exact absurd (hcorner 0) (by rw [← hσ, zero_mul]; exact lt_irrefl 0)
  · have neg : ∀ a b : ℝ × ℝ, 0 < σ * det2 a b → 0 < det2 b a := fun a b h' => by
      rw [det2_swap, neg_pos]
      exact neg_of_mul_pos_right h' hσ.le
    refine ⟨false, h.pos, hτ.three_le, hτ.injective, h.step, h.meet,
      fun j q h₁ h₂ hq => ?_, h.valence⟩
    have hba := neg _ _ (hcorner j)
    rw [if_neg Bool.false_ne_true]
    rcases out j q h₁ h₂ hq with h' | h' <;> replace h' := neg _ _ h'
    exacts [Or.inl ⟨hba, h'⟩, Or.inr (Or.inr ⟨h', hba⟩)]

end FloerLinks
