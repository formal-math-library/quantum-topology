/-
Pieces that are put into a piece which is itself put into another one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Scales
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.GluedNorm
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMotion

/-!
# Nests within nests

If some pieces fit into a piece, and this fits into another one, then so it does with the others in
it.

## Main results

* `KnotContact.Gluing.IsNest.isMarkNest`: the marked points of pieces that fit.
* `KnotContact.Gluing.IsNest.glue`: nests within nests.
-/

open Set

namespace KnotContact.Gluing.IsNest

open Compactness (Target)

variable {ι U Q : Type*} {U' Q' : ι → Type*} {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)}
  {x lam : ι → ℝ} {r C C' Λ δ : ℝ} {T : Target} {v : ℂ → Phase} {n : ℕ}

theorem mono (h : IsNest P₀ P x r C) (hC : C ≤ C') : IsNest P₀ P x r C' :=
  { h with
    abs_le := fun i => (h.abs_le i).trans hC
    norm_le_marks := fun i a ha => (h.norm_le_marks i a ha).trans hC
    part_eq_zero_top := fun i z hz => h.part_eq_zero_top i z (hC.trans hz)
    map_eq := fun i q hq z hz => h.map_eq i q hq z (hC.trans hz)
    form_le := fun i j z hz => (h.form_le i j z hz).trans hC }

/-- The marked points of pieces that fit, at small scales. -/
theorem isMarkNest (h : IsNest P₀ P x r C) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hX₀ : P₀.marks.Nonempty)
    (hX : ∀ i, (P i).marks.Nonempty) (hn₀ : P₀.marks.card ≤ n) (hn : ∀ i, (P i).marks.card ≤ n)
    (hl : ∀ i, IsSmallScale C r Λ (lam i)) :
    IsMarkNest P₀.marks (fun i => (P i).marks) x lam n C r := by
  have h1 (i : ι) : Real.exp 1 * √(lam i) ≤ r / 2 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hΛ) (Real.sqrt_nonneg _)).trans (hl i).inner_le
  refine ⟨hX₀, hX, hn₀, hn, h.norm_le_marks, h.injective, h.mem, h.abs_le, h.apart,
    fun i => (hl i).pos, fun i => ?_, fun i => ?_, fun i => (h1 i).trans_lt (half_lt_self hr)⟩
  · have h2 := Real.sqrt_pos.2 (hl i).pos
    have h3 := (hl i).le_outer
    have h4 : Real.exp (-Λ) * √(lam i) ≤ Real.exp (-1) * √(lam i) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h2.le
    have h5 : 2 * (C * √(lam i)) ≤ Real.exp (-1) := by
      refine le_of_mul_le_mul_right ?_ h2
      rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (hl i).pos.le]
      exact h3.trans h4
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos 1).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h6
    linarith
  · have h2 := (hl i).two_mul_le (zero_le_one.trans hΛ) hr.le
    have h3 : 0 ≤ C * lam i := mul_nonneg ((abs_nonneg _).trans (h.abs_le i)) (hl i).pos.le
    linarith

/-- **Nests within nests**: a piece with others put into it fits where it does. -/
theorem glue [Fintype ι] {U₀ Q₀ : Type*} {P' : Piece U₀ Q₀} {x₀ : ℝ}
    (h₀ : IsNest P' (fun _ : Unit => P₀) (fun _ => x₀) r C) (h : IsNest P₀ P x r C) (hr : 0 < r)
    (hl : ∀ i, 0 < lam i ∧ lam i ≤ 1 ∧ 2 * (C * lam i) ≤ r) :
    IsNest P' (fun _ : Unit => P₀.glue P x lam δ T v) (fun _ => x₀) r (2 * C) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h₀.abs_le ())
  have hCl (i : ι) : C * lam i ≤ C := mul_le_of_le_one_right hC (hl i).2.1
  have hfar (i : ι) {z : ℂ} (hz : 2 * C ≤ ‖z‖) : C ≤ ‖z - x i‖ := by
    have h1 := norm_le_norm_add_norm_sub' z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [h.abs_le i]
  have hnear (i : ι) {a : ℂ} (ha : ‖a‖ ≤ C) : ‖lam i * a + x i‖ ≤ 2 * C := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hl i).1.le,
      Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left ha (hl i).1.le
    linarith [h.abs_le i, hCl i, mul_comm C (lam i)]
  refine ⟨h₀.mem, h₀.injective, fun i => (h₀.abs_le i).trans (by linarith), h₀.apart,
    h₀.part_eq_zero, h₀.affine, h₀.le_form, fun _ a ha => ?_, fun _ z hz => ?_,
    fun _ q hq z hz => ?_, fun _ j z hz => ?_⟩
  · obtain ha | ⟨i, ha⟩ := Piece.mem_marks_glue.1 ha
    · exact (h₀.norm_le_marks () a ha.1).trans (by linarith)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact hnear i (h.norm_le_marks i b hb)
  · ext1 q
    refine (Motion.glue_part_apply z q).trans ?_
    have h1 : P₀.motion.part z = 0 := h₀.part_eq_zero_top () z (by linarith)
    rw [h1, Finset.sum_eq_zero fun i _ => ?_]
    · simp
    · rw [h.part_eq_zero_top i, zero_apply]
      rw [norm_div, Complex.norm_of_nonneg (hl i).1.le, le_div_iff₀ (hl i).1]
      exact (hCl i).trans (hfar i hz)
  · obtain ⟨h1, h2⟩ := h.norm_part_le hr (fun i => ⟨(hl i).1, (hl i).2.2⟩) (by norm_num) hq
    exact (h.map_glue_of_le (fun i => (hl i).1) h2 fun i => (hCl i).trans (hfar i hz)).trans
      (h₀.map_eq () _ h1 z (by linarith))
  · obtain j | ⟨i, j⟩ := j
    · exact (h₀.form_le () j z hz).trans (by linarith)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.support_smul hz))
      exact hnear i (h.form_le i j b hb)

end KnotContact.Gluing.IsNest
