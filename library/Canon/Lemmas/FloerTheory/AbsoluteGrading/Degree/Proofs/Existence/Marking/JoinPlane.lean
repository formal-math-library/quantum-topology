/-
A round circle on a line of discs, and the two parts into which it cuts the plane less the discs.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.LineLassos
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A round circle among discs on a line

Let discs with centres on the real line keep a margin from a round circle centred on the line.
Then each of the two parts into which the circle cuts the plane less the open discs is connected:
a point moves away from the line, keeping off the discs, until it reaches an annulus along the
circle or the far part of the plane.

## Main results

* `FloerTheory.AbsoluteGrading.LinePlane.isPreconnected_inner`: the inner part.
* `FloerTheory.AbsoluteGrading.LinePlane.isPreconnected_outer`: the outer part.
-/

noncomputable section

open Set Complex
open scoped Real

namespace FloerTheory.AbsoluteGrading.LinePlane

variable {ι : Type*} {P : ι → ℂ} {r : ι → ℝ} {c ρ δ : ℝ}

/-- Away from the line the distance to a point of it grows. -/
theorem exists_away (w : ℂ) : ∃ ε : ℝ, 0 ≤ ε * w.im ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖w + ((ε * s : ℝ) : ℂ) * I - c‖ ≤ ‖w + ((ε * t : ℝ) : ℂ) * I - c‖) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ ‖w + ((ε * s : ℝ) : ℂ) * I - c‖ := by
  obtain ⟨ε, hε, hw⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * w.im := by
    rcases le_total 0 w.im with h | h
    · exact ⟨1, .inl rfl, mul_nonneg zero_le_one h⟩
    · exact ⟨-1, .inr rfl, mul_nonneg_of_nonpos_of_nonpos (by norm_num) h⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have him : ∀ s, (w + ((ε * s : ℝ) : ℂ) * I - c).im = ε * (ε * w.im + s) := fun s => by
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linear_combination -w.im * hεε
  refine ⟨ε, hw, fun s t hs hst => ?_, fun s hs => ?_⟩
  · have hsq : (ε * (ε * w.im + s)) ^ 2 ≤ (ε * (ε * w.im + t)) ^ 2 := by
      rw [mul_pow, mul_pow, pow_two ε, hεε, one_mul, one_mul]
      exact pow_le_pow_left₀ (add_nonneg hw hs) (add_le_add le_rfl hst) 2
    rw [norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq, him, him]
    refine Real.sqrt_le_sqrt (add_le_add (le_of_eq ?_) hsq)
    simp
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [him, abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul]
    exact le_trans (le_add_of_nonneg_left hw) (le_abs_self _)

/-- A round annulus is connected. -/
theorem isPreconnected_annulus {s : Set ℝ} (hs : IsPreconnected s) (h0 : s ⊆ Ici 0) :
    IsPreconnected {w : ℂ | ‖w - c‖ ∈ s} := by
  have e : {w : ℂ | ‖w - c‖ ∈ s} =
      (fun p : ℝ × ℝ => (c : ℂ) + p.1 * exp (p.2 * I)) '' (s ×ˢ univ) := by
    refine Subset.antisymm (fun w hw => ⟨(‖w - c‖, arg (w - c)), ⟨hw, mem_univ _⟩, ?_⟩) ?_
    · simp [norm_mul_exp_arg_mul_I]
    · rintro _ ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩
      have hx0 : 0 ≤ x := h0 hx
      simpa [norm_exp_ofReal_mul_I, abs_of_nonneg hx0] using hx
  rw [e]
  exact (hs.prod isPreconnected_univ).image _ (by fun_prop)

variable [Finite ι] (hP : ∀ q, (P q).im = 0)
  (hmargin : ∀ q, ‖P q - c‖ + r q + δ ≤ ρ ∨ ρ + r q + δ ≤ ‖P q - c‖)

omit [Finite ι] in
include hmargin in
/-- Points near the circle are off the discs. -/
theorem mem_holedPlane_of_near {w : ℂ} (hw : |‖w - c‖ - ρ| ≤ δ) : w ∈ holedPlane P r := fun q => by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hw
  have e₁ := norm_sub_le_norm_sub_add_norm_sub w (P q) c
  have e₂ := norm_sub_le_norm_sub_add_norm_sub (P q) w c
  rw [norm_sub_rev (P q) w] at e₂
  rcases hmargin q with h | h <;> linarith

omit [Finite ι] in
include hP hmargin in
/-- **The inner part is connected.** -/
theorem isPreconnected_inner (hδ : 0 < δ) (hδρ : δ ≤ ρ) :
    IsPreconnected (holedPlane P r ∩ {w | ‖w - c‖ < ρ}) := by
  set J : Set ℂ := {w | ‖w - c‖ ∈ Ico (ρ - δ) ρ}
  have hJ : J ⊆ holedPlane P r ∩ {w | ‖w - c‖ < ρ} := fun w hw =>
    ⟨mem_holedPlane_of_near hmargin (abs_le.2 ⟨le_sub_iff_add_le'.2 hw.1, sub_le_iff_le_add.2
        (le_add_of_nonneg_of_le hδ.le hw.2.le)⟩), hw.2⟩
  have hJc : IsPreconnected J :=
    isPreconnected_annulus isPreconnected_Ico fun x hx => le_trans (sub_nonneg.2 hδρ) hx.1
  have hpJ : (c : ℂ) + ((ρ - δ : ℝ) : ℂ) ∈ J := by
    show ‖(c : ℂ) + ((ρ - δ : ℝ) : ℂ) - c‖ ∈ Ico (ρ - δ) ρ
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hδρ)]
    exact ⟨le_rfl, sub_lt_self _ hδ⟩
  refine isPreconnected_of_forall ((c : ℂ) + ((ρ - δ : ℝ) : ℂ)) fun w ⟨hw, hwb⟩ => ?_
  rcases le_or_gt (ρ - δ) ‖w - c‖ with h | h
  · exact ⟨J, hJ, hpJ, ⟨h, hwb⟩, hJc⟩
  obtain ⟨ε, hside, hmono, hgrow⟩ := exists_away (c := c) w
  set g : ℝ → ℂ := fun s => w + ((ε * s : ℝ) : ℂ) * I
  have hρ : 0 ≤ ρ := hδ.le.trans hδρ
  have hcont : ContinuousOn (fun s => ‖g s - c‖) (Icc 0 ρ) := by fun_prop
  have hbetween : ρ - δ ∈ Icc ‖g 0 - c‖ ‖g ρ - c‖ :=
    ⟨by simpa [g] using h.le, (sub_le_self _ hδ.le : ρ - δ ≤ ρ).trans (hgrow ρ hρ)⟩
  obtain ⟨T, hT, hTe⟩ : ∃ T ∈ Icc 0 ρ, ‖g T - c‖ = ρ - δ :=
    intermediate_value_Icc hρ hcont hbetween
  have hgJ : g T ∈ J := by
    show ‖g T - c‖ ∈ Ico (ρ - δ) ρ
    rw [hTe]
    exact ⟨le_rfl, sub_lt_self _ hδ⟩
  refine ⟨g '' Icc 0 T ∪ J, union_subset ?_ hJ, .inr hpJ,
    .inl ⟨0, ⟨le_rfl, hT.1⟩, by simp [g]⟩,
    IsPreconnected.union (g T) ⟨T, ⟨hT.1, le_rfl⟩, rfl⟩ hgJ
      (isPreconnected_Icc.image _ (by fun_prop)) hJc⟩
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨mem_holedPlane_add hP hw hside hs.1,
    show ‖g s - c‖ < ρ by
      have := hmono s T hs.1 hs.2
      exact this.trans_lt (hTe.trans_lt (sub_lt_self _ hδ))⟩

include hP in
/-- **The outer part is connected.** -/
theorem isPreconnected_outer (hρ : 0 ≤ ρ) :
    IsPreconnected (holedPlane P r ∩ {w | ρ < ‖w - c‖}) := by
  obtain ⟨R, hRρ, hR⟩ : ∃ R, ρ < R ∧ ∀ q, ‖P q - c‖ + r q ≤ R := by
    cases nonempty_fintype ι
    refine ⟨ρ + 1 + ∑ q, |‖P q - c‖ + r q|,
      by linarith [Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => abs_nonneg (‖P q - c‖ + r q)],
      fun q => (le_abs_self _).trans ((Finset.single_le_sum
        (fun p _ => abs_nonneg (‖P p - c‖ + r p)) (Finset.mem_univ q)).trans (by linarith))⟩
  set J : Set ℂ := {w | ‖w - c‖ ∈ Ici R}
  have hJ : J ⊆ holedPlane P r ∩ {w | ρ < ‖w - c‖} := fun w hw => by
    refine ⟨fun q => ?_, hRρ.trans_le hw⟩
    have e := norm_sub_le_norm_sub_add_norm_sub w (P q) c
    linarith [hR q, show R ≤ ‖w - c‖ from hw]
  have hJc : IsPreconnected J := isPreconnected_annulus isPreconnected_Ici fun x hx =>
    (hρ.trans hRρ.le).trans hx
  have hpJ : (c : ℂ) + (R : ℂ) ∈ J := by
    show R ≤ ‖_ - (c : ℂ)‖
    rw [add_sub_cancel_left, Complex.norm_real]
    exact le_abs_self _
  refine isPreconnected_of_forall ((c : ℂ) + (R : ℂ)) fun w ⟨hw, hwb⟩ => ?_
  obtain ⟨ε, hside, hmono, hgrow⟩ := exists_away (c := c) w
  set g : ℝ → ℂ := fun s => w + ((ε * s : ℝ) : ℂ) * I
  have hR0 : 0 ≤ R := hρ.trans hRρ.le
  refine ⟨g '' Icc 0 R ∪ J, union_subset ?_ hJ, .inr hpJ, .inl ⟨0, ⟨le_rfl, hR0⟩, by simp [g]⟩,
    IsPreconnected.union (g R) ⟨R, ⟨hR0, le_rfl⟩, rfl⟩ (hgrow R hR0)
      (isPreconnected_Icc.image _ (by fun_prop)) hJc⟩
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨mem_holedPlane_add hP hw hside hs.1, ?_⟩
  show ρ < ‖g s - c‖
  refine lt_of_lt_of_le hwb ?_
  simpa [g] using hmono 0 s le_rfl hs.1

end FloerTheory.AbsoluteGrading.LinePlane
