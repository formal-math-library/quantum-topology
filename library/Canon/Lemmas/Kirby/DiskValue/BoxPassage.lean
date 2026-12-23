/-
The closed component in the box of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.SlidePosition

/-!
# The closed component in the box of a slide

In the box of a handle slide the closed component runs straight through the window.  It passes
through this window once in every period.

## Main results

* `Kirby.DiskValue.isPassage_slideWindow`: the tube along the closed component passes through the
  window.
* `Kirby.DiskValue.eq_of_mem_slideWindow`: the component is nowhere else in the window.
-/

open Set RibbonGraphB

noncomputable section

namespace Kirby.DiskValue

variable {c d r s h : ℝ} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The tube along the closed component passes through the window of the slide. -/
theorem isPassage_slideWindow (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hA : ∀ t ∈ Icc (-7 / 8 : ℝ) (7 / 8), ∀ u w,
      A (t, u, w) = (c + (2 * u - 3) * r, -w, d + 2 * h * t))
    (hG : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s →
      |q.2.2 - d| ≤ 7 / 4 * h → G q = toCube q) {ι : Type*} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {l : ι}
    (hΩ : Ω l = slideWindow c d r s h) :
    IsPassage (G ∘ A) Ω l false (3 / 22) (4 / 11) (1 / s) fun v => 3 / 2 * v := by
  refine ⟨by fun_prop, fun v _ => ?_, ⟨by norm_num, by positivity⟩, by norm_num,
    min (1 / 4) (s / 2), by positivity, fun v hv u w hu hw => ?_⟩
  · rw [deriv_const_mul_field', deriv_id'']
    norm_num
  · have hu := abs_lt.1 (hu.trans_le (min_le_left _ _))
    have hw := hw.trans_le (min_le_right _ _)
    rw [Function.comp_apply, hA _ ⟨by linarith [hv.1], by linarith [hv.2]⟩, hG, hΩ]
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [toCube, slideWindow, outward, Bool.false_eq_true, if_false]
      · field_simp
        ring
      · ring
      · ring
    · exact abs_lt.2 ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · rw [abs_neg]
      linarith
    · exact abs_le.2 ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩

/-- The closed component is in the window of the slide only where it passes through it. -/
theorem eq_of_mem_slideWindow (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) {B : Set (ℝ × ℝ × ℝ)}
    (hB : B = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h}) {γ : ℝ → ℝ × ℝ × ℝ}
    (hper : ∀ t, γ (t + 4) = γ t)
    (hγ : ∀ t ∈ Icc (-1 : ℝ) 1, γ t = (c - 3 * r, 0, d + 2 * h * t))
    (hγ' : ∀ t ∈ Icc (1 : ℝ) 3, γ t ∉ B) (hGi : Function.Injective G)
    (hG : ∀ q : ℝ × ℝ × ℝ, |q.1 - c| < 31 / 8 * r → |q.2.1| < 3 / 4 * s →
      |q.2.2 - d| ≤ 7 / 4 * h → G q = toCube q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4)
    (hw : G (γ t) ∈ slideWindow c d r s h '' Icc 0 1) :
    (∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), t = 3 / 2 * v) ∨
      ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), t = 3 / 2 * v + 4 := by
  obtain ⟨x, hx, e⟩ := hw
  obtain ⟨h1, h2, h3⟩ := coord_mem_Icc hx
  have h4 : |c - 15 / 4 * r + 11 / 2 * r * x.2.1 - c| < 31 / 8 * r :=
    abs_lt.2 ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have h5 : |-s * (x.1 - 1 / 2)| < 3 / 4 * s :=
    abs_lt.2 ⟨by nlinarith [h1.2], by nlinarith [h1.1]⟩
  have h6 : |d + 3 * h * (x.2.2 - 1 / 2) - d| ≤ 7 / 4 * h :=
    abs_le.2 ⟨by nlinarith [h3.1], by nlinarith [h3.2]⟩
  have h7 : γ t = (c - 15 / 4 * r + 11 / 2 * r * x.2.1, -s * (x.1 - 1 / 2),
      d + 3 * h * (x.2.2 - 1 / 2)) := by
    refine hGi (e.symm.trans (Eq.trans ?_ (hG _ h4 h5 h6).symm))
    refine Prod.ext ?_ rfl
    simp only [toCube, slideWindow]
    ring
  have h8 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t = (c - 15 / 4 * r + 11 / 2 * r * x.2.1, -s * (x.1 - 1 / 2),
      d + 3 * h * (x.2.2 - 1 / 2)) → t = 3 / 2 * (x.2.2 - 1 / 2) := fun t ht e => by
    have h9 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ((hγ t ht).symm.trans e)
    have h9 : d + 2 * h * t = d + 3 * h * (x.2.2 - 1 / 2) := h9
    have h10 : h * t = h * (3 / 2 * (x.2.2 - 1 / 2)) := by linarith
    exact mul_left_cancel₀ hh.ne' h10
  have hv : x.2.2 - 1 / 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rcases le_total t 1 with h9 | h9
  · exact .inl ⟨_, hv, h8 t ⟨by linarith [ht.1], h9⟩ h7⟩
  rcases le_total t 3 with h10 | h10
  · refine absurd ?_ (hγ' t ⟨h9, h10⟩)
    rw [h7, hB]
    exact ⟨h4.trans (by linarith), h5.trans (by linarith), h6.trans_lt (by linarith)⟩
  · have h11 := hper (t - 4)
    rw [sub_add_cancel] at h11
    have h12 := h8 (t - 4) ⟨by linarith, by linarith [ht.2]⟩ (h11.symm.trans h7)
    exact .inr ⟨_, hv, by linarith⟩

end Kirby.DiskValue

end
