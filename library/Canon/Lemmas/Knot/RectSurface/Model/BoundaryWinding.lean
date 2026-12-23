/-
Functions without zeros on a model surface do not turn along its boundary.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.PlaneTurning
import Canon.Lemmas.Knot.RectSurface.Model.Body
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Turns along the boundary of the model surfaces

The body of the curve `w ^ 2 = poly g a x` has the involution `(x, w) ↦ (x, -w)`, which shifts the
boundary `level g a U` by half a period.  For a function `f` without zeros on the body the product
of `f` and its transform is a function of `x` on the closed region of an ellipse, so it does not
turn along the boundary, and neither does `f` (`winds_zero_level`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex Filter Topology
open scoped Real

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ}

/-- The unit disc as coordinates on the closed region of an ellipse with foci `-1, 1`. -/
def ellipsePoint (U : ℝ) (w : ℂ) : ℂ :=
  ((Real.cosh U * w.re : ℝ) : ℂ) + ((Real.sinh U * w.im : ℝ) : ℂ) * I

theorem continuous_ellipsePoint (U : ℝ) : Continuous (ellipsePoint U) := by
  unfold ellipsePoint; fun_prop

theorem ellipsePoint_rim (U θ : ℝ) :
    ellipsePoint U (PoleDegree.rim θ) = cosh ((U : ℂ) + θ * I) := by
  rw [ellipsePoint, PoleDegree.rim, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, cosh_add, cosh_mul_I,
    sinh_mul_I]
  push_cast
  ring

theorem height_ellipsePoint {U : ℝ} (hU : 0 < U) (w y : ℂ) :
    height U (ellipsePoint U w, y) = 1 - ‖w‖ ^ 2 := by
  have h1 := (Real.cosh_pos U).ne'
  have h2 := (Real.sinh_pos_iff.2 hU).ne'
  have e1 : (ellipsePoint U w).re = Real.cosh U * w.re := by
    rw [ellipsePoint, add_re, ofReal_re, mul_re, ofReal_im, I_im, I_re]; ring
  have e2 : (ellipsePoint U w).im = Real.sinh U * w.im := by
    rw [ellipsePoint, add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_im, I_re]; ring
  rw [height, e1, e2, mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2, Complex.sq_norm,
    normSq_apply]
  ring

/-- A function of the body invariant under the involution has no turns along the boundary, if it
has no zeros. -/
theorem winds_zero_level_of_even (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) {F : ℂ × ℂ → ℂ}
    (hF : ContinuousOn F (body g a U)) (h0 : ∀ q ∈ body g a U, F q ≠ 0)
    (heven : ∀ q ∈ body g a U, F (q.1, -q.2) = F q) :
    PoleDegree.Winds (fun θ => F (level g a U θ)) 0 := by
  have hex : ∀ p : ℂ, ∃ y : ℂ, p = y * y := fun p => IsAlgClosed.exists_eq_mul_self p
  choose root hroot using hex
  let q : ℂ → ℂ × ℂ := fun w => (ellipsePoint U w, root (poly g a (ellipsePoint U w)))
  have hq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, q w ∈ body g a U := fun w hw => by
    refine ⟨mem_curve.2 (hroot _).symm, ?_⟩
    rw [height_ellipsePoint hU]
    nlinarith [norm_nonneg w, mem_closedBall_zero_iff.1 hw]
  have hbody : ∀ {x y : ℂ}, (x, y) ∈ body g a U → (x, -y) ∈ body g a U := fun {x y} h =>
    ⟨mem_curve.2 (by rw [neg_mul_neg]; exact mem_curve.1 h.1), h.2⟩
  have hpoly : Continuous fun w => poly g a (ellipsePoint U w) := by
    have := continuous_ellipsePoint U
    unfold poly
    fun_prop
  have hG : ContinuousOn (fun w => F (q w)) (Metric.closedBall 0 1) := by
    intro w₀ hw₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.1 (hF _ (hq w₀ hw₀)) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.1 (hF _ (hbody (hq w₀ hw₀))) ε hε
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hx := Metric.tendsto_nhds.1 ((continuous_ellipsePoint U).tendsto w₀) δ hδ
    have hp := Metric.tendsto_nhds.1 (hpoly.tendsto w₀) (δ * δ) (mul_pos hδ hδ)
    filter_upwards [nhdsWithin_le_nhds hx, nhdsWithin_le_nhds hp, self_mem_nhdsWithin]
      with w hwx hwp hw
    have hor : dist (q w).2 (q w₀).2 < δ ∨ dist (q w).2 (-(q w₀).2) < δ := by
      by_contra hc
      rw [not_or, not_lt, not_lt, dist_eq_norm, dist_eq_norm, sub_neg_eq_add] at hc
      have hmul : δ * δ ≤ ‖(q w).2 - (q w₀).2‖ * ‖(q w).2 + (q w₀).2‖ :=
        mul_le_mul hc.1 hc.2 hδ.le (norm_nonneg _)
      rw [← norm_mul] at hmul
      have e : ((q w).2 - (q w₀).2) * ((q w).2 + (q w₀).2) =
          poly g a (ellipsePoint U w) - poly g a (ellipsePoint U w₀) := by
        have h1 := hroot (poly g a (ellipsePoint U w))
        have h2 := hroot (poly g a (ellipsePoint U w₀))
        simp only [q]
        linear_combination h2 - h1
      rw [e, ← dist_eq_norm] at hmul
      linarith
    rcases hor with h | h
    · exact h₁ (hq w hw) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hwx.trans_le (min_le_left _ _), h.trans_le (min_le_left _ _)⟩)
    · have := h₂ (hq w hw) (show dist (q w) ((q w₀).1, -(q w₀).2) < δ₂ by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hwx.trans_le (min_le_right _ _), h.trans_le (min_le_right _ _)⟩)
      rwa [heven _ (hq w₀ hw₀)] at this
  have hsq (w) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : w * w ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul]
    exact mul_le_one₀ hw (norm_nonneg w) hw
  have h := PoleDegree.winds_of_ne_zero (g := fun w => F (q (w * w)))
    (hG.comp (Continuous.continuousOn (by fun_prop)) hsq) fun w hw => h0 _ (hq _ (hsq w hw))
  convert h using 2 with θ
  have e : PoleDegree.rim θ * PoleDegree.rim θ = PoleDegree.rim (2 * θ) := by
    simp only [PoleDegree.rim, ← exp_add]
    push_cast
    ring_nf
  have h1 : (level g a U θ).1 = ellipsePoint U (PoleDegree.rim (2 * θ)) := by
    rw [ellipsePoint_rim]
    push_cast
    rfl
  have hlev : level g a U θ ∈ body g a U :=
    ⟨level_mem_curve hr hU θ, (height_collar_eq_zero hU (re_level_arg U θ)).ge⟩
  rw [e]
  have h2 := mem_curve.1 hlev.1
  rw [h1, hroot (poly g a (ellipsePoint U (PoleDegree.rim (2 * θ))))] at h2
  rcases mul_self_eq_mul_self_iff.1 h2 with h3 | h3
  · exact congrArg F (Prod.ext h1 h3)
  · rw [← heven _ hlev]
    exact congrArg F (Prod.ext h1 (by show -(level g a U θ).2 = _; rw [h3, neg_neg]))

/-- **Turns along the boundary.**  A function without zeros on the body does not turn along the
boundary curve. -/
theorem winds_zero_level (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) {f : ℂ × ℂ → ℂ}
    (hf : ContinuousOn f (body g a U)) (h0 : ∀ q ∈ body g a U, f q ≠ 0) :
    PoleDegree.Winds (fun θ => f (level g a U θ)) 0 := by
  let ι : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, -q.2)
  have hι : MapsTo ι (body g a U) (body g a U) := fun q h =>
    ⟨mem_curve.2 (by show -q.2 * -q.2 = _; rw [neg_mul_neg]; exact mem_curve.1 h.1), h.2⟩
  have hlev : ∀ θ, level g a U θ ∈ body g a U := fun θ =>
    ⟨level_mem_curve hr hU θ, (height_collar_eq_zero hU (re_level_arg U θ)).ge⟩
  have heven := winds_zero_level_of_even hr hU (F := fun q => f q * f (ι q))
    (hf.mul (hf.comp (Continuous.continuousOn (by fun_prop)) hι))
    (fun q hq => mul_ne_zero (h0 q hq) (h0 _ (hι hq)))
    fun q _ => by simp only [ι, neg_neg, Prod.mk.eta, mul_comm]
  have hc : Continuous fun θ => f (level g a U θ) :=
    hf.comp_continuous (contDiff_level hU).continuous hlev
  have hp : Function.Periodic (fun θ => f (level g a U θ)) (2 * π) := fun θ =>
    congrArg f (periodic_level g a U θ)
  have hshift : ∀ θ, level g a U (θ + π) = ι (level g a U θ) := fun θ => by
    show collar g a _ = _
    rw [show (U : ℂ) + 2 * ((θ + π : ℝ) : ℂ) * I = (U + 2 * θ * I) + 2 * π * I by
      push_cast; ring, collar_add_two_pi_I]
    rfl
  obtain ⟨n, hn⟩ := FloerAnalysis.SpinClass.exists_winds (g := fun θ => f (level g a U (θ + π)))
    (hc.comp (by fun_prop)) (fun θ => h0 _ (hlev _))
    fun θ => by simp only []; rw [add_right_comm]; exact hp (θ + π)
  have hn' : PoleDegree.Winds (fun θ => f (level g a U θ)) n :=
    FloerAnalysis.SpinClass.winds_shift hc (fun θ => h0 _ (hlev θ)) hp π hn
  have hsum := hn'.mul hn
  simp only [hshift] at hsum
  have h2n : n + n = 0 := hsum.unique heven
  have hz : n = 0 := by omega
  exact hz ▸ hn'

end Knot.SpineModel

end
