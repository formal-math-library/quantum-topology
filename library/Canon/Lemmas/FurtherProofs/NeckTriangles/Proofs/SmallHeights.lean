/-
Thin triples of small height are near the cross.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.NeckTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Thin triples of small height

The circles of a thin triple of small height are near the cross, and sums with values on them have
small lifts.

## Main results

* `FurtherProofs.NeckTriangles.exists_isThin_thinCircles`: the heights.
-/

open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle

/-- **Thin triples of small height** are thin. -/
theorem exists_isThin_thinCircles : ∃ h₀ > 0, ∀ {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h)
    (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R), h ≤ h₀ → (thinCircles h0 h1 hq).IsThin := by
  obtain ⟨h₁, hh₁, hlift⟩ := exists_hasSmallLifts one_half_pos
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three] :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  refine ⟨min h₁ ((1 - Real.cos (1 / 4)) / 2), by positivity, fun {h R q} h0 h1 hq hh =>
    ⟨fun i w hw => ?_, hlift h ((abs_of_pos h0).trans_le (hh.trans (min_le_left _ _)))⟩⟩
  have hh2 := hh.trans (min_le_right _ _)
  have key : ∀ {a b : ℝ}, Circle.exp a = Circle.exp b → Real.cos a = Real.cos b := fun hab => by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun z : Circle => (z : ℂ).re) hab
  obtain ⟨s, hs⟩ := hw
  rw [Pinch.crossFunction]
  fin_cases i
  · have h := key (b := w.im) (Circle.exp_zero.trans (congrArg Prod.snd hs))
    rw [← h, Real.cos_zero, sub_self, mul_zero]
    positivity
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have h2 := key (a := ((θ : ℂ) + ((h * thinHeight θ : ℝ) : ℂ) * Complex.I).im) (b := w.im)
      (congrArg Prod.snd ((thinLower_exp h θ).symm.trans hs))
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add] at h2
    have h3 := Real.one_sub_sq_div_two_le_cos (x := h * thinHeight θ)
    have h4 : (h * thinHeight θ) ^ 2 ≤ h ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg h)
        ((sq_le_one_iff_abs_le_one _).2 (abs_thinHeight_le_one θ))
    nlinarith [Real.neg_one_le_cos w.re, Real.cos_le_one w.im]
  · have h := key (b := w.re) (Circle.exp_zero.trans (congrArg Prod.fst hs))
    rw [← h, Real.cos_zero, sub_self, zero_mul]
    positivity

end FurtherProofs.NeckTriangles

end
