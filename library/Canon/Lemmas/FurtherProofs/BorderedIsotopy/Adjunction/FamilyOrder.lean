/-
Orders of differences after an orientation preserving family of maps.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder

/-!
# Orders after a family of maps

A function of the plane keeps its order at a zero when its values go through matrices that preserve
orientation and are continuous at the zero.  So two functions that agree at a point keep the order
of their difference there when both are followed by one family of maps that is differentiable in
the parameter and the point together, and preserves orientation.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.of_matrix`: matrices.
* `BorderedFloer.Strips.Adjunction.HasOrder.difference_family`: families of maps.
-/

open Set Filter Metric HeegaardFloer.ModelDisk
open scoped Topology ComplexConjugate

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {G F : ℂ → ℂ} {a : ℂ} {m : ℤ}

/-- A function that is close to an orientation preserving matrix applied to one with an order has
the same order. -/
theorem HasOrder.of_matrix (h : HasOrder G a m) {L : ℂ →L[ℝ] ℂ} (hL : 0 < L.det)
    (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝[≠] a, ‖F z - L (G z)‖ ≤ ε * ‖G z‖) : HasOrder F a m := by
  rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hL
  set α := clmHol L
  set β := clmAnti L
  have hαβ : ‖β‖ < ‖α‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
  refine (h.const_mul hα).of_re_div_pos hF ?_
  filter_upwards [hd ((‖α‖ - ‖β‖) / 2) (by linarith), h.eventually_ne_zero] with z hz hne
  have hpos : 0 < ‖G z‖ := norm_pos_iff.2 hne
  have h0 : α * G z ≠ 0 := mul_ne_zero hα hne
  have hlt : ‖F z - α * G z‖ < ‖α * G z‖ := by
    rw [norm_mul, show F z - α * G z = (F z - L (G z)) + β * conj (G z) by
      rw [clm_apply L (G z)]; ring]
    refine (norm_add_le _ _).trans_lt ((add_le_add hz le_rfl).trans_lt ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith
  have h3 : ‖F z / (α * G z) - 1‖ < 1 := by
    rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0)]
    exact hlt
  have h4 := (Complex.abs_re_le_norm _).trans_lt h3
  rw [Complex.sub_re, Complex.one_re] at h4
  linarith [(abs_lt.1 h4).1]

/-- **Differences after a family of maps.**  Two functions that agree at a point keep the order of
their difference when both go through a family of maps that preserves orientation. -/
theorem HasOrder.difference_family {f₁ f₂ : ℂ → ℂ} (h : HasOrder (fun z => f₂ z - f₁ z) a m)
    {g : ℂ × ℂ → ℂ} {D : ℂ × ℂ →L[ℝ] ℂ} (hg : HasStrictFDerivAt g D (a, f₁ a))
    (hD : 0 < (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).det) (h₁ : ContinuousAt f₁ a)
    (h₂ : ContinuousAt f₂ a) (h0 : f₁ a = f₂ a)
    (hc : ∀ᶠ z in 𝓝[≠] a, ContinuousAt (fun z => g (z, f₂ z) - g (z, f₁ z)) z) :
    HasOrder (fun z => g (z, f₂ z) - g (z, f₁ z)) a m := by
  refine h.of_matrix hD hc fun ε hε => ?_
  have ht : Tendsto (fun z => ((z, f₂ z), (z, f₁ z))) (𝓝 a) (𝓝 ((a, f₁ a), (a, f₁ a))) := by
    have h₂' : Tendsto f₂ (𝓝 a) (𝓝 (f₁ a)) := h0 ▸ h₂
    exact (tendsto_id.prodMk_nhds h₂').prodMk_nhds (tendsto_id.prodMk_nhds h₁)
  filter_upwards [nhdsWithin_le_nhds (ht.eventually (hg.isLittleO.bound hε))] with z hz
  simpa using hz

end BorderedFloer.Strips.Adjunction
