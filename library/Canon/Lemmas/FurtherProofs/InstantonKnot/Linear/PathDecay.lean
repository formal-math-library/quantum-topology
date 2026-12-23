/-
Exponential decay of paths with `w' = - H w` and symmetric operators `H`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceEnergy
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Decay of paths

Let `w` be a path in an inner product space with `w' = - H w`, where the operators `H t` are
symmetric, not necessarily continuous, are bounded below at `w t` and vary slowly.  Then the square
of the norm of `w` is convex enough to fall exponentially from both ends of the interval.

## Main results

* `FurtherProofs.InstantonKnot.sq_norm_sub_le_inner`: the second derivative of the norm.
* `FurtherProofs.InstantonKnot.sq_norm_le_add_exp`: the decay.
-/

open Filter Module Set Topology
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {H : ℝ → End ℝ S} {K : ℝ}

/-- **The second derivative of the norm** of a path with `w' = - H w`. -/
theorem sq_norm_sub_le_inner {w w' : ℝ → S} {w'' : S} {t : ℝ} (hH : (H t).IsSymmetric)
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' w'' t)
    (heq : ∀ᶠ s in 𝓝 t, w' s = -H s (w s))
    (hK : ∀ᶠ s in 𝓝 t, ‖H s (w s) - H t (w s)‖ ≤ K * |s - t| * ‖w s‖) :
    ‖w' t‖ ^ 2 - K * ‖w t‖ ^ 2 ≤ ⟪w'', w t⟫ := by
  set g := fun s => ⟪w' s, w t⟫ + ⟪w s, H t (w t)⟫
  have h1 : HasDerivAt g (⟪w'', w t⟫ + ⟪w' t, H t (w t)⟫) t :=
    ((hw'.inner ℝ (hasDerivAt_const t (w t))).fun_add
      (hw.inner ℝ (hasDerivAt_const t (H t (w t))))).congr_deriv (by simp)
  have h2 : ∀ᶠ s in 𝓝 t, g s = -⟪H s (w s) - H t (w s), w t⟫ := by
    filter_upwards [heq] with s hs
    simp only [g, hs, inner_neg_left, inner_sub_left, ← hH (w s) (w t)]
    ring
  have h3 : g t = 0 := by simpa using h2.self_of_nhds
  have h4 : ∀ᶠ s in 𝓝[≠] t, -(K * ‖w s‖ * ‖w t‖) ≤ slope g t s := by
    filter_upwards [self_mem_nhdsWithin, h2.filter_mono nhdsWithin_le_nhds,
      hK.filter_mono nhdsWithin_le_nhds] with s hs h2 hK
    have h5 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hs)
    refine neg_le_of_abs_le ?_
    rw [slope_def_field, h3, sub_zero, h2, abs_div, abs_neg, div_le_iff₀ h5]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hK
      (norm_nonneg _)).trans_eq ?_)
    ring
  have h5 : Tendsto (fun s => -(K * ‖w s‖ * ‖w t‖)) (𝓝[≠] t) (𝓝 (-(K * ‖w t‖ * ‖w t‖))) :=
    (((hw.continuousAt.norm.const_mul K).mul_const _).neg).tendsto.mono_left nhdsWithin_le_nhds
  have h6 := le_of_tendsto_of_tendsto h5 (hasDerivAt_iff_tendsto_slope.1 h1) h4
  have h7 : H t (w t) = -w' t := by rw [heq.self_of_nhds, neg_neg]
  rw [h7, inner_neg_right, real_inner_self_eq_norm_sq] at h6
  linarith

/-- **Decay of a path** with `w' = - H w` from both ends of an interval. -/
theorem sq_norm_le_add_exp {w w' w'' : ℝ → S} {a b c μ : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c)
    (hμc : μ ^ 2 + 2 * K ≤ 4 * c ^ 2) (hw : ∀ t, HasDerivAt w (w' t) t)
    (hw' : ∀ t, HasDerivAt w' (w'' t) t) (hH : ∀ t ∈ Ioo a b, (H t).IsSymmetric)
    (heq : ∀ t ∈ Ioo a b, w' t = -H t (w t)) (hHc : ∀ t ∈ Ioo a b, c * ‖w t‖ ≤ ‖H t (w t)‖)
    (hK : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, ‖H s (w s) - H t (w s)‖ ≤ K * |s - t| * ‖w s‖) {t : ℝ}
    (ht : t ∈ Icc a b) : ‖w t‖ ^ 2 ≤
      ‖w a‖ ^ 2 * Real.exp (-μ * (t - a)) + ‖w b‖ ^ 2 * Real.exp (-μ * (b - t)) := by
  refine PropertyP.le_add_exp_of_sq_mul_le (f := fun t => ‖w t‖ ^ 2)
    (f' := fun t => 2 * ⟪w' t, w t⟫)
    (f'' := fun t => 2 * (⟪w'' t, w t⟫ + ‖w' t‖ ^ 2)) hμ (fun t _ => ?_) (fun t _ => ?_)
    (fun t ht => ?_) (sq_nonneg _) (sq_nonneg _) ht
  · exact (hw t).norm_sq.congr_deriv (by rw [real_inner_comm])
  · refine (((hw' t).inner ℝ (hw t)).const_mul 2).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, add_comm]
  · have h1 := Ioo_mem_nhds ht.1 ht.2
    have h2 := sq_norm_sub_le_inner (hH t ht) (hw t) (hw' t) (mem_of_superset h1 heq)
      (mem_of_superset h1 (hK t ht))
    have h3 := pow_le_pow_left₀ (by positivity) (hHc t ht) 2
    rw [← norm_neg (H t (w t)), ← heq t ht, mul_pow] at h3
    have h4 := mul_le_mul_of_nonneg_right hμc (sq_nonneg ‖w t‖)
    linarith

end FurtherProofs.InstantonKnot
