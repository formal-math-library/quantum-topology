/-
Bounds of symmetric operators, mixed derivatives and unique continuation in the norm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Path
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetric operators on inner product spaces

## Main results

* `FurtherProofs.InstantonKnot.norm_apply_le_of_norm_pow_le`: Krein's lemma on symmetric
  operators.
* `FurtherProofs.InstantonKnot.mixed_deriv_eq`: mixed derivatives of a function of two variables
  agree.
* `FurtherProofs.InstantonKnot.eq_zero_of_norm_add_le'`: a path that nearly solves an equation
  with a symmetric operator and vanishes once is zero.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Krein's lemma.**  A symmetric operator whose powers grow on a vector at most like those of `K`
enlarges this vector at most by the factor `K`: the norms of its images are logarithmically
convex. -/
theorem norm_apply_le_of_norm_pow_le {T : X →ₗ[ℝ] X} (hT : T.IsSymmetric) {b : X} {C K : ℝ}
    (hK : 0 ≤ K) (h : ∀ n, ‖(T ^ n) b‖ ≤ C * K ^ n) : ‖T b‖ ≤ K * ‖b‖ := by
  by_contra! hlt
  have hT0 : 0 < ‖T b‖ := (mul_nonneg hK (norm_nonneg b)).trans_lt hlt
  have hb : 0 < ‖b‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hT0
  set r := ‖T b‖ / ‖b‖ with hr
  have hKr : K < r := (lt_div_iff₀ hb).2 hlt
  have hr0 : 0 < r := hK.trans_lt hKr
  -- the norms grow at least like the powers of `r`
  have key : ∀ n, 0 < ‖(T ^ n) b‖ ∧ r * ‖(T ^ n) b‖ ≤ ‖(T ^ (n + 1)) b‖ := fun n => by
    induction n with
    | zero => exact ⟨by simpa using hb, by simp [hr, div_mul_cancel₀ _ hb.ne']⟩
    | succ n ih =>
      have hpos := (mul_pos hr0 ih.1).trans_le ih.2
      have hsq : ‖(T ^ (n + 1)) b‖ ^ 2 ≤ ‖(T ^ n) b‖ * ‖(T ^ (n + 1 + 1)) b‖ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [pow_succ' T n]
        rw [Module.End.mul_apply, hT, pow_succ' T (n + 1), Module.End.mul_apply]
        exact real_inner_le_norm _ _
      refine ⟨hpos, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right ih.2 hpos.le, ih.1]
  have hgrow : ∀ n, r ^ n * ‖b‖ ≤ ‖(T ^ n) b‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (key n).2
  obtain rfl | hK0 := hK.eq_or_lt
  · have := (key 0).2.trans (h 1)
    simp only [pow_one, mul_zero] at this
    exact (mul_pos hr0 (key 0).1).not_ge this
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hK0).2 hKr)).eventually_gt_atTop
    (C / ‖b‖) |>.exists
  rw [div_pow, div_lt_div_iff₀ hb (pow_pos hK0 n)] at hn
  exact hn.not_ge ((hgrow n).trans (h n))

/-- **Mixed derivatives agree**, if both exist near the point and are continuous there. -/
theorem mixed_deriv_eq {f a b a' b' : ℝ → ℝ → ℝ}
    (ha : ∀ s r, HasDerivAt (fun s => f s r) (a s r) s)
    (hb : ∀ s r, HasDerivAt (fun r => f s r) (b s r) r)
    (ha' : ∀ s r, HasDerivAt (fun r => a s r) (a' s r) r)
    (hb' : ∀ s r, HasDerivAt (fun s => b s r) (b' s r) s)
    (hac : ContinuousAt (fun z : ℝ × ℝ => a' z.1 z.2) 0)
    (hbc : ContinuousAt (fun z : ℝ × ℝ => b' z.1 z.2) 0) : a' 0 0 = b' 0 0 := by
  -- the second difference is the value of either at a point of the square
  have key : ∀ h > 0, ∃ p ∈ Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h, ∃ q ∈ Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h,
      a' p.1 p.2 = b' q.1 q.2 := fun h hh => by
    have hmean : ∀ {φ ψ : ℝ → ℝ}, (∀ s, HasDerivAt φ (ψ s) s) →
        ∃ s ∈ Ioo 0 h, φ h - φ 0 = h * ψ s := fun {φ ψ} hφ => by
      obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope φ ψ hh
        (fun s _ => (hφ s).continuousAt.continuousWithinAt) fun s _ => hφ s
      exact ⟨s, hs, by rw [he, sub_zero, mul_div_cancel₀ _ hh.ne']⟩
    obtain ⟨s, hs, e₁⟩ := hmean fun s => (ha s h).sub (ha s 0)
    obtain ⟨r, hr, e₂⟩ := hmean (ha' s)
    obtain ⟨r', hr', e₃⟩ := hmean fun r => (hb h r).sub (hb 0 r)
    obtain ⟨s', hs', e₄⟩ := hmean fun s => hb' s r'
    refine ⟨(s, r), ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hr⟩, (s', r'),
      ⟨Ioo_subset_Icc_self hs', Ioo_subset_Icc_self hr'⟩, ?_⟩
    simp only [Pi.sub_apply] at e₁ e₃
    rw [e₂] at e₁
    rw [e₄] at e₃
    have h2 : h * (h * a' s r) = h * (h * b' s' r') := by linarith
    exact mul_left_cancel₀ hh.ne' (mul_left_cancel₀ hh.ne' h2)
  choose! p hp q hq hpq using key
  have hlim : ∀ {z : ℝ → ℝ × ℝ}, (∀ h > 0, z h ∈ Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h) →
      Tendsto z (𝓝[>] 0) (𝓝 0) := fun {z} hz => by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine Tendsto.prodMk_nhds
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_) <;>
    filter_upwards [self_mem_nhdsWithin] with h hh
    exacts [(hz h hh).1.1, (hz h hh).1.2, (hz h hh).2.1, (hz h hh).2.2]
  refine tendsto_nhds_unique ((hac.tendsto.comp (hlim hp)).congr' ?_) (hbc.tendsto.comp (hlim hq))
  filter_upwards [self_mem_nhdsWithin] with h hh using hpq h hh

/-- **Unique continuation** for a differentiable path `u` in an inner product space and its
continuous image `w` under a symmetric operator. -/
theorem eq_zero_of_norm_add_le' {u u' w : ℝ → X} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hw : Continuous w) (hs : ∀ s t, ⟪u s, w t⟫ = ⟪w s, u t⟫)
    (h : ∀ t, ∃ C, ∀ᶠ r in 𝓝 t, ‖u' r + w r‖ ≤ C * ‖u r‖) {t₀ : ℝ} (h0 : u t₀ = 0) (t : ℝ) :
    u t = 0 := by
  refine eq_zero_of_norm_add_le (s := univ) ordConnected_univ (fun t _ => (hu t).norm_sq)
    (fun t _ => ?_) (fun t _ => h t) (mem_univ t₀) h0 (mem_univ t)
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun s => ⟪slope u t s, w s + w t⟫) (𝓝[≠] t) (𝓝 ⟪u' t, w t + w t⟫) :=
    (hasDerivAt_iff_tendsto_slope.1 (hu t)).inner
      ((hw.tendsto t).mono_left nhdsWithin_le_nhds |>.add tendsto_const_nhds)
  rw [inner_add_right, ← two_mul] at h1
  refine h1.congr fun s => ?_
  rw [slope_def_module, slope_def_field, real_inner_smul_left, inner_sub_left, inner_add_right,
    inner_add_right, hs s t, real_inner_comm (u t) (w s)]
  ring

end FurtherProofs.InstantonKnot
