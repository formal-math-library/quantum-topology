/-
Unique continuation for paths that solve an equation with a symmetric operator.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unique continuation for paths

Let `u` be a path in an inner product space and `w t` the image of `u t` under a symmetric operator
that does not depend on the time and need not be bounded.  If `u' + w` is bounded by `u`, then `u`
is zero as soon as it is zero at one time.  Both directions of time are allowed: the quotient
`⟪u, w⟫ / ‖u‖²` is bounded above in the direction of time, so `‖u‖` cannot reach zero, and with the
time reversed the operator changes its sign.

## Main results

* `FurtherProofs.InstantonKnot.eq_zero_of_norm_add_le`: unique continuation.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {u u' w : ℝ → X}

/-- The derivative of the quotient `⟪u, w⟫ / ‖u‖²`, without denominators. -/
private theorem rayleigh_le {u v w : X} {C : ℝ} (h : ‖v + w‖ ≤ C * ‖u‖) (hu : u ≠ 0) :
    2 * ⟪v, w⟫ * ‖u‖ ^ 2 - ⟪u, w⟫ * (2 * ⟪u, v⟫) ≤ C ^ 2 / 2 * (‖u‖ ^ 2) ^ 2 := by
  obtain ⟨f, rfl⟩ : ∃ f, v = f - w := ⟨v + w, (add_sub_cancel_right v w).symm⟩
  rw [sub_add_cancel] at h
  have hq : 0 < ‖u‖ ^ 2 := by positivity
  have h1 : 0 ≤ ‖(‖u‖ ^ 2 / 2) • f - (‖u‖ ^ 2 • w - ⟪u, w⟫ • u)‖ ^ 2 := sq_nonneg _
  have h2 : ‖f‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine le_of_mul_le_mul_left ?_ hq
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq] at h1 ⊢
  rw [real_inner_comm u f, real_inner_comm u w] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (‖u‖ ^ 2))]

/-- The path does not reach zero. -/
private theorem ne_zero_of_norm_add_le {a b C : ℝ} (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * ⟪u t, u' t⟫) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivAt (fun s => ⟪u s, w s⟫) (2 * ⟪u' t, w t⟫) t)
    (h3 : ∀ t ∈ Icc a b, ‖u' t + w t‖ ≤ C * ‖u t‖) (ha : u a ≠ 0) : u b ≠ 0 := fun hb => by
  have hc : ContinuousOn (fun s => ‖u s‖ ^ 2) (Icc a b) := fun t ht =>
    (h1 t ht).continuousAt.continuousWithinAt
  -- the first zero
  obtain ⟨s, ⟨hs, hs0⟩, hsm⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left : IsCompact (Icc a b ∩ (fun s => ‖u s‖ ^ 2) ⁻¹' {0})).exists_isLeast
    ⟨b, right_mem_Icc.2 hab, by simp [hb]⟩
  have hpos : ∀ t ∈ Ico a s, u t ≠ 0 := fun t ht h0 =>
    ht.2.not_ge (hsm ⟨⟨ht.1, ht.2.le.trans hs.2⟩, by simp [h0]⟩)
  have has : a < s := hs.1.lt_of_ne fun h => ha (by simpa [← h] using hs0)
  have hsub : ∀ t ∈ Ico a s, t ∈ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  -- the quotient
  have hN : ∀ t ∈ Ico a s, HasDerivAt (fun s => ⟪u s, w s⟫ / ‖u s‖ ^ 2)
      ((2 * ⟪u' t, w t⟫ * ‖u t‖ ^ 2 - ⟪u t, w t⟫ * (2 * ⟪u t, u' t⟫)) / (‖u t‖ ^ 2) ^ 2) t :=
    fun t ht => (h2 t (hsub t ht)).div (h1 t (hsub t ht)) (by simpa using hpos t ht)
  have hint : interior (Ico a s) ⊆ Ico a s := interior_subset
  have h4 : ∀ t ∈ Ico a s, ⟪u t, w t⟫ ≤
      (⟪u a, w a⟫ / ‖u a‖ ^ 2 + C ^ 2 / 2 * (s - a)) * ‖u t‖ ^ 2 := fun t ht => by
    have h := (convex_Ico a s).image_sub_le_mul_sub_of_deriv_le
      (fun t ht => (hN t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hN t (hint ht)).differentiableAt.differentiableWithinAt)
      (C := C ^ 2 / 2) (fun t ht => ?_) a ⟨le_rfl, has⟩ t ht ht.1
    · have hq : 0 < ‖u t‖ ^ 2 := by
        have := hpos t ht
        positivity
      refine (div_le_iff₀ hq).1 ?_
      nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 ht.2.le)]
    · have hq : 0 < ‖u t‖ ^ 2 := by
        have := hpos t (hint ht)
        positivity
      rw [(hN t (hint ht)).deriv, div_le_iff₀ (by positivity)]
      exact rayleigh_le (h3 t (hsub t (hint ht))) (hpos t (hint ht))
  set K := ⟪u a, w a⟫ / ‖u a‖ ^ 2 + C ^ 2 / 2 * (s - a)
  -- the length
  have hg : ∀ t ∈ Icc a s, HasDerivAt (fun r => ‖u r‖ ^ 2 * Real.exp ((2 * C + 2 * K) * r))
      (2 * ⟪u t, u' t⟫ * Real.exp ((2 * C + 2 * K) * t) +
        ‖u t‖ ^ 2 * (Real.exp ((2 * C + 2 * K) * t) * (2 * C + 2 * K))) t := fun t ht => by
    refine (h1 t ⟨ht.1, ht.2.trans hs.2⟩).mul ?_
    simpa using ((hasDerivAt_id t).const_mul (2 * C + 2 * K)).exp
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a s)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by
      rw [interior_Icc] at ht
      have ht' : t ∈ Ico a s := ⟨ht.1.le, ht.2⟩
      rw [(hg t ⟨ht.1.le, ht.2.le⟩).deriv]
      have h5 : -(C * ‖u t‖ ^ 2) ≤ ⟪u t, u' t + w t⟫ := by
        have h := (abs_real_inner_le_norm (u t) (u' t + w t)).trans
          (mul_le_mul_of_nonneg_left (h3 t (hsub t ht')) (norm_nonneg _))
        have := (abs_le.1 h).1
        nlinarith
      rw [inner_add_right] at h5
      have h6 := h4 t ht'
      have h7 : 0 ≤ 2 * ⟪u t, u' t⟫ + ‖u t‖ ^ 2 * (2 * C + 2 * K) := by linarith
      have h8 := mul_nonneg h7 (Real.exp_pos ((2 * C + 2 * K) * t)).le
      linarith
  have h9 := hm (left_mem_Icc.2 has.le) (right_mem_Icc.2 has.le) has.le
  have h10 : ‖u s‖ ^ 2 = 0 := hs0
  have h11 : ‖u a‖ ^ 2 * Real.exp ((2 * C + 2 * K) * a) ≤ 0 := h9.trans_eq (by simp [h10])
  exact h11.not_gt (by positivity)

/-- **Unique continuation** for a path `u` with the derivative `u'`.  The derivatives of `‖u‖²` and
of `⟪u, w⟫` are those of a path with the image `w` under a symmetric operator. -/
theorem eq_zero_of_norm_add_le {s : Set ℝ} (hs : s.OrdConnected)
    (h1 : ∀ t ∈ s, HasDerivAt (fun r => ‖u r‖ ^ 2) (2 * ⟪u t, u' t⟫) t)
    (h2 : ∀ t ∈ s, HasDerivAt (fun r => ⟪u r, w r⟫) (2 * ⟪u' t, w t⟫) t)
    (h3 : ∀ t ∈ s, ∃ C, ∀ᶠ r in 𝓝 t, ‖u' r + w r‖ ≤ C * ‖u r‖) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (h0 : u t₀ = 0) {t : ℝ} (ht : t ∈ s) : u t = 0 := by
  -- a uniform constant
  have h4 : ∀ a b, Icc a b ⊆ s → ∃ C, ∀ r ∈ Icc a b, ‖u' r + w r‖ ≤ C * ‖u r‖ := fun a b hab => by
    refine isCompact_Icc.induction_on (p := fun A => ∃ C, ∀ r ∈ A, ‖u' r + w r‖ ≤ C * ‖u r‖)
      ⟨0, by simp⟩ (fun A B hAB ⟨C, hC⟩ => ⟨C, fun r hr => hC r (hAB hr)⟩) ?_ fun r hr => ?_
    · rintro A B ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨max C D, fun r hr => ?_⟩
      obtain hr | hr := hr
      · exact (hC r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact (hD r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · obtain ⟨C, hC⟩ := h3 r (hab hr)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun r hr => hr⟩
  by_contra h
  obtain hle | hle := le_total t t₀
  · have hsub := hs.out ht ht₀
    obtain ⟨C, hC⟩ := h4 t t₀ hsub
    exact ne_zero_of_norm_add_le hle (fun r hr => h1 r (hsub hr)) (fun r hr => h2 r (hsub hr)) hC h
      h0
  · have hsub := hs.out ht₀ ht
    obtain ⟨C, hC⟩ := h4 t₀ t hsub
    have hneg : ∀ r ∈ Icc (-t) (-t₀), -r ∈ Icc t₀ t := fun r hr =>
      ⟨le_neg.1 hr.2, neg_le.1 hr.1⟩
    refine ne_zero_of_norm_add_le (u := fun r => u (-r)) (u' := fun r => -u' (-r))
      (w := fun r => -w (-r)) (C := C) (neg_le_neg hle) (fun r hr => ?_) (fun r hr => ?_)
      (fun r hr => ?_) (by simpa using h) (by simpa using h0)
    · have h5 := (h1 (-r) (hsub (hneg r hr))).scomp r (hasDerivAt_neg r)
      simpa [Function.comp_def] using h5
    · have h5 := ((h2 (-r) (hsub (hneg r hr))).scomp r (hasDerivAt_neg r)).fun_neg
      simpa [Function.comp_def] using h5
    · have h5 := hC (-r) (hneg r hr)
      rwa [← neg_add, norm_neg]

end FurtherProofs.InstantonKnot
