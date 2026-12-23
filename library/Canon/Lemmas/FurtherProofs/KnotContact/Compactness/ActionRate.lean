/-
The actions of the half circles in a curve near a cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NeckSequences
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NoDrift
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Slices

/-!
# Exponential decay of the action

On necks near the cylinder over a nondegenerate chord the action of a half circle differs from that
of the cylinder by at most a multiple of its derivative in the logarithm of the radius, by the
isoperimetric inequality.  So the difference is exponentially small away from the ends of the neck.
The exponent depends on the constants of the chord and of the structures only.

## Main definition

* `KnotContact.Compactness.IsNeckSetting`: the setting for exponential decay on necks.

## Main result

* `KnotContact.Compactness.exists_isNeckSetting`: the decay of the action.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

/-- The setting for curves on necks near the cylinder `i`: the members of the family belong to
cylindrical structures, the chord is nondegenerate, and the actions of the slices come near to that
of the cylinder with the exponent `r`. -/
structure IsNeckSetting (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (i : Chord L × Bool) (r : ℝ) :
    Prop where
  isFamily : IsFamily 𝒯
  isLagrangianCone : IsLagrangianCone L
  isNondegenerate : i.1.IsNondegenerate
  exists_isContactBound : ∃ c > 0, ∀ T ∈ 𝒯, ∃ J, IsCylindrical J ∧ T ∈ cylindricalTargets J ∧
    IsContactBound J R c
  pos : 0 < r
  le_one : r ≤ 1
  exists_abs_halfAction_sub_le : ∀ (T : ℕ → Target) (u : ℕ → ℂ → Phase) (x t t' : ℕ → ℝ),
    IsNeckSequence 𝒯 L R i T u x t t' → ∀ θ : ℝ, 1 / 2 < θ → ∃ M : ℝ, ∀ᶠ n in atTop, ∀ a : ℝ,
      θ ≤ neckDepth (t n) (t' n) a →
        |(T n).halfAction (u n) (x n) (Real.exp a) - (chordCylinders L).action i| ≤
          M * Real.exp (-r * neckDepth (t n) (t' n) a)

/-- A bounded function that is at most a multiple of its derivative is exponentially small inside an
interval. -/
private theorem abs_le_exp_of_abs_le_deriv {f f' : ℝ → ℝ} {C M a b : ℝ} (hC : 0 < C)
    (hd : ∀ τ ∈ Icc a b, HasDerivAt f (f' τ) τ) (h : ∀ τ ∈ Icc a b, |f τ| ≤ C * f' τ)
    (hM : ∀ τ ∈ Icc a b, |f τ| ≤ M) {τ : ℝ} (hτ : τ ∈ Icc a b) :
    |f τ| ≤ M * Real.exp (-C⁻¹ * min (τ - a) (b - τ)) := by
  have hab : a ≤ b := hτ.1.trans hτ.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM τ hτ)
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      MonotoneOn (fun τ => f τ * Real.exp (σ * C⁻¹ * τ)) (Icc a b) := by
    have h1 : ∀ τ ∈ Icc a b, HasDerivAt (fun τ => f τ * Real.exp (σ * C⁻¹ * τ))
        ((f' τ + σ * C⁻¹ * f τ) * Real.exp (σ * C⁻¹ * τ)) τ := fun τ hτ => by
      have h2 := (hd τ hτ).mul (((hasDerivAt_id τ).const_mul (σ * C⁻¹)).exp)
      refine h2.congr_deriv ?_
      simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun τ hτ => (h1 τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (h1 τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ => ?_
    rw [(h1 τ (interior_subset hτ)).deriv]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have h2 := h τ (interior_subset hτ)
    have h3 : |f τ| / C ≤ f' τ := by rwa [div_le_iff₀' hC]
    have h4 : -(|f τ| / C) ≤ σ * C⁻¹ * f τ := by
      rw [div_eq_inv_mul, neg_le_iff_add_nonneg]
      rcases hσ with rfl | rfl
      · have := mul_nonneg (inv_pos.2 hC).le (by linarith [neg_abs_le (f τ)] : 0 ≤ f τ + |f τ|)
        linarith
      · have := mul_nonneg (inv_pos.2 hC).le (by linarith [le_abs_self (f τ)] : 0 ≤ |f τ| - f τ)
        linarith
    linarith
  have h1 := key (-1) (.inr rfl) hτ (right_mem_Icc.2 hab) hτ.2
  have h2 := key 1 (.inl rfl) (left_mem_Icc.2 hab) hτ hτ.1
  have hle {r : ℝ} (hr : min (τ - a) (b - τ) ≤ r) {y : ℝ} (hy : |y| ≤ M) :
      |y| * Real.exp (-C⁻¹ * r) ≤ M * Real.exp (-C⁻¹ * min (τ - a) (b - τ)) := by
    refine mul_le_mul hy (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hM0
    exact mul_le_mul_of_nonpos_left hr (neg_nonpos.2 (inv_pos.2 hC).le)
  refine abs_le.2 ⟨?_, ?_⟩
  · have h3 := hle (min_le_left _ _) (hM a (left_mem_Icc.2 hab))
    have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(C⁻¹ * τ))).le
    simp only [mul_assoc, ← Real.exp_add] at h4
    rw [show 1 * (C⁻¹ * τ) + -(C⁻¹ * τ) = 0 by ring, Real.exp_zero, mul_one,
      show 1 * (C⁻¹ * a) + -(C⁻¹ * τ) = -C⁻¹ * (τ - a) by ring] at h4
    have h5 := mul_le_mul_of_nonneg_right (neg_abs_le (f a)) (Real.exp_pos (-C⁻¹ * (τ - a))).le
    linarith
  · have h3 := hle (min_le_right _ _) (hM b (right_mem_Icc.2 hab))
    have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (C⁻¹ * τ)).le
    simp only [mul_assoc, ← Real.exp_add] at h4
    rw [show -1 * (C⁻¹ * τ) + C⁻¹ * τ = 0 by ring, Real.exp_zero, mul_one,
      show -1 * (C⁻¹ * b) + C⁻¹ * τ = -C⁻¹ * (b - τ) by ring] at h4
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self (f b)) (Real.exp_pos (-C⁻¹ * (b - τ))).le
    linarith

/-- **The actions of the slices** come exponentially near to the action of the cylinder, with an
exponent that depends on the constants of the chord and of the structures only. -/
theorem exists_isNeckSetting {C ε c : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hc : 0 < c) :
    ∃ r > 0, ∀ (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (i : Chord L × Bool), IsFamily 𝒯 →
      IsLagrangianCone L → i.1.IsControlled C ε →
      (∀ T ∈ 𝒯, ∃ J, IsCylindrical J ∧ T ∈ cylindricalTargets J ∧ IsContactBound J R c) →
        IsNeckSetting 𝒯 L R i r := by
  obtain ⟨C', η, hC', hη, hiso⟩ := exists_abs_halfAction_sub_le hC hε hc
  have hC₁ : 0 < C' + 1 := by positivity
  refine ⟨(C' + 1)⁻¹, inv_pos.2 hC₁, fun 𝒯 L R i h hL hi h𝒯 => ⟨h, hL, ⟨C, ε, hε, hi.line_le⟩,
    ⟨c, hc, h𝒯⟩, inv_pos.2 hC₁, inv_le_one_of_one_le₀ (by linarith), fun T u x t t' hu θ hθ => ?_⟩⟩
  obtain ⟨B, hB⟩ := hu.hasRate_comp h hL hθ (Φ := Prod.fst) contDiff_fst.contDiffOn
    (fun _ _ _ => rfl) 1
  set ℓ := (chordCylinders L).action i
  refine ⟨(Real.pi * |B| + |ℓ|) * Real.exp ((C' + 1)⁻¹ * θ), ?_⟩
  filter_upwards [hB, hu.near η hη] with n hn hnear a ha
  have hπ := Real.pi_pos
  have hT := hu.mem n
  obtain ⟨J, hJ, hTJ, hJc⟩ := h𝒯 _ hT
  have hcurve := hu.isBoundedCurve n
  set U : ℂ → Phase := fun w => u n (x n + Complex.exp w)
  have hU : IsBoundedCurve (T n) L R endStrip {w | 0 < neckDepth (t n) (t' n) w} U :=
    hu.isBoundedCurve_strip h n
  have hdepth {τ : ℝ} (hτ : τ ∈ Icc (t n + θ) (t' n - θ)) {w : ℂ} (hw : w.re = τ) :
      θ ≤ neckDepth (t n) (t' n) w :=
    le_min (by rw [hw]; linarith [hτ.1]) (by rw [hw]; linarith [hτ.2])
  have key := abs_le_exp_of_abs_le_deriv (a := t n + θ) (b := t' n - θ)
    (M := Real.pi * |B| + |ℓ|) hC₁
    (f := fun τ => (T n).halfAction (u n) (x n) (Real.exp τ) - ℓ)
    (fun τ hτ => (h.hasDerivAt_halfAction hL hT hcurve
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).sub_const ℓ) (fun τ hτ => ?_) (fun τ hτ => ?_)
    (τ := a) ⟨by linarith [ha.trans (min_le_left _ _), Complex.ofReal_re a],
      by linarith [ha.trans (min_le_right _ _), Complex.ofReal_re a]⟩
  · refine key.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neckDepth, Complex.ofReal_re]
    congr 2
    have h1 : min (a - (t n + θ)) (t' n - θ - a) = min (a - t n) (t' n - a) - θ := by
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    rw [h1]
    ring
  · have h0 : t n < τ := by linarith [hτ.1]
    have h0' : τ < t' n := by linarith [hτ.2]
    obtain ⟨s, hs, hs'⟩ := hnear (τ - 1 / 2) (by linarith [hτ.1]) (by linarith [hτ.2])
    refine (hiso J L R hJ hJc hL i hi (T n) hTJ _ (u n) (x n) _ (Real.exp_pos τ) hcurve
      (fun z _ hz => ?_) ⟨s, hs, fun z hz h1 h2 => hs' z hz ?_ ?_⟩).trans ?_
    · rw [mem_ofPred_eq, hz, Real.exp_lt_exp, Real.exp_lt_exp]
      exact ⟨h0, h0'⟩
    · exact (Real.exp_le_exp.2 (by linarith)).trans h1
    · exact h2.trans (Real.exp_le_exp.2 (by linarith))
    · have h1 : ∫ φ in (0 : ℝ)..Real.pi, Real.exp τ ^ 2 * (T n).density upperHalf (u n)
          (x n + Real.exp τ * Complex.exp (φ * Complex.I)) =
            ∫ φ in (0 : ℝ)..Real.pi, (T n).density endStrip U (τ + φ * Complex.I) := by
        refine intervalIntegral.integral_congr fun φ hφ => ?_
        rw [uIcc_of_le hπ.le] at hφ
        rw [hcurve.density_slice h0 h0' hφ, Complex.exp_add, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_exp,
          Complex.norm_of_nonneg (Real.exp_pos τ).le]
      rw [h1]
      refine mul_le_mul_of_nonneg_right (by linarith) (intervalIntegral.integral_nonneg hπ.le
        fun φ hφ => h.density_nonneg hT hU.toIsCurve (slice_mem h0 h0' hφ))
  · have h0 : t n < τ := by linarith [hτ.1]
    have h0' : τ < t' n := by linarith [hτ.2]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [hcurve.halfAction_eq h0 h0', mul_comm]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (C := |B|)
      (f := fun φ => (T n).form (U (τ + φ * Complex.I))
        (fderivWithin ℝ U endStrip (τ + φ * Complex.I) Complex.I)) fun φ hφ => ?_
    · rwa [sub_zero, abs_of_pos hπ] at h1
    rw [uIoc_of_le hπ.le] at hφ
    have hw := slice_mem h0 h0' (Ioc_subset_Icc_self hφ)
    set w : ℂ := τ + φ * Complex.I
    have h2 : (fderivWithin ℝ U endStrip w Complex.I).1 =
        fderivWithin ℝ (fun w => (U w).1) endStrip w Complex.I := by
      have h3 : DifferentiableWithinAt ℝ U endStrip w := by
        have h4 := hU.contDiffOn.differentiableOn (by simp) w hw
        rwa [inter_comm, differentiableWithinAt_inter (hU.isOpen.mem_nhds hw.1)] at h4
      rw [h3.hasFDerivWithinAt.fst.fderivWithin (uniqueDiffOn_endStrip w hw.2)]
      rfl
    have h3 := hn w hw.2 (hdepth hτ (by simp [w]))
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one,
      norm_iteratedFDerivWithin_one _ (uniqueDiffOn_endStrip w hw.2)] at h3
    have h4 : ‖(U w).2‖ ≠ 0 := norm_ne_zero_iff.2 (hU.mapsTo hw)
    rw [Target.form, hTJ.2 (hU.mapsTo hw), h2, norm_mul, norm_inv, norm_norm,
      inv_mul_le_iff₀ ((norm_nonneg _).lt_of_ne' h4)]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Complex.norm_I, mul_one]
    exact h3.trans (le_abs_self B)

end KnotContact.Compactness
