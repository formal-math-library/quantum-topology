/-
The integral of a derivative with an increasing weight.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of a derivative with an increasing weight

Let `ρ` be an increasing function which is constant after the time `1`, and let `Q` be a function
which is not negative and vanishes at the end.  Then the integral of `-ρ Q'` is bounded by the
values of `Q` before the time `1`.

## Main results

* `FurtherProofs.PropertyP.neg_integral_mul_le`: the bound, if the derivative of `Q` is bounded by
  `Q` and another function.
-/

open MeasureTheory Set

namespace FurtherProofs.PropertyP

/-- Differences of a function are bounded by the integral of a majorant of its derivative. -/
theorem sub_le_integral_of_hasDerivAt {Q β η : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hQ : ∀ t ∈ Icc a b, HasDerivAt Q (β t) t) (hβ : ∀ t ∈ Icc a b, |β t| ≤ η t)
    (hβi : IntervalIntegrable β volume a b) (hηi : IntervalIntegrable η volume a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : Q t - Q s ≤ ∫ r in a..b, η r := by
  have hst : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hQ r (hst hr))
    (hβi.mono_set (by rwa [uIcc_of_le hab]))
  have h2 : uIoc s t ⊆ Ioc a b := fun r hr => ⟨(le_min hs.1 ht.1).trans_lt hr.1,
    hr.2.trans (max_le hs.2 ht.2)⟩
  have h3 : IntegrableOn η (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hηi
  have h4 : IntegrableOn β (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hβi
  rw [← h1, intervalIntegral.integral_of_le hab]
  refine (Real.le_norm_self _).trans
    (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_)
  refine (setIntegral_mono_set h4.norm (ae_of_all _ fun _ => norm_nonneg _)
    h2.eventuallyLE).trans ?_
  exact setIntegral_mono_on h4.norm h3 measurableSet_Ioc fun r hr => hβ r (Ioc_subset_Icc_self hr)

/-- **The integral of a derivative** with an increasing weight. -/
theorem neg_integral_mul_le {Q β σ ε ρ : ℝ → ℝ} {a T C : ℝ} (ha : a ≤ 1 / 2) (hT : 1 ≤ T)
    (hQ : ∀ t ∈ Icc a T, HasDerivAt Q (2 * β t) t) (hQ0 : ∀ t ∈ Icc a T, 0 ≤ Q t) (hQT : Q T = 0)
    (hβ : ∀ t ∈ Icc a T, |2 * β t| ≤ σ t + ε t) (hσ : ∀ t ∈ Icc a T, 2 * σ t ≤ C * Q t)
    (hβi : IntervalIntegrable β volume a T) (hσi : IntervalIntegrable σ volume a T)
    (hεi : IntervalIntegrable ε volume a T) (hρ : ContDiff ℝ 1 ρ) (hρm : Monotone ρ)
    (hρa : ρ a = 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    -∫ t in a..T, ρ t * β t ≤ (1 + C / 4) * (∫ t in a..1, Q t) + (∫ t in a..1, ε t) / 2 := by
  have ha1 : a ≤ 1 := ha.trans (by norm_num)
  have haT : a ≤ T := ha1.trans hT
  have hsub : Icc a 1 ⊆ Icc a T := Icc_subset_Icc_right hT
  have hsub' : uIcc a 1 ⊆ uIcc a T := by rwa [uIcc_of_le ha1, uIcc_of_le haT]
  have hQc : ContinuousOn Q (Icc a T) := fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hQi : IntervalIntegrable Q volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ha1]
    exact hQc.mono hsub
  have hρc : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hi : IntervalIntegrable (fun t => deriv ρ t * Q t) volume a T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haT]
    exact hρc.continuousOn.mul hQc
  -- integration by parts
  have h1 : -∫ t in a..T, ρ t * β t = (∫ t in a..T, deriv ρ t * Q t) / 2 := by
    have hi' : IntervalIntegrable (fun t => ρ t * β t) volume a T :=
      hβi.continuousOn_mul hρ.continuous.continuousOn
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := T)
      (f := fun t => ρ t * Q t) (f' := fun t => deriv ρ t * Q t + 2 * (ρ t * β t)) (fun t ht => by
        rw [uIcc_of_le haT] at ht
        refine ((hρ.differentiable one_ne_zero t).hasDerivAt.mul (hQ t ht)).congr_deriv ?_
        ring) (hi.add (hi'.const_mul 2))
    rw [intervalIntegral.integral_add hi (hi'.const_mul 2), intervalIntegral.integral_const_mul,
      hQT, hρa] at h
    linarith
  -- the function `ρ` is constant after the time `1`
  have h2 : ∫ t in a..T, deriv ρ t * Q t = ∫ t in a..1, deriv ρ t * Q t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hsub')
      (hi.mono_set (by
        rw [uIcc_of_le hT, uIcc_of_le haT]
        exact Icc_subset_Icc_left ha1)), add_eq_left]
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hT] at ht
    have h : ρ =ᶠ[nhds t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht.1] with s hs using hρ1 s hs.le
    rw [h.deriv_eq, deriv_const, zero_mul]
  -- the values before the time `1`
  set q := ∫ t in a..1, Q t with hq
  set W := ∫ t in a..1, (σ t + ε t) with hW
  have hq0 : 0 ≤ q := intervalIntegral.integral_nonneg ha1 fun t ht => hQ0 t (hsub ht)
  have h3 : ∀ t ∈ Icc a 1, Q t ≤ 2 * q + W := fun t ht => by
    have h4 : ∀ s ∈ Icc a 1, Q t ≤ Q s + W := fun s hs => by
      have h5 := sub_le_integral_of_hasDerivAt ha1 (fun r hr => hQ r (hsub hr))
        (fun r hr => hβ r (hsub hr)) ((hβi.mono_set hsub').const_mul 2)
        ((hσi.mono_set hsub').add (hεi.mono_set hsub')) hs ht
      linarith
    have h5 := intervalIntegral.integral_mono_on ha1 (intervalIntegrable_const (μ := volume)
      (c := Q t)) (hQi.add (intervalIntegrable_const (c := W))) h4
    rw [intervalIntegral.integral_add hQi intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, ← hq] at h5
    have h6 : (1 - a) * (Q t - W) ≤ q := by linarith
    rcases le_or_gt (Q t - W) 0 with h7 | h7
    · linarith
    · nlinarith
  have h4 : ∫ t in a..1, deriv ρ t * Q t ≤ 2 * q + W := by
    have h5 := intervalIntegral.integral_mono_on ha1 (hi.mono_set hsub')
      ((hρc.intervalIntegrable a 1).mul_const (2 * q + W)) fun t ht =>
        mul_le_mul_of_nonneg_left (h3 t ht) hρm.deriv_nonneg
    rwa [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hρ.differentiable one_ne_zero t) (hρc.intervalIntegrable _ _), hρ1 1 le_rfl, hρa,
      sub_zero, one_mul] at h5
  have h5 : 2 * ∫ t in a..1, σ t ≤ C * q := by
    rw [hq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha1 ((hσi.mono_set hsub').const_mul 2)
      (hQi.const_mul C) fun t ht => hσ t (hsub ht)
  rw [hW, intervalIntegral.integral_add (hσi.mono_set hsub') (hεi.mono_set hsub')] at h4
  rw [h1, h2]
  linarith

end FurtherProofs.PropertyP
