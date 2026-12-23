/-
The derivative of the profile of the caps and cups of a plat.
-/
import Canon.Lemmas.Kontsevich.Plat.CapProfile
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the cap profile

The profile `capProfile` of the caps of a plat, as a function of the distance `s` below the tip,
is differentiable for `s > 0`.  It is nondecreasing, constant from the distance `1` on, at least
`√s` up to the distance `1`, and its derivative is at most a constant times `s ^ (-1 / 2)`.
Hence its logarithmic derivative is at most a constant over `s`: the form of the chord between
the two legs of a cap has a simple pole at the tip, and the forms of the chords from a leg to
a standing strand have an inverse square root singularity.

## Main results

* `Kontsevich.Plat.monotone_capProfile`, `Kontsevich.Plat.hasDerivAt_capProfile`,
  `Kontsevich.Plat.deriv_capProfile_nonneg`, `Kontsevich.Plat.deriv_capProfile_of_one_le`.
* `Kontsevich.Plat.sqrt_le_capProfile`: the profile is at least the square root.
* `Kontsevich.Plat.exists_abs_deriv_capProfile_le`: the bounds for the derivative and for the
  logarithmic derivative.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Plat

/-- Up to `1` the denominator of the cap profile is at most `1`. -/
theorem capDenom_le_one {s : ℝ} (hs : s ≤ 1) : capDenom s ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (2 * s - 1)
  unfold capDenom
  nlinarith

/-- The profile at a non-negative distance is the quotient of the square roots of the distance
and of the denominator. -/
theorem capProfile_eq_sqrt_div {s : ℝ} (hs : 0 ≤ s) :
    capProfile s = Real.sqrt s / Real.sqrt (capDenom s) := by
  unfold capProfile capShape
  rw [Real.sq_sqrt hs]

/-- The profile vanishes above the tip. -/
theorem capProfile_of_nonpos {s : ℝ} (hs : s ≤ 0) : capProfile s = 0 := by
  unfold capProfile
  rw [Real.sqrt_eq_zero_of_nonpos hs, capShape_zero]

/-- Up to the distance `1` the quotient of the distance by the denominator does not decrease. -/
theorem mul_capDenom_le {s s' : ℝ} (h0 : 0 ≤ s) (hss' : s ≤ s') (h1 : s' ≤ 1) :
    s * capDenom s' ≤ s' * capDenom s := by
  have hT := Real.smoothTransition.monotone (show 2 * s - 1 ≤ 2 * s' - 1 by linarith)
  have hT1 := Real.smoothTransition.le_one (2 * s - 1)
  have hA := mul_nonneg (sub_nonneg.2 hss') (sub_nonneg.2 hT1)
  have hB := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 hT)
  unfold capDenom
  nlinarith

/-- The profile does not decrease with the distance from the tip. -/
theorem monotone_capProfile : Monotone capProfile := by
  intro s s' hss'
  rcases le_or_gt s 0 with hs | hs
  · rw [capProfile_of_nonpos hs]
    exact capProfile_nonneg s'
  rcases le_or_gt 1 s' with h1 | h1
  · rw [capProfile_of_one_le h1]
    exact capProfile_le_one s
  have hs' : 0 ≤ s' := hs.le.trans hss'
  show capProfile s ≤ capProfile s'
  rw [capProfile_eq_sqrt_div hs.le, capProfile_eq_sqrt_div hs', ← Real.sqrt_div hs.le,
    ← Real.sqrt_div hs']
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (capDenom_pos s) (capDenom_pos s')]
  exact mul_capDenom_le hs.le hss' h1.le

/-- Up to the distance `1` the profile is at least the square root of the distance. -/
theorem sqrt_le_capProfile {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Real.sqrt s ≤ capProfile s := by
  rw [capProfile_eq_sqrt_div h0, le_div_iff₀ (Real.sqrt_pos.2 (capDenom_pos s))]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg s)
    (Real.sqrt_le_one.2 (capDenom_le_one h1))

/-- The profile is differentiable below the tip. -/
theorem hasDerivAt_capProfile {s : ℝ} (hs : 0 < s) :
    HasDerivAt capProfile (deriv capProfile s) s :=
  ((contDiffOn_capProfile.differentiableOn (by simp)).differentiableAt
    (Ioi_mem_nhds hs)).hasDerivAt

/-- The derivative of the profile is non-negative. -/
theorem deriv_capProfile_nonneg (s : ℝ) : 0 ≤ deriv capProfile s :=
  monotone_capProfile.deriv_nonneg

/-- From the distance `1` on the derivative of the profile vanishes. -/
theorem deriv_capProfile_of_one_le {s : ℝ} (hs : 1 ≤ s) : deriv capProfile s = 0 := by
  have h1 : HasDerivWithinAt capProfile (deriv capProfile s) (Ici s) s :=
    (hasDerivAt_capProfile (by linarith)).hasDerivWithinAt
  have h2 : HasDerivWithinAt capProfile 0 (Ici s) s :=
    (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).congr
      (fun x hx => capProfile_of_one_le (hs.trans hx)) (capProfile_of_one_le hs)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h2

/-- **The singularity of the profile at the tip.**  The derivative of the profile at the distance
`s` below the tip is at most a constant times `s ^ (-1 / 2)`, and its quotient by the profile is
at most the constant over `s`. -/
theorem exists_abs_deriv_capProfile_le :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s, 0 < s → |deriv capProfile s| ≤ C * s ^ (-(1 / 2) : ℝ)) ∧
      ∀ s, 0 < s → |deriv capProfile s| / capProfile s ≤ C / s := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_capShape.continuous_deriv (by simp)).continuousOn (s := Icc (0 : ℝ) 1)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hmain : ∀ s, 0 < s → |deriv capProfile s| ≤ C * s ^ (-(1 / 2) : ℝ) := by
    intro s hs
    have hr : 0 ≤ C * s ^ (-(1 / 2) : ℝ) := mul_nonneg hC0 (Real.rpow_nonneg hs.le _)
    rcases le_or_gt 1 s with h1 | h1
    · rw [deriv_capProfile_of_one_le h1, abs_zero]
      exact hr
    · have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
      have hd : HasDerivAt capProfile (deriv capShape (Real.sqrt s) * (1 / (2 * Real.sqrt s)))
          s :=
        ((contDiff_capShape.differentiable (by simp)).differentiableAt.hasDerivAt).comp s
          (Real.hasDerivAt_sqrt hs.ne')
      have hb := hC (Real.sqrt s) ⟨hsq.le, Real.sqrt_le_one.2 h1.le⟩
      rw [Real.norm_eq_abs] at hb
      have hpow : s ^ (-(1 / 2) : ℝ) = (Real.sqrt s)⁻¹ := by
        rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
      rw [hd.deriv, abs_mul, hpow, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt s))]
      have h2 : 1 / (2 * Real.sqrt s) ≤ (Real.sqrt s)⁻¹ := by
        rw [one_div, mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hsq.le) (by norm_num)
      exact mul_le_mul hb h2 (by positivity) hC0
  refine ⟨C, hC0, hmain, fun s hs => ?_⟩
  rcases le_or_gt 1 s with h1 | h1
  · rw [deriv_capProfile_of_one_le h1, abs_zero, zero_div]
    exact div_nonneg hC0 hs.le
  · have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have hpow : s ^ (-(1 / 2) : ℝ) = (Real.sqrt s)⁻¹ := by
      rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    have h3 := hmain s hs
    rw [hpow] at h3
    calc |deriv capProfile s| / capProfile s ≤ C * (Real.sqrt s)⁻¹ / Real.sqrt s :=
          div_le_div₀ (mul_nonneg hC0 (inv_nonneg.2 hsq.le)) h3 hsq
            (sqrt_le_capProfile hs.le h1.le)
      _ = C / s := by
          rw [mul_div_assoc, inv_div_left, Real.mul_self_sqrt hs.le, div_eq_mul_inv]

end Plat

end Kontsevich

end
