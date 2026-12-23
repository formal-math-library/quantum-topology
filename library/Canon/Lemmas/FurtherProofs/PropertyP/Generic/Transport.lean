/-
Transport along a path of an imaginary quaternion-valued function, with the estimates of its
variation.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport and its variation

For a continuous function `b` on the line with values in the imaginary quaternions, `transport b`
is the solution of `u' = -b u` with `u 0 = 1`.  Its values are unit quaternions.  The transport of
a sum is a product, with the second function dressed by the first transport, so that all estimates
follow from those at `b = 0`.  They bound the variation of the transport over the unit interval by
the integral of the norm of the variation of `b`.

## Main definitions

* `FurtherProofs.PropertyP.transport b`, `FurtherProofs.PropertyP.dressed b a`,
  `FurtherProofs.PropertyP.transportDeriv b a`: the transport, the function `u⁻¹ a u`, the
  derivative of the transport at the time one.

## Main results

* `FurtherProofs.PropertyP.transport_add`: the transport of a sum.
* `FurtherProofs.PropertyP.norm_transport_add_sub_le`,
  `FurtherProofs.PropertyP.norm_transportDeriv_add_sub_le`: the estimates.
-/

open scoped Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- A continuous function on the line with values in the imaginary quaternions. -/
structure IsImaginaryPath (b : ℝ → ℍ[ℝ]) : Prop where
  continuous : Continuous b
  re (s : ℝ) : (b s).re = 0

/-- The solution of `u' = -b u` with `u 0 = 1`. -/
def transport (b : ℝ → ℍ[ℝ]) : ℝ → ℍ[ℝ] := by
  classical
  exact if h : Continuous b then (LinearEquationLine.exists_solution h.neg).choose else 1

variable {a b c : ℝ → ℍ[ℝ]}

theorem transport_zero (hb : Continuous b) : transport b 0 = 1 := by
  rw [transport, dif_pos hb]
  exact (LinearEquationLine.exists_solution hb.neg).choose_spec.1

theorem hasDerivAt_transport (hb : Continuous b) (s : ℝ) :
    HasDerivAt (transport b) (-(b s * transport b s)) s := by
  rw [transport, dif_pos hb, ← neg_mul]
  exact (LinearEquationLine.exists_solution hb.neg).choose_spec.2 s

theorem continuous_transport (hb : Continuous b) : Continuous (transport b) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_transport hb s).continuousAt

namespace IsImaginaryPath

theorem zero : IsImaginaryPath 0 := ⟨continuous_const, fun _ => rfl⟩

theorem add (ha : IsImaginaryPath a) (hb : IsImaginaryPath b) : IsImaginaryPath (a + b) :=
  ⟨ha.continuous.add hb.continuous, fun s => by simp [ha.re, hb.re]⟩

theorem norm_transport (hb : IsImaginaryPath b) (s : ℝ) : ‖transport b s‖ = 1 := by
  have h : ∀ s, HasDerivAt (fun r => ⟪transport b r, transport b r⟫) 0 s := fun s => by
    refine ((hasDerivAt_transport hb.continuous s).inner ℝ
      (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    simp [Quaternion.inner_def, hb.re s]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s 0
  simp only [transport_zero hb.continuous, real_inner_self_eq_norm_sq, norm_one] at hc
  nlinarith [norm_nonneg (transport b s)]

theorem star_mul_transport (hb : IsImaginaryPath b) (s : ℝ) :
    star (transport b s) * transport b s = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hb.norm_transport]
  simp

theorem transport_mul_star (hb : IsImaginaryPath b) (s : ℝ) :
    transport b s * star (transport b s) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hb.norm_transport]
  simp

theorem hasDerivAt_star_transport (hb : IsImaginaryPath b) (s : ℝ) :
    HasDerivAt (fun r => star (transport b r)) (star (transport b s) * b s) s := by
  refine (conjugation.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
  show star (-(b s * transport b s)) = _
  have hs : star (b s) = -b s := Quaternion.star_eq_neg.2 (hb.re s)
  rw [star_neg, star_mul, hs, mul_neg, neg_neg]

/-- A solution of `u' = -b u` is a multiple of the transport. -/
theorem eq_transport_mul (hb : IsImaginaryPath b) {u : ℝ → ℍ[ℝ]}
    (hu : ∀ s, HasDerivAt u (-(b s * u s)) s) (s : ℝ) : u s = transport b s * u 0 := by
  have h : ∀ s, HasDerivAt (fun r => star (transport b r) * u r) 0 s := fun s => by
    refine ((hb.hasDerivAt_star_transport s).mul (hu s)).congr_deriv ?_
    noncomm_ring
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s 0
  simp only [transport_zero hb.continuous, star_one, one_mul] at hc
  rw [← hc, ← mul_assoc, hb.transport_mul_star, one_mul]

end IsImaginaryPath

/-- The function `u⁻¹ a u`, for the transport `u` of `b`. -/
def dressed (b a : ℝ → ℍ[ℝ]) (s : ℝ) : ℍ[ℝ] :=
  star (transport b s) * a s * transport b s

/-- The integral of the norm over the unit interval. -/
def pathSize (a : ℝ → ℍ[ℝ]) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖a s‖

theorem pathSize_nonneg (a : ℝ → ℍ[ℝ]) : 0 ≤ pathSize a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem norm_integral_le_pathSize (ha : Continuous a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..s, ‖a r‖ ≤ pathSize a :=
  intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (ae_of_all _ fun _ => norm_nonneg _)
    (ha.norm.intervalIntegrable _ _)

namespace IsImaginaryPath

theorem dress (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) :
    IsImaginaryPath (dressed b a) := by
  refine ⟨((conjugation.continuous.comp (continuous_transport hb.continuous)).mul
    ha.continuous).mul (continuous_transport hb.continuous), fun s => ?_⟩
  have h : ∀ p q : ℍ[ℝ], (p * q).re = (q * p).re := fun p q => by simp; ring
  rw [dressed, h, ← mul_assoc, hb.transport_mul_star, one_mul, ha.re]

theorem norm_dressed (hb : IsImaginaryPath b) (a : ℝ → ℍ[ℝ]) (s : ℝ) :
    ‖dressed b a s‖ = ‖a s‖ := by
  rw [dressed, norm_mul, norm_mul, Quaternion.norm_star, hb.norm_transport, one_mul,
    mul_one]

theorem pathSize_dressed (hb : IsImaginaryPath b) (a : ℝ → ℍ[ℝ]) :
    pathSize (dressed b a) = pathSize a :=
  intervalIntegral.integral_congr fun s _ => hb.norm_dressed a s

/-- **The transport of a sum.** -/
theorem transport_add (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) (s : ℝ) :
    transport (b + a) s = transport b s * transport (dressed b a) s := by
  have hd := (hb.dress ha).continuous
  have h := (hb.add ha).eq_transport_mul
    (u := fun r => transport b r * transport (dressed b a) r) (fun r => by
      refine ((hasDerivAt_transport hb.continuous r).mul
        (hasDerivAt_transport hd r)).congr_deriv ?_
      have h1 : transport b r * (dressed b a r * transport (dressed b a) r) =
          a r * (transport b r * transport (dressed b a) r) := by
        rw [dressed, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb.transport_mul_star,
          one_mul, mul_assoc]
      rw [mul_neg, h1, Pi.add_apply]
      noncomm_ring) s
  simp only [transport_zero hb.continuous, transport_zero hd, mul_one] at h
  exact h.symm

variable {s : ℝ}

/-- The transport is close to one. -/
theorem norm_transport_sub_one_le (ha : IsImaginaryPath a) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖transport a s - 1‖ ≤ pathSize a := by
  have hc : Continuous fun r => -(a r * transport a r) :=
    (ha.continuous.mul (continuous_transport ha.continuous)).neg
  rw [← transport_zero ha.continuous, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_transport ha.continuous r) (hc.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  simp only [norm_neg, norm_mul, ha.norm_transport, mul_one]
  exact norm_integral_le_pathSize ha.continuous hs

/-- The transport is one minus the integral, up to a quadratic error. -/
theorem norm_transport_sub_one_add_le (ha : IsImaginaryPath a) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖transport a s - 1 + ∫ r in (0 : ℝ)..s, a r‖ ≤ pathSize a ^ 2 := by
  have hT := continuous_transport ha.continuous
  have hc : Continuous fun r => -(a r * transport a r) := (ha.continuous.mul hT).neg
  have h1 : transport a s - 1 + ∫ r in (0 : ℝ)..s, a r =
      ∫ r in (0 : ℝ)..s, -(a r * (transport a r - 1)) := by
    rw [← transport_zero ha.continuous, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_transport ha.continuous r) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (ha.continuous.intervalIntegrable _ _), transport_zero ha.continuous]
    refine intervalIntegral.integral_congr fun r _ => ?_
    noncomm_ring
  rw [h1]
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  have h2 : ∫ r in (0 : ℝ)..s, ‖-(a r * (transport a r - 1))‖ ≤
      ∫ r in (0 : ℝ)..s, ‖a r‖ * pathSize a := by
    refine intervalIntegral.integral_mono_on hs.1
      ((ha.continuous.mul (hT.sub continuous_const)).neg.norm.intervalIntegrable _ _)
      ((ha.continuous.norm.mul continuous_const).intervalIntegrable _ _) fun r hr => ?_
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (ha.norm_transport_sub_one_le ⟨hr.1, hr.2.trans hs.2⟩) (norm_nonneg _)
  refine h2.trans ?_
  rw [intervalIntegral.integral_mul_const, sq]
  exact mul_le_mul_of_nonneg_right (norm_integral_le_pathSize ha.continuous hs)
    (pathSize_nonneg a)

end IsImaginaryPath

/-- The derivative at `b`, in the direction `a`, of the transport at the time one. -/
def transportDeriv (b a : ℝ → ℍ[ℝ]) : ℍ[ℝ] :=
  -(transport b 1 * ∫ s in (0 : ℝ)..1, dressed b a s)

theorem pathSize_le_of_norm_le {f g : ℝ → ℍ[ℝ]} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C * ‖g s‖) : pathSize f ≤ C * pathSize g := by
  rw [pathSize, pathSize, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (hf.norm.intervalIntegrable _ _)
    ((continuous_const.mul hg.norm).intervalIntegrable _ _) h

theorem norm_integral_le_of_norm_le {f g : ℝ → ℍ[ℝ]} {C : ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C * ‖g s‖) :
    ‖∫ s in (0 : ℝ)..1, f s‖ ≤ C * pathSize g :=
  (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (pathSize_le_of_norm_le hf hg h)

namespace IsImaginaryPath

theorem norm_integral_dressed_le (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖∫ r in (0 : ℝ)..s, dressed b a r‖ ≤ pathSize a :=
  (intervalIntegral.norm_integral_le_integral_norm hs.1).trans <| by
    rw [← hb.pathSize_dressed a]
    exact norm_integral_le_pathSize (hb.dress ha).continuous hs

theorem norm_transportDeriv_le (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) :
    ‖transportDeriv b a‖ ≤ pathSize a := by
  rw [transportDeriv, norm_neg, norm_mul, hb.norm_transport, one_mul]
  exact hb.norm_integral_dressed_le ha ⟨zero_le_one, le_rfl⟩

/-- **The first estimate.** -/
theorem norm_transport_add_sub_le (hb : IsImaginaryPath b) (ha : IsImaginaryPath a) :
    ‖transport (b + a) 1 - transport b 1 - transportDeriv b a‖ ≤ pathSize a ^ 2 := by
  have h1 : transport (b + a) 1 - transport b 1 - transportDeriv b a =
      transport b 1 * (transport (dressed b a) 1 - 1 +
        ∫ s in (0 : ℝ)..1, dressed b a s) := by
    rw [hb.transport_add ha, transportDeriv]
    noncomm_ring
  rw [h1, norm_mul, hb.norm_transport, one_mul, ← hb.pathSize_dressed a]
  exact (hb.dress ha).norm_transport_sub_one_add_le ⟨zero_le_one, le_rfl⟩

/-- Dressing by a sum. -/
theorem dressed_add_left (hb : IsImaginaryPath b) (hc : IsImaginaryPath c) (a : ℝ → ℍ[ℝ]) (s : ℝ) :
    dressed (b + c) a s =
      dressed (dressed b c) (dressed b a) s := by
  simp only [dressed, hb.transport_add hc, star_mul, mul_assoc]

end IsImaginaryPath

/-- A dressed function is close to the function. -/
theorem IsImaginaryPath.norm_dressed_sub_le (hb : IsImaginaryPath b) (a : ℝ → ℍ[ℝ]) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ‖dressed b a s - a s‖ ≤ 2 * pathSize b * ‖a s‖ := by
  have h1 := hb.norm_transport_sub_one_le hs
  have h2 : ‖star (transport b s) - 1‖ ≤ pathSize b := by
    rw [← star_one, ← star_sub, Quaternion.norm_star]
    exact h1
  have h3 : dressed b a s - a s =
      (star (transport b s) - 1) * a s * transport b s + a s * (transport b s - 1) := by
    rw [dressed]
    noncomm_ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hb.norm_transport, mul_one]
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (a s)),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (a s))]

/-- **The derivative is Lipschitz.** -/
theorem IsImaginaryPath.norm_transportDeriv_add_sub_le (hb : IsImaginaryPath b)
    (hc : IsImaginaryPath c) (ha : IsImaginaryPath a) :
    ‖transportDeriv (b + c) a - transportDeriv b a‖ ≤ 3 * pathSize c * pathSize a := by
  have hcd := hb.dress hc
  have had := hb.dress ha
  have h1 : ‖∫ s in (0 : ℝ)..1, (dressed (dressed b c) (dressed b a) s - dressed b a s)‖ ≤
      2 * pathSize c * pathSize a := by
    rw [← hb.pathSize_dressed a, ← hb.pathSize_dressed c]
    exact norm_integral_le_of_norm_le ((hcd.dress had).continuous.sub had.continuous)
      had.continuous fun s hs => hcd.norm_dressed_sub_le _ hs
  rw [intervalIntegral.integral_sub ((hcd.dress had).continuous.intervalIntegrable _ _)
    (had.continuous.intervalIntegrable _ _)] at h1
  have h2 := hcd.norm_transport_sub_one_le (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [hb.pathSize_dressed] at h2
  have h3 : transportDeriv (b + c) a - transportDeriv b a = -(transport b 1 *
      ((transport (dressed b c) 1 - 1) * (∫ s in (0 : ℝ)..1, dressed b a s) +
        transport (dressed b c) 1 * ((∫ s in (0 : ℝ)..1, dressed (dressed b c) (dressed b a) s) -
          ∫ s in (0 : ℝ)..1, dressed b a s))) := by
    simp only [transportDeriv, hb.transport_add hc, hb.dressed_add_left hc]
    noncomm_ring
  rw [h3, norm_neg, norm_mul, hb.norm_transport, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hcd.norm_transport, one_mul]
  have h4 := hb.norm_integral_dressed_le ha (s := 1) ⟨zero_le_one, le_rfl⟩
  nlinarith [mul_le_mul h2 h4 (norm_nonneg _) (pathSize_nonneg c)]

end FurtherProofs.PropertyP
