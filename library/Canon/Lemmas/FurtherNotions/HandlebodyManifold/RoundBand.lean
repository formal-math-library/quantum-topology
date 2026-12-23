/-
Bands of concentric circles in the plane.
-/
import Canon.Lemmas.Skein.PlanarAnnuli

/-!
# Bands of concentric circles

The circles with one centre whose radii are given by an increasing function form an embedded band in
the plane.

## Main definitions and results

* `FurtherNotions.RelativeHandlebody.roundBand`: the band.
* `FurtherNotions.RelativeHandlebody.injective_fderiv_roundBand`,
  `FurtherNotions.RelativeHandlebody.eq_of_roundBand_eq`: it is embedded.
-/

open Function Skein.CircleBand Skein.PlanarAnnuli
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The band of circles with the centre `c` and the radii `r t`. -/
def roundBand (c : ℂ) (r : ℝ → ℝ) (x : ℝ × ℝ) : ℂ :=
  annulusBand c (-1) 1 (x.1, r x.2)

/-- The band consists of the circles with centre `c` and radii `r t`. -/
theorem roundBand_apply (c : ℂ) (r : ℝ → ℝ) (s t : ℝ) :
    roundBand c r (s, t) = c + r t * curve s := by
  simp [roundBand, annulusBand, radius]

/-- The points of the band in terms of the exponential. -/
theorem roundBand_eq_add_mul_exp (c : ℂ) (r : ℝ → ℝ) (s t : ℝ) :
    roundBand c r (s, t) = c + r t * Circle.exp (2 * Real.pi * s) := by
  rw [roundBand_apply, Circle.coe_exp, curve]
  push_cast
  rfl

variable {r : ℝ → ℝ}

/-- The band is smooth if the radius is. -/
theorem contDiff_roundBand (c : ℂ) (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (roundBand c r) :=
  (contDiff_annulusBand _ _ _).comp (contDiff_fst.prodMk (hr.comp contDiff_snd))

/-- The circles of the band are closed. -/
theorem roundBand_add_one (c : ℂ) (r : ℝ → ℝ) (s t : ℝ) :
    roundBand c r (s + 1, t) = roundBand c r (s, t) := by
  rw [roundBand_apply, roundBand_apply, periodic_curve]

/-- The distance of a point of the band from the centre is the absolute value of the radius. -/
theorem norm_roundBand_sub (c : ℂ) (r : ℝ → ℝ) (s t : ℝ) :
    ‖roundBand c r (s, t) - c‖ = |r t| := by
  rw [roundBand_apply, add_sub_cancel_left, norm_mul, norm_curve, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- The band is an immersion where the radius and its derivative do not vanish. -/
theorem injective_fderiv_roundBand (c : ℂ) (hr : ContDiff ℝ ∞ r) {x : ℝ × ℝ} (h0 : r x.2 ≠ 0)
    (hd : deriv r x.2 ≠ 0) : Injective (fderiv ℝ (roundBand c r) x) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => (x.1, r x.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv r x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    hasFDerivAt_fst.prodMk ((hr.differentiable (by simp) x.2).hasDerivAt.comp_hasFDerivAt x
      hasFDerivAt_snd)
  have h2 := ((contDiff_annulusBand c (-1) 1).differentiable (by simp) (x.1, r x.2)).hasFDerivAt
  rw [show fderiv ℝ (roundBand c r) x = _ from (h2.comp x h1).fderiv]
  refine (injective_fderiv_annulusBand c (by norm_num) (by simpa [radius])).comp fun v w e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact Prod.ext e1 (mul_left_cancel₀ hd e2)

/-- Two parameters of the band give the same point only if the places agree and the angles differ by
an integer. -/
theorem eq_of_roundBand_eq {c : ℂ} (hr : Injective r) (h0 : ∀ t, 0 < r t) {s t s' t' : ℝ}
    (h : roundBand c r (s, t) = roundBand c r (s', t')) : t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 := congrArg (fun z => ‖z - c‖) h
  simp only [norm_roundBand_sub, abs_of_pos (h0 _)] at h1
  obtain rfl := hr h1
  rw [roundBand_apply, roundBand_apply] at h
  exact ⟨rfl, curve_eq_imp (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h0 t).ne')
    (add_left_cancel h))⟩

end FurtherNotions.RelativeHandlebody

end
