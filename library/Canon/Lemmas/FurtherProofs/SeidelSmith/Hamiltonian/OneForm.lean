/-
The exterior derivative of one-forms along maps, and Cartan's formula for families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral

/-!
# One-forms along maps

A one-form along a map `u` has values on the derivatives of `u`; its exterior derivative is given by
its own derivative.  A family of one-forms along a moving map changes by the differential of an
integral if their exterior derivative vanishes on the time direction.

## Main results

* `SeidelSmith.fderiv_oneForm_sub`
* `SeidelSmith.oneForm_sub_eq_fderiv_integral`
-/

open Function Set Topology
open scoped ContDiff

noncomputable section

namespace SeidelSmith

/-- **The exterior derivative of a one-form along a map.** -/
theorem fderiv_oneForm_sub {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {η : P → E →L[ℝ] ℝ} {u : P → E} {p : P}
    (hη : DifferentiableAt ℝ η p) (hu : ContDiffAt ℝ 2 u p) (v w : P) :
    fderiv ℝ (fun q => η q (fderiv ℝ u q w)) p v - fderiv ℝ (fun q => η q (fderiv ℝ u q v)) p w =
      fderiv ℝ η p v (fderiv ℝ u p w) - fderiv ℝ η p w (fderiv ℝ u p v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h : ∀ v w, fderiv ℝ (fun q => η q (fderiv ℝ u q w)) p v =
      η p (fderiv ℝ (fderiv ℝ u) p v w) + fderiv ℝ η p v (fderiv ℝ u p w) := fun v w => by
    have h1 : DifferentiableAt ℝ (fun q => fderiv ℝ u q w) p :=
      hd.clm_apply (differentiableAt_const w)
    rw [fderiv_clm_apply hη h1, fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [h, h, (hu.isSymmSndFDerivAt (by simp)).eq v w]
  ring

/-- **Cartan's formula for families of one-forms.**  If the exterior derivative of a one-form along
a moving map vanishes on the time direction and the vector `w`, then its value on the derivative
along `w` changes by the derivative along `w` of an integral. -/
theorem oneForm_sub_eq_fderiv_integral {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {η : P × ℝ → E →L[ℝ] ℝ} {u : P × ℝ → E} {p w : P}
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ η (p, t))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ u (p, t))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ η (p, t) (0, 1) (fderiv ℝ u (p, t) (w, 0)) =
      fderiv ℝ η (p, t) (w, 0) (fderiv ℝ u (p, t) (0, 1))) :
    η (p, 1) (fderiv ℝ u (p, 1) (w, 0)) - η (p, 0) (fderiv ℝ u (p, 0) (w, 0)) =
      fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, η (q, t) (fderiv ℝ u (q, t) (0, 1))) p w := by
  have hg : ∀ v, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun q => η q (fderiv ℝ u q v)) (p, t) :=
    fun v t ht => (hη t ht).clm_apply
      (((hu t ht).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have hpath : ∀ t, HasDerivAt (fun s : ℝ => (p, s)) ((0 : P), (1 : ℝ)) t := fun t =>
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  rw [FurtherTheory.Faithful.fderiv_integral (f := fun q => η q (fderiv ℝ u q (0, 1)))
    fun t ht => (hg (0, 1) t ht).of_le (by simp)]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
    η (p, t) (fderiv ℝ u (p, t) (w, 0))) (fun t ht => ?_) ?_).symm
  · rw [uIcc_of_le zero_le_one] at ht
    refine (((hg (w, 0) t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hpath t)).congr_deriv ?_
    have h1 := fderiv_oneForm_sub ((hη t ht).differentiableAt (by simp))
      ((hu t ht).of_le (WithTop.coe_le_coe.2 le_top)) (0, 1) (w, 0)
    rw [h t ht, sub_self] at h1
    exact sub_eq_zero.1 h1
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
    exact (((hg (0, 1) t ht).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hpath t).continuousAt |>.clm_apply continuousAt_const).continuousWithinAt

end SeidelSmith
