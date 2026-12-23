/-
The radial diffeomorphism that halves the ball of radius one half.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Halving the inner ball

The map `x ↦ shrinkFactor ‖x‖ • x` of `ℝ⁴` is the scaling by `1/2` on the ball of radius `1/2`
and the identity outside the unit ball.

## Main definitions and results

* `Lasagna.shrinkFactor`, `Lasagna.shrinkRadius`, `Lasagna.radialShrink`: the map.
* `Lasagna.exists_diffeomorph_radialShrink`: it is a diffeomorphism that keeps the orientation,
  the unit ball and, with its differential, the unit sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna

/-- The factor of the radii. -/
def shrinkFactor (r : ℝ) : ℝ :=
  (1 + Real.smoothTransition (2 * r - 1)) / 2

/-- The new radius. -/
def shrinkRadius (r : ℝ) : ℝ :=
  shrinkFactor r * r

/-- The map of `ℝ⁴`. -/
def radialShrink (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  shrinkFactor ‖x‖ • x

theorem shrinkFactor_pos (r : ℝ) : 0 < shrinkFactor r := by
  have := Real.smoothTransition.nonneg (2 * r - 1)
  unfold shrinkFactor
  exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one this) zero_lt_two

theorem shrinkFactor_of_le {r : ℝ} (h : r ≤ 1 / 2) : shrinkFactor r = 1 / 2 := by
  rw [shrinkFactor, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem shrinkFactor_of_ge {r : ℝ} (h : 1 ≤ r) : shrinkFactor r = 1 := by
  rw [shrinkFactor, Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.2 ((add_le_add h h).trans_eq (two_mul _).symm))]
  norm_num

theorem contDiff_shrinkFactor : ContDiff ℝ ∞ shrinkFactor :=
  ((contDiff_const.add (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const 2)

theorem deriv_shrinkFactor_nonneg (r : ℝ) : 0 ≤ deriv shrinkFactor r := by
  refine Monotone.deriv_nonneg fun a b hab => ?_
  have := Real.smoothTransition.monotone (show 2 * a - 1 ≤ 2 * b - 1 from sub_le_sub
      (mul_le_mul_of_nonneg_left hab zero_le_two) (by norm_num))
  unfold shrinkFactor
  exact div_le_div_of_nonneg_right (add_le_add (by norm_num) this) zero_le_two

theorem contDiff_shrinkRadius : ContDiff ℝ ∞ shrinkRadius :=
  contDiff_shrinkFactor.mul contDiff_id

theorem deriv_shrinkRadius (r : ℝ) :
    deriv shrinkRadius r = deriv shrinkFactor r * r + shrinkFactor r := by
  have h := ((contDiff_shrinkFactor.differentiable (by simp) r).hasDerivAt.mul
    (hasDerivAt_id r)).deriv
  rw [mul_one] at h
  exact h

theorem deriv_shrinkRadius_pos {r : ℝ} (hr : 0 ≤ r) : 0 < deriv shrinkRadius r := by
  rw [deriv_shrinkRadius]
  linarith [mul_nonneg (deriv_shrinkFactor_nonneg r) hr, shrinkFactor_pos r]

theorem strictMonoOn_shrinkRadius : StrictMonoOn shrinkRadius (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_shrinkRadius.continuous.continuousOn
    fun r hr => deriv_shrinkRadius_pos (le_of_lt (by simpa using hr))

theorem shrinkRadius_half : shrinkRadius (1 / 2) = 1 / 4 := by
  rw [shrinkRadius, shrinkFactor_of_le le_rfl]
  norm_num

theorem shrinkRadius_one : shrinkRadius 1 = 1 := by
  rw [shrinkRadius, shrinkFactor_of_ge le_rfl, one_mul]

/-- Every radius in the shell of the new radii is taken. -/
theorem exists_shrinkRadius_eq {ρ : ℝ} (h : ρ ∈ Icc (1 / 4 : ℝ) 1) :
    ∃ r ∈ Icc (1 / 2 : ℝ) 1, shrinkRadius r = ρ := by
  have := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    contDiff_shrinkRadius.continuous.continuousOn
  rw [shrinkRadius_half, shrinkRadius_one] at this
  exact this h

theorem shrinkRadius_mem {r : ℝ} (h : r ∈ Icc (1 / 2 : ℝ) 1) :
    shrinkRadius r ∈ Icc (1 / 4 : ℝ) 1 := by
  have h0 : (0 : ℝ) ≤ r := by linarith [h.1]
  have h1 := strictMonoOn_shrinkRadius.monotoneOn (mem_Ici.2 (by norm_num)) h0 h.1
  have h2 := strictMonoOn_shrinkRadius.monotoneOn h0 (mem_Ici.2 zero_le_one) h.2
  rw [shrinkRadius_half] at h1
  rw [shrinkRadius_one] at h2
  exact ⟨h1, h2⟩

theorem norm_radialShrink (x : EuclideanSpace ℝ (Fin 4)) :
    ‖radialShrink x‖ = shrinkRadius ‖x‖ := by
  rw [radialShrink, norm_smul, Real.norm_of_nonneg (shrinkFactor_pos _).le, shrinkRadius]

theorem radialShrink_smul {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    radialShrink (r • x) = shrinkRadius r • x := by
  rw [radialShrink, norm_smul, hx, mul_one, Real.norm_of_nonneg hr, smul_smul, shrinkRadius]

theorem contDiff_radialShrink : ContDiff ℝ ∞ radialShrink := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine ((contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_id).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
      (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    rw [radialShrink, shrinkFactor_of_le (mem_closedBall_zero_iff.1 hy)]
    rfl
  · exact (contDiff_shrinkFactor.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id

/-- The differential away from the origin. -/
theorem fderiv_radialShrink {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ radialShrink x v =
      shrinkFactor ‖x‖ • v + (deriv shrinkFactor ‖x‖ * (inner ℝ x v / ‖x‖)) • x := by
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    ring
  have h := (((contDiff_shrinkFactor.differentiable (by simp) _).hasDerivAt.hasFDerivAt).comp x
    hn).smul (hasFDerivAt_id x)
  rw [show radialShrink = _ from rfl]
  erw [h.fderiv]
  simp [div_eq_inv_mul, mul_comm, mul_assoc, mul_left_comm]

/-- Orthogonally to the radius the differential is the scaling. -/
theorem fderiv_radialShrink_of_inner_eq_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : inner ℝ x v = (0 : ℝ)) :
    fderiv ℝ radialShrink x v = shrinkFactor ‖x‖ • v := by
  simp [fderiv_radialShrink hx, hv]

theorem injective_fderiv_radialShrink (x : EuclideanSpace ℝ (Fin 4)) :
    Injective (fderiv ℝ radialShrink x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have e : radialShrink =ᶠ[𝓝 0] fun y => (1 / 2 : ℝ) • y := by
      filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
        (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      rw [radialShrink, shrinkFactor_of_le (mem_closedBall_zero_iff.1 hy)]
    rw [e.fderiv_eq] at hv
    erw [((hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 4))).const_smul
      (1 / 2 : ℝ)).fderiv] at hv
    simpa using hv
  · rw [fderiv_radialShrink hx] at hv
    have h1 := congrArg (fun y => inner ℝ x y) hv
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at h1
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h2 : inner ℝ x v * (shrinkFactor ‖x‖ + deriv shrinkFactor ‖x‖ * ‖x‖) = 0 := by
      rw [← h1]
      field_simp
    have h3 : inner ℝ x v = (0 : ℝ) := (mul_eq_zero.1 h2).resolve_right
      (by linarith [mul_nonneg (deriv_shrinkFactor_nonneg ‖x‖) hx'.le,
        shrinkFactor_pos ‖x‖] : (0 : ℝ) < _).ne'
    rw [h3, zero_div, mul_zero, zero_smul, add_zero] at hv
    exact (smul_eq_zero.1 hv).resolve_left (shrinkFactor_pos _).ne'

theorem bijective_radialShrink : Bijective radialShrink := by
  constructor
  · intro x y h
    have hn := congrArg (‖·‖) h
    simp only [norm_radialShrink] at hn
    have e := strictMonoOn_shrinkRadius.injOn (norm_nonneg x) (norm_nonneg y) hn
    rw [radialShrink, radialShrink, e] at h
    exact smul_right_injective _ (shrinkFactor_pos _).ne' h
  · intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, smul_zero _⟩
    obtain ⟨r, hr, he⟩ : ∃ r ∈ Icc 0 (2 * ‖y‖), shrinkRadius r = ‖y‖ := by
      have h := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * ‖y‖ by positivity)
        contDiff_shrinkRadius.continuous.continuousOn
      refine h ⟨?_, ?_⟩
      · simp [shrinkRadius]
      · have := Real.smoothTransition.nonneg (2 * (2 * ‖y‖) - 1)
        unfold shrinkRadius shrinkFactor
        nlinarith [norm_nonneg y]
    refine ⟨r • ‖y‖⁻¹ • y, ?_⟩
    have h1 : ‖‖y‖⁻¹ • y‖ = 1 := norm_smul_inv_norm hy
    rw [radialShrink_smul hr.1 h1, he, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]

/-- **The diffeomorphism.** -/
theorem exists_diffeomorph_radialShrink :
    ∃ f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      ⇑f = radialShrink ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      f '' closedBall 0 1 = closedBall 0 1 ∧ f '' ball 0 1 = ball 0 1 ∧
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        f p = p ∧ fderiv ℝ f p = ContinuousLinearMap.id ℝ _ := by
  have hone : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ → radialShrink x = x := fun x hx => by
    rw [radialShrink, shrinkFactor_of_ge hx, one_smul]
  let e := (Equiv.ofBijective _ bijective_radialShrink)
  have hbij : ∀ x, Bijective (fderiv ℝ radialShrink x) := fun x =>
    ⟨injective_fderiv_radialShrink x,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ radialShrink x).toLinearMap)).1
        (injective_fderiv_radialShrink x)⟩
  have hinv : ContDiff ℝ ∞ e.symm := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (LinearEquiv.ofBijective (fderiv ℝ radialShrink x).toLinearMap
        (hbij x)).toContinuousLinearEquiv
    have hA : HasFDerivAt radialShrink (A : _ →L[ℝ] _) x :=
      ((contDiff_radialShrink.differentiable (by simp)) x).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => rfl)
    have hc := contDiff_radialShrink.contDiffAt (x := x)
    refine (hc.to_localInverse hA (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse] with z hz
    exact e.symm_apply_eq.2 hz.symm
  let f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) :=
    { e with
      contMDiff_toFun := contDiff_radialShrink.contMDiff
      contMDiff_invFun := hinv.contMDiff }
  have hn : ∀ x : EuclideanSpace ℝ (Fin 4), (‖f x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ (‖f x‖ < 1 ↔ ‖x‖ < 1) :=
    fun x => by
      show (‖radialShrink x‖ ≤ 1 ↔ _) ∧ (‖radialShrink x‖ < 1 ↔ _)
      rw [norm_radialShrink, ← shrinkRadius_one]
      constructor
      · rw [strictMonoOn_shrinkRadius.le_iff_le (norm_nonneg x) (mem_Ici.2 zero_le_one),
          shrinkRadius_one]
      · rw [strictMonoOn_shrinkRadius.lt_iff_lt (norm_nonneg x) (mem_Ici.2 zero_le_one),
          shrinkRadius_one]
  refine ⟨f, rfl, fun x => ?_, ?_, ?_, fun p => ⟨hone p (norm_eq_of_mem_sphere p).ge, ?_⟩⟩
  · refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (show mfderiv (𝓡 4) (𝓡 4) f x = fderiv ℝ radialShrink x from mfderiv_eq_fderiv) ?_
    have hdet : ∀ y, (fderiv ℝ radialShrink y).det ≠ 0 := fun y h0 =>
      (LinearEquiv.isUnit_det'
        (LinearEquiv.ofBijective (fderiv ℝ radialShrink y).toLinearMap (hbij y))).ne_zero h0
    have hpos : ∀ y, 0 < (fderiv ℝ radialShrink y).det := fun y => by
      by_contra hle
      have hc : Continuous fun y => (fderiv ℝ radialShrink y).det :=
        ContinuousLinearMap.continuous_det.comp (contDiff_radialShrink.continuous_fderiv (by simp))
      have h0 : (fderiv ℝ radialShrink (EuclideanSpace.single 0 2)).det = 1 := by
        have he : radialShrink =ᶠ[𝓝 (EuclideanSpace.single 0 2)] id := by
          filter_upwards [continuous_norm.continuousAt.eventually
            (lt_mem_nhds (show (1 : ℝ) < ‖EuclideanSpace.single (0 : Fin 4) (2 : ℝ)‖ by simp))]
            with z hz
          exact hone z hz.le
        rw [he.fderiv_eq, fderiv_id]
        simp [ContinuousLinearMap.det]
      obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ y)
        (mem_univ (EuclideanSpace.single 0 2)) hc.continuousOn
        ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩
      exact hdet z hz
    exact hpos x
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hn x).1.2 (mem_closedBall_zero_iff.1 hx))
    · exact fun hy => ⟨f.symm y, mem_closedBall_zero_iff.2 ((hn _).1.1 (by
        rw [f.apply_symm_apply]; exact mem_closedBall_zero_iff.1 hy)), f.apply_symm_apply y⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 ((hn x).2.2 (mem_ball_zero_iff.1 hx))
    · exact fun hy => ⟨f.symm y, mem_ball_zero_iff.2 ((hn _).2.1 (by
        rw [f.apply_symm_apply]; exact mem_ball_zero_iff.1 hy)), f.apply_symm_apply y⟩
  · have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere p
    have hd : deriv shrinkFactor 1 = 0 := by
      have hu := uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici
      rw [← (contDiff_shrinkFactor.differentiable (by simp) 1).derivWithin hu,
        derivWithin_congr (show EqOn shrinkFactor (fun _ => (1 : ℝ)) (Ici 1) from fun r hr =>
          shrinkFactor_of_ge hr) (shrinkFactor_of_ge le_rfl)]
      simp
    ext v : 1
    show fderiv ℝ radialShrink p v = v
    rw [fderiv_radialShrink (ne_zero_of_norm_ne_zero (by rw [hp]; norm_num)), hp, hd,
      shrinkFactor_of_ge le_rfl]
    simp

end Lasagna

end
