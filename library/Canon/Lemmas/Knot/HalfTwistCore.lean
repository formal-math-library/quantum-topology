/-
The core of the band with half a twist carries its fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Knot.HalfTwistBand
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# The fundamental group of the band with half a twist

The band is a union of segments through its core, so shrinking the segments retracts it onto
the core.

## Main results

* `Knot.halfTwistCore`: the core as a closed curve in the band.
* `Knot.exists_zpow_eq_of_halfTwistCore`: every loop of the band is homotopic to a power of it.
-/

noncomputable section

namespace Knot

/-- The core of the band with half a twist, as a closed curve in the band. -/
def halfTwistCore : C(Circle, halfTwistBand) where
  toFun z := ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    convert unknotCurve_mem_halfTwistBand t using 1
    ext j
    fin_cases j <;> simp [unknotCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]⟩
  continuous_toFun := by fun_prop

/-- The core is the plane unit circle. -/
theorem halfTwistCore_exp (t : ℝ) :
    (halfTwistCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t := by
  ext j
  fin_cases j <;> simp [halfTwistCore, unknotCurve, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A point of the band has positive distance from the axis. -/
theorem axisDist_pos_of_mem_halfTwistBand {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTwistBand) :
    0 < axisDist p := Real.sqrt_pos.2 hp.1

/-- The distance from the axis is continuous on the band. -/
theorem continuous_axisDist_halfTwistBand :
    Continuous fun p : halfTwistBand => axisDist p.1 :=
  continuous_axisDist.comp continuous_subtype_val

/-- The angle around the axis, as a map of the band to the circle. -/
def halfTwistAngle : C(halfTwistBand, Circle) where
  toFun p := ⟨((axisDist p.1)⁻¹ * p.1 0 : ℝ) + ((axisDist p.1)⁻¹ * p.1 1 : ℝ) * Complex.I,
    mem_sphere_zero_iff_norm.2 (by
      have hr := axisDist_pos_of_mem_halfTwistBand p.2
      have h := axisDist_sq p.1
      have e : ((axisDist p.1)⁻¹ * p.1 0) ^ 2 + ((axisDist p.1)⁻¹ * p.1 1) ^ 2 = 1 := by
        field_simp
        linarith
      rw [Complex.norm_add_mul_I, e, Real.sqrt_one])⟩
  continuous_toFun := by
    have h := continuous_axisDist_halfTwistBand.inv₀
      fun p => (axisDist_pos_of_mem_halfTwistBand p.2).ne'
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (h.mul (by fun_prop))).add
      ((Complex.continuous_ofReal.comp (h.mul (by fun_prop))).mul continuous_const)

/-- The angle of the core is the parameter. -/
theorem halfTwistAngle_core (z : Circle) : halfTwistAngle (halfTwistCore z) = z := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := z.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith
  have hr : axisDist (halfTwistCore z).1 = 1 := by
    show Real.sqrt ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) = 1
    rw [h, Real.sqrt_one]
  ext1
  show (((axisDist _)⁻¹ * (z : ℂ).re : ℝ) : ℂ) + ((axisDist _)⁻¹ * (z : ℂ).im : ℝ) * Complex.I = _
  rw [hr, inv_one, one_mul, one_mul, Complex.re_add_im]

/-- The segment from a point of the band to the point of the core at its angle lies in the band. -/
theorem segment_core_mem (p : halfTwistBand) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1 - u) • p.1 + u • (halfTwistCore (halfTwistAngle p)).1 ∈ halfTwistBand := by
  obtain ⟨s, t, hs0, hs1, hp, -⟩ := exists_eq_halfTwistCurve p.2
  have hr : axisDist p.1 = 1 + s * Real.cos t := by
    rw [hp, axisDist_halfTwistCurve hs0 (by linarith), add_zero]
  have hpos : 0 < 1 + s * Real.cos t := hr ▸ axisDist_pos_of_mem_halfTwistBand p.2
  have e : (1 - u) • p.1 + u • (halfTwistCore (halfTwistAngle p)).1 =
      halfTwistCurve ((1 - u) * s) 0 t := by
    have h0' : p.1 0 = (1 + s * Real.cos t) * Real.cos (2 * t) := by
      rw [hp]; simp [halfTwistCurve]
    have h1' : p.1 1 = (1 + s * Real.cos t) * Real.sin (2 * t) := by
      rw [hp]; simp [halfTwistCurve]
    have h2' : p.1 2 = s * Real.sin t := by rw [hp]; simp [halfTwistCurve]
    have hv : ((halfTwistAngle p : Circle) : ℂ).re = Real.cos (2 * t) ∧
        ((halfTwistAngle p : Circle) : ℂ).im = Real.sin (2 * t) := by
      constructor
      · show (((_⁻¹ * p.1 0 : ℝ) : ℂ) + ((_⁻¹ * p.1 1 : ℝ) : ℂ) * Complex.I).re = _
        rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
          add_zero, hr, h0', inv_mul_cancel_left₀ hpos.ne']
      · show (((_⁻¹ * p.1 0 : ℝ) : ℂ) + ((_⁻¹ * p.1 1 : ℝ) : ℂ) * Complex.I).im = _
        rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
          zero_add, hr, h1', inv_mul_cancel_left₀ hpos.ne']
    ext j
    fin_cases j <;> simp [halfTwistCore, halfTwistCurve, hv, h0', h1', h2'] <;> ring
  rw [e]
  exact halfTwistCurve_mem (mul_nonneg (by linarith) hs0) (by nlinarith) t

/-- The band retracts by deformation onto its core. -/
def halfTwistRetraction : ContinuousMap.HomotopyEquiv halfTwistBand Circle where
  toFun := halfTwistAngle
  invFun := halfTwistCore
  left_inv := ⟨{
    toFun := fun q => ⟨(q.1 : ℝ) • q.2.1 +
        (1 - (q.1 : ℝ)) • (halfTwistCore (halfTwistAngle q.2)).1, by
      simpa using segment_core_mem q.2 (sub_nonneg.2 q.1.2.2) (by linarith [q.1.2.1])⟩
    continuous_toFun := by
      have h : Continuous fun q : unitInterval × halfTwistBand =>
          (halfTwistCore (halfTwistAngle q.2)).1 :=
        continuous_subtype_val.comp
          ((halfTwistCore.comp halfTwistAngle).continuous.comp continuous_snd)
      fun_prop
    map_zero_left := fun p => Subtype.ext (by simp)
    map_one_left := fun p => Subtype.ext (by simp) }⟩
  right_inv := by
    rw [show halfTwistAngle.comp halfTwistCore = ContinuousMap.id Circle from
      ContinuousMap.ext halfTwistAngle_core]

/-- Every element of the fundamental group of the band with half a twist is a power of each one
that represents the core. -/
theorem exists_zpow_eq_of_halfTwistCore {x₀ : halfTwistBand}
    {g₀ : FundamentalGroup halfTwistBand x₀}
    (h₀ : FundamentalGroup.RepresentsLoop g₀ halfTwistCore)
    (g : FundamentalGroup halfTwistBand x₀) : ∃ k : ℤ, g₀ ^ k = g := by
  set e := Circle.fundamentalGroupEquiv (halfTwistAngle x₀)
  have h1 : e (FundamentalGroup.map halfTwistAngle x₀ g₀) = Multiplicative.ofAdd 1 := by
    have h := (Circle.representsLoop_iff _ _).1 (h₀.map halfTwistAngle)
    rw [show halfTwistAngle.comp halfTwistCore = ContinuousMap.id Circle from
      ContinuousMap.ext halfTwistAngle_core, Circle.degree_id] at h
    exact h
  refine ⟨Multiplicative.toAdd (e (FundamentalGroup.map halfTwistAngle x₀ g)),
    (FundamentalGroup.map_bijective_of_homotopyEquiv halfTwistRetraction x₀).1 (e.injective ?_)⟩
  show e (FundamentalGroup.map halfTwistAngle x₀ (g₀ ^ _)) =
    e (FundamentalGroup.map halfTwistAngle x₀ g)
  rw [map_zpow, map_zpow, h1, ← Int.ofAdd_mul, one_mul, ofAdd_toAdd]

end Knot
