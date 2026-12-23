/-
The closed curves where the surface of the torus part meets the fibres of the angle.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Duals
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# The curves on the surface of the torus part

The surface dual to the angle in the closed manifold of a knot is a torus in the torus part.  It
meets every fibre of the angle in one closed curve, on which the function of the second coordinate
has degree one.

## Main definitions and results

* `FurtherProofs.PropertyP.waistCurve`
* `FurtherProofs.PropertyP.hasDegree_waistCurve`
-/

noncomputable section

open Set Function Topology
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- The number whose direction is the value of the collapsed coordinate is nowhere opposite to the
coordinate. -/
theorem waistVector_mul_conj_mem_slitPlane (z : Circle) :
    waistVector z * conj (z : ℂ) ∈ Complex.slitPlane := by
  have hz := circle_re_sq_add z
  set s := Real.smoothTransition (-2 * (z : ℂ).re)
  have h1 : waistVector z * conj (z : ℂ) = (1 - s : ℝ) * conj (z : ℂ) + (s : ℝ) := by
    have h2 : (z : ℂ) * conj (z : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [waistVector, Complex.real_smul]
    push_cast
    linear_combination (s : ℂ) * h2
  rw [h1, Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  by_contra! h
  rcases mul_eq_zero.1 h.2 with h3 | h3
  · rw [h3, zero_mul, zero_add] at h
    linarith [h.1]
  · rcases sq_eq_one_iff.1 (show (z : ℂ).re ^ 2 = 1 by nlinarith) with h4 | h4
    · rw [h4] at h
      linarith [h.1]
    · have h5 : s = 1 := Real.smoothTransition.one_of_one_le (by rw [h4]; norm_num)
      rw [h5] at h
      linarith [h.1]

/-- The collapsed coordinate has degree one. -/
theorem hasDegree_waist :
    HasDegree (fun z : Circle => waist z) (fun t => Circle.exp (2 * Real.pi * t)) 1 := by
  set w : ℝ → ℂ := fun t => waistVector (Circle.exp (2 * Real.pi * t)) *
    conj (Circle.exp (2 * Real.pi * t) : ℂ)
  have hv : Continuous waistVector := continuous_const.add
    ((Real.smoothTransition.continuous.comp (continuous_const.mul Complex.continuous_re)).smul
      (continuous_id.sub continuous_const))
  have hc : Continuous fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hw : Continuous w := (hv.comp hc).mul (Complex.continuous_conj.comp hc)
  have ha : Continuous fun t => (w t).arg := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := Complex.arg) (f := w)
      (Complex.continuousAt_arg (waistVector_mul_conj_mem_slitPlane _)) hw.continuousAt
  refine ⟨fun t => t + (w t).arg / (2 * Real.pi), continuous_id.add (ha.div_const _), fun t => ?_,
    fun t => ?_⟩
  · have : w (t + 1) = w t := by
      simp only [w, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
    simp only [this, Int.cast_one]
    ring
  · have h0 := waistVector_ne_zero (Circle.exp (2 * Real.pi * t))
    have h1 : w t ≠ 0 := mul_ne_zero h0 ((map_ne_zero _).2 (Circle.coe_ne_zero _))
    have h2 : ‖w t‖ = ‖waistVector (Circle.exp (2 * Real.pi * t))‖ := by
      rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one]
    have h3 : (Circle.exp (2 * Real.pi * t) : ℂ) * conj (Circle.exp (2 * Real.pi * t) : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    have h4 : (2 * Real.pi * ((t + (w t).arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (w t).arg * Complex.I := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    have h5 : Complex.exp ((w t).arg * Complex.I) = w t / (‖w t‖ : ℂ) := by
      rw [← coe_phase h1, phase, Circle.coe_exp]
    rw [h4, Complex.exp_add, h5, ← Circle.coe_exp, h2]
    simp only [waist, w, Complex.real_smul, Complex.ofReal_inv]
    linear_combination -(‖waistVector (Circle.exp (2 * Real.pi * t))‖⁻¹ : ℂ) *
      waistVector (Circle.exp (2 * Real.pi * t)) * h3

variable {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The curve on the surface over the angle `z`. -/
def waistCurve (z : Circle) (t : ℝ) : Closed T :=
  (gluing T).inr ⟨torusPoint z (Circle.exp (2 * Real.pi * t)) (Circle.exp Real.pi),
    slice_subset_piece (torusCoord_two _ _ _)⟩

/-- The curve is continuous. -/
theorem continuous_waistCurve (z : Circle) : Continuous (waistCurve T z) :=
  (gluing T).continuous_inr.comp (Continuous.subtype_mk (continuous_torusPoint.comp
    (f := fun t : ℝ => (z, Circle.exp (2 * Real.pi * t), Circle.exp Real.pi)) (by fun_prop)) _)

/-- The curve has period one. -/
theorem periodic_waistCurve (z : Circle) : Periodic (waistCurve T z) 1 := fun t => by
  simp only [waistCurve, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]

/-- The curve is simple. -/
theorem injOn_waistCurve (z : Circle) : InjOn (waistCurve T z) (Ico 0 1) := by
  intro s hs t ht h
  have h1 := congrArg Subtype.val ((gluing T).inr_injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (by simpa using congrArg (torusCoord 1) h1)
  have h2 : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
  have h3 : m < 1 := by exact_mod_cast (by linarith [hs.2, ht.1] : (m : ℝ) < 1)
  have h4 : -1 < m := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < m)
  obtain rfl : m = 0 := by omega
  simpa using h2

/-- The function of the second coordinate has degree one on the curve. -/
theorem hasDegree_waistCurve (z : Circle) : HasDegree (waistDual T) (waistCurve T z) 1 := by
  obtain ⟨θ, h1, h2, h3⟩ := hasDegree_waist
  exact ⟨θ, h1, h2, fun t => by
    rw [← h3, waistCurve, waistDual_inr, torusCoord_one]⟩

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The curve is where the surface meets the fibre of the angle. -/
theorem range_waistCurve (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (z : Circle) : range (waistCurve T z) = {p | closedAngle T φ p = z ∧ surfaceDual T p = 1} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(closedAngle_inr T hX hT _).trans (congrArg _ (torusCoord_zero _ _ _)),
      (surfaceDual_inr_eq_one_iff T _).2 (torusCoord_two _ _ _)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := (surfaceDual_eq_one_iff T p).1 h2
    rw [closedAngle_inr T hX hT, Circle.coe_inj] at h1
    refine ⟨(torusCoord 1 y.1 : ℂ).arg / (2 * Real.pi), congrArg _ (Subtype.ext ?_)⟩
    show torusPoint _ (Circle.exp _) _ = y.1
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg, ← h1,
      ← show torusCoord 2 y.1 = Circle.exp Real.pi from hy, torusPoint_torusCoord]

end FurtherProofs.PropertyP

end
