import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The framing of the standing unknot

The band of `FramedLink.unknot` is a flat annulus in the plane: the disc spanning its middle
circle misses its outer edge, so its self-linking number is `0` and so is the framing number of
the unknot.

## Main results

* `UnknotFramingModel.isFramingNumber_unknot`: the framing number of the unknot is `0`.
-/

noncomputable section

open Function Set Metric Real ParametrizedKnot unitInterval
open scoped ContDiff

namespace UnknotFramingModel

/-- A point of the circle has `re² + im² = 1`. -/
theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]

/-- A point of the closed unit disk has `re² + im² ≤ 1`. -/
theorem disk_sq {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have : ‖w‖ ≤ 1 := by simpa using hw
  nlinarith [norm_nonneg w]

/-- The derivative of the round curve `t ↦ cos t • e + sin t • f`. -/
theorem hasDerivAt_circ (e f : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun t => cos t • e + sin t • f) (-sin t • e + cos t • f) t :=
  ((hasDerivAt_cos t).smul_const e).add ((hasDerivAt_sin t).smul_const f)

/-- The plane map `w ↦ (re w, im w, 0)`. -/
def planeMap : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Complex.reCLM.smulRight (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
    Complex.imCLM.smulRight (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))

/-- The plane map, coordinate by coordinate. -/
theorem planeMap_apply (w : ℂ) : planeMap w =
    w.re • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      w.im • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
  simp [planeMap]

/-- The plane map on the circle. -/
theorem planeMap_exp (t : ℝ) : planeMap (Circle.exp t) =
    cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
  rw [planeMap_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Equal scaled plane points have equal scaled squared norms. -/
theorem planeMap_sq {a b : ℝ} {w w' : ℂ} (h : a • planeMap w = b • planeMap w') :
    a ^ 2 * (w.re ^ 2 + w.im ^ 2) = b ^ 2 * (w'.re ^ 2 + w'.im ^ 2) := by
  have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
  simp [planeMap_apply] at h0 h1
  linear_combination (a * w.re + b * w'.re) * h0 + (a * w.im + b * w'.im) * h1

/-- The flat disk `w ↦ r • (re w, im w, 0)` spanning a circle `A = r • planeMap` of radius `|r|`. -/
def flatDisk (A : ParametrizedKnot) (r : ℝ) (hr : r ≠ 0)
    (hA : ∀ z : Circle, A z = r • planeMap z) : A.SpanningDisk where
  toFun := ⇑(r • planeMap)
  contDiff' := (r • planeMap).contDiff
  injective_fderiv' w _ a b hab := by
    rw [ContinuousLinearMap.fderiv] at hab
    have h0 := congrArg (· 0) hab; have h1 := congrArg (· 1) hab
    simp [planeMap_apply, hr] at h0 h1
    exact Complex.ext h0 h1
  boundary' z := by rw [hA]; rfl

/-- The flat disk, pointwise. -/
theorem flatDisk_apply {A : ParametrizedKnot} {r : ℝ} {hr : r ≠ 0}
    {hA : ∀ z : Circle, A z = r • planeMap z} (w : ℂ) :
    (flatDisk A r hr hA).toFun w = r • planeMap w := rfl

/-- The band map `(z, s) ↦ e^{s/2} (re z, im z, 0)` of `U`. -/
def unknotBandMap (p : Circle × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (p.2 / 2) • planeMap p.1

/-- The band map of `U` at angle `t`. -/
theorem unknotBandMap_exp (t u : ℝ) : unknotBandMap (Circle.exp t, u) =
    Real.exp (u / 2) • (Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [unknotBandMap, planeMap_exp]

/-- The framing annulus of `U` as a smooth knotted band. -/
def unknotBand : KnottedBand where
  toFun := unknotBandMap
  contDiff' := by
    simp only [unknotBandMap_exp]
    exact (Real.contDiff_exp.comp (contDiff_snd.div_const 2)).smul
      (((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const))
  injOn' := by
    rintro ⟨z, u⟩ - ⟨z', u'⟩ - h
    have h : Real.exp (u / 2) • planeMap z = Real.exp (u' / 2) • planeMap z' := h
    have hsq := planeMap_sq h
    rw [circle_sq, circle_sq, mul_one, mul_one] at hsq
    have huu : Real.exp (u / 2) = Real.exp (u' / 2) :=
      (pow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le two_ne_zero).1 hsq
    rw [huu] at h
    have hz := smul_right_injective _ (Real.exp_pos (u' / 2)).ne' h
    have h0 := congrArg (· 0) hz; have h1 := congrArg (· 1) hz
    simp [planeMap_apply] at h0 h1
    have hu : u = u' := by have := Real.exp_injective huu; linarith
    exact Prod.ext (Circle.ext (Complex.ext h0 h1)) hu
  linearIndependent' t u _ := by
    have hdt : deriv (fun t => unknotBandMap (Circle.exp t, u)) t =
        Real.exp (u / 2) • (-Real.sin t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          Real.cos t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
      simp only [unknotBandMap_exp]
      exact ((hasDerivAt_circ _ _ t).const_smul (Real.exp (u / 2))).deriv
    have hdu : deriv (fun u => unknotBandMap (Circle.exp t, u)) u =
        (Real.exp (u / 2) * (1 / 2)) • (Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3))) := by
      simp only [unknotBandMap_exp]
      exact (((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id' u).div_const 2)).smul_const
        (Real.cos t • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          Real.sin t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)))).deriv
    rw [hdt, hdu, LinearIndependent.pair_iff]
    intro a b hab
    have E0 := congrArg (· 0) hab; have E1 := congrArg (· 1) hab
    simp at E0 E1
    have hE := Real.exp_pos (u / 2)
    have ha : a * Real.exp (u / 2) = 0 := by
      linear_combination (-Real.sin t) * E0 + Real.cos t * E1 -
        a * Real.exp (u / 2) * Real.sin_sq_add_cos_sq t
    have hb : b * Real.exp (u / 2) = 0 := by
      linear_combination 2 * Real.cos t * E0 + 2 * Real.sin t * E1 -
        b * Real.exp (u / 2) * Real.sin_sq_add_cos_sq t
    exact ⟨(mul_eq_zero.1 ha).resolve_right hE.ne', (mul_eq_zero.1 hb).resolve_right hE.ne'⟩

/-- The core of the band of `U`: the circle of radius `e^{1/4}`. -/
theorem unknotBand_core (z : Circle) :
    unknotBand.core z = Real.exp (1 / 4) • planeMap z := by
  show Real.exp ((1 / 2 : ℝ) / 2) • planeMap z = _
  norm_num

/-- The push-off of the band of `U`: the circle of radius `e^{1/2}`. -/
theorem unknotBand_pushoff (z : Circle) :
    unknotBand.pushoff z = Real.exp (1 / 2) • planeMap z := rfl

/-- The band of `U` has self-linking number `0`: the flat disk of radius `e^{1/4}` spanning the
core misses the push-off of radius `e^{1/2}`. -/
theorem isSelfLinkingNumber_unknotBand : unknotBand.IsSelfLinkingNumber 0 := by
  have hq : Real.exp (1 / 4) ^ 2 = Real.exp (1 / 2) := by rw [sq, ← Real.exp_add]; norm_num
  have hh : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have hpos := Real.exp_pos (1 / 2)
  set D := flatDisk unknotBand.core (Real.exp (1 / 4)) (Real.exp_pos _).ne' unknotBand_core
  have hempty : D.intersections unknotBand.pushoff = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨hw, z, hz⟩
    rw [unknotBand_pushoff, flatDisk_apply] at hz
    have hsq := planeMap_sq hz
    rw [circle_sq, hq, hh] at hsq
    nlinarith [disk_sq hw]
  refine ⟨Set.disjoint_left.2 ?_, D, ⟨by rw [hempty]; exact finite_empty, by rw [hempty]; simp⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    rw [unknotBand_core, unknotBand_pushoff] at hz'
    have hsq := planeMap_sq hz'
    rw [circle_sq, circle_sq, hq, hh] at hsq
    linarith
  · rw [ParametrizedKnot.SpanningDisk.intersectionNumber, hempty, finsum_mem_empty]

/-- On the framing annulus (`s ↦ band s`) the radius of `U` is `e^{s/2}`. -/
theorem unknot_ribbon_apply (k : FramedLink.unknot.ι) (θ : Circle) (s u : I) :
    FramedLink.unknot.toFun k (θ, FramedLink.band s, u) =
      (Real.exp ((s : ℝ) / 2) * (θ : ℂ).re, Real.exp ((s : ℝ) / 2) * (θ : ℂ).im,
        -(((u : ℝ) - 1 / 2) / 4)) := by
  have h : ((FramedLink.band s : I) : ℝ) - 1 / 4 = (s : ℝ) / 2 := by
    change (1 + 2 * (s : ℝ)) / 4 - 1 / 4 = _; ring
  change (Real.exp (((FramedLink.band s : I) : ℝ) - 1 / 4) * (θ : ℂ).re,
    Real.exp (((FramedLink.band s : I) : ℝ) - 1 / 4) * (θ : ℂ).im, -(((u : ℝ) - 1 / 2) / 4)) = _
  rw [h]

/-- ABSOLUTE: the standing `0`-framed unknot `U` has framing number `0`: its framing annulus is the
band of `U`, of self-linking number `0`. -/
theorem isFramingNumber_unknot (k : FramedLink.unknot.ι) :
    FramedLink.unknot.IsFramingNumber k 0 := by
  refine ⟨unknotBand, isSelfLinkingNumber_unknotBand, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
    refine ⟨(θ, ⟨s, hs⟩), ?_⟩
    refine (unknot_ribbon_apply k θ ⟨s, hs⟩ _).trans ?_
    simp [unknotBand, unknotBandMap, planeMap_apply]
  · rintro ⟨⟨θ, s⟩, rfl⟩
    refine ⟨(θ, (s : ℝ)), ⟨mem_univ _, s.2⟩, ?_⟩
    refine Eq.symm ((unknot_ribbon_apply k θ s _).trans ?_)
    simp [unknotBand, unknotBandMap, planeMap_apply]

/-- The framing numbers of `U`, all `0`: an inhabitant of the framing binder of
`FramedLink.IsColoredJonesValue` at `U`. -/
def unknotFraming :
    {fr : FramedLink.unknot.ι → ℤ // ∀ k, FramedLink.unknot.IsFramingNumber k (fr k)} :=
  ⟨0, isFramingNumber_unknot⟩

end UnknotFramingModel
