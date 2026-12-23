/-
The strip over a diameter of the round circle and the standard structure.
-/
import Canon.Knot.Standard
import Canon.Lemmas.KnotContact.LinearisedStrip

/-!
# The strip over a diameter

The standard structure linearised along the half plane mapped to the strip over a diameter of
the round circle, in the coordinate tangent to the circle at both ends.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff ComplexConjugate
open Complex (I)
open StructureModels (standard standard_apply)

/-- The diameter of the round circle from `(1, 0, 0)`. -/
def circleDiameter : ReebChord Knot.unknot where
  start := (!₂[1, 0, 0], !₂[-1, 0, 0])
  length := 2
  length_pos := two_pos
  start_mem := ⟨0, by ext i; fin_cases i <;> simp [Knot.unknot, Knot.unknotCurve],
    norm_vec_eq_one (by ring),
    by rw [show deriv (Knot.unknot 0) 0 = _ from (Knot.hasDerivAt_unknotCurve 0).deriv]
       simp [PiLp.inner_apply, Fin.sum_univ_three]⟩
  finish_mem := ⟨Real.pi,
    by ext i; fin_cases i <;> simp [reebFlow, Knot.unknot, Knot.unknotCurve] <;> norm_num,
    norm_vec_eq_one (by ring),
    by rw [reebFlow, show deriv (Knot.unknot 0) Real.pi = _ from
         (Knot.hasDerivAt_unknotCurve Real.pi).deriv]
       simp [PiLp.inner_apply, Fin.sum_univ_three]⟩

theorem circleDiameter_start : circleDiameter.start = (!₂[1, 0, 0], !₂[-1, 0, 0]) := rfl

theorem circleDiameter_finish : circleDiameter.finish.1 = !₂[-1, 0, 0] := by
  ext i
  fin_cases i <;> simp [ReebChord.finish, circleDiameter, reebFlow] <;> norm_num

/-- The velocity and acceleration of the circle at the parameter of a point on the first axis. -/
theorem circle_parameter_axis {x : ℝ} (hx : ∃ t, Knot.unknot 0 t = !₂[x, 0, 0]) :
    deriv (Knot.unknot 0) (parameter Knot.unknot !₂[x, 0, 0]) = !₂[0, x, 0] ∧
      deriv (deriv (Knot.unknot 0)) (parameter Knot.unknot !₂[x, 0, 0]) = !₂[-x, 0, 0] := by
  set s := parameter Knot.unknot !₂[x, 0, 0]
  have h : Knot.unknot 0 s = !₂[x, 0, 0] := Function.invFun_eq hx
  have hd : deriv (Knot.unknot 0) = fun t => !₂[-Real.sin t, Real.cos t, 0] :=
    funext fun t => (Knot.hasDerivAt_unknotCurve t).deriv
  have a : Real.cos s = x := by
    simpa [Knot.unknot, Knot.unknotCurve] using congrArg (fun v : Space => v 0) h
  have b : Real.sin s = 0 := by
    simpa [Knot.unknot, Knot.unknotCurve] using congrArg (fun v : Space => v 1) h
  constructor
  · rw [hd]
    simp [a, b]
  · have h2 : HasDerivAt (fun t => (!₂[-Real.sin t, Real.cos t, 0] : Space))
        !₂[-Real.cos s, -Real.sin s, 0] s :=
      hasDerivAt_vec (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s) (hasDerivAt_const s 0)
    rw [hd, h2.deriv]
    simp [a, b]

/-- The inverse of the standard frame in coordinates. -/
theorem inverse_complexFrame_standard_apply {x : Phase} (hx : x.2 ≠ 0) (y : Phase) :
    (complexFrame standard x).inverse y = fun i => ⟨y.1 i, -(y.2 i / ‖x.2‖)⟩ := by
  refine inverse_complexFrame_standard hx ?_
  rw [complexFrame_standard_apply]
  have := norm_ne_zero_iff.2 hx
  refine Prod.ext ?_ ?_ <;> ext i <;> simp
  field_simp

/-- The derivative of the standard structure. -/
theorem fderiv_standard_apply {x : Phase} (hx : x.2 ≠ 0) (v : Phase) (a b : Space) :
    fderiv ℝ standard x v (a, b) =
      (-((‖x.2‖⁻¹ ^ 2 * (‖x.2‖⁻¹ * ⟪x.2, v.2⟫)) • b), -((‖x.2‖⁻¹ * ⟪x.2, v.2⟫) • a)) := by
  have hd : DifferentiableAt ℝ standard x :=
    (StructureModels.contDiffAt_standard hx).differentiableAt (by simp)
  have hn0 := norm_ne_zero_iff.2 hx
  have hn : HasFDerivAt (fun y : Phase => ‖y.2‖)
      ((‖x.2‖⁻¹ • innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ Space Space)) x := by
    have h1 : HasFDerivAt (fun u : Space => ‖u‖) (‖x.2‖⁻¹ • innerSL ℝ x.2) x.2 := by
      have := (hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.sqrt (pow_ne_zero 2 hn0)
      rw [show (fun u : Space => √(‖u‖ ^ 2)) = fun u => ‖u‖ from
        funext fun u => Real.sqrt_sq (norm_nonneg u)] at this
      refine this.congr_fderiv ?_
      ext c
      simp [Real.sqrt_sq (norm_nonneg x.2)]
      field_simp
    exact h1.comp x hasFDerivAt_snd
  have he : (fun y => standard y (a, b)) =
      fun y : Phase => (‖y.2‖⁻¹ • b, ‖y.2‖ • (-a)) :=
    funext fun y => by simp [standard_apply]
  have h2 := (((hasDerivAt_inv hn0).comp_hasFDerivAt x hn).smul_const b).prodMk (hn.smul_const (-a))
  simp only [Function.comp_def] at h2
  rw [← he] at h2
  have h3 : HasFDerivAt (fun y => standard y (a, b))
      ((ContinuousLinearMap.apply ℝ Phase (a, b)).comp (fderiv ℝ standard x)) x :=
    ((ContinuousLinearMap.apply ℝ Phase (a, b)).hasFDerivAt (x := standard x)).comp x
      hd.hasFDerivAt
  have := congrArg (fun L => L v) (h3.unique h2)
  simpa [smul_smul, mul_comm, mul_assoc, mul_left_comm] using this

/-- The derivative of the strip map within the half plane. -/
theorem fderivWithin_stripMap_eq {K : SpaceKnot} (c : ReebChord K) {z : ℂ} (h : 0 ≤ z.im)
    (h0 : z ≠ 0) (u : ℂ) :
    fderivWithin ℝ (stripMap c 0) {w : ℂ | 0 ≤ w.im} z u =
      stripLineDeriv c (halfLog z + (0 : ℝ)) (z⁻¹ * u) := by
  have hd : HasFDerivAt (stripMap c 0) ((stripLineDeriv c (halfLog z + (0 : ℝ))).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_stripLine c _).comp z
      (((hasDerivAt_halfLog h h0).add_const ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_upper h)]
  simp [mul_comm]

/-- The linearisation along the strip over the diameter, in the coordinate along the tangents at
the ends: `i (2/π) Im` divided by the conjugate of the point. -/
theorem linearised_diameter {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) (ζ : Fin 3 → ℂ) :
    (complexFrame standard (stripMap circleDiameter 0 z)).inverse
        (fderivWithin ℝ (fun v => complexFrame standard (stripMap circleDiameter 0 v))
            {w : ℂ | 0 ≤ w.im} z 1 ζ +
          standard (stripMap circleDiameter 0 z)
            (fderivWithin ℝ (fun v => complexFrame standard (stripMap circleDiameter 0 v))
              {w : ℂ | 0 ≤ w.im} z I ζ) +
          fderiv ℝ standard (stripMap circleDiameter 0 z)
            (complexFrame standard (stripMap circleDiameter 0 z) ζ)
            (fderivWithin ℝ (stripMap circleDiameter 0) {w : ℂ | 0 ≤ w.im} z I)) 1 =
      (conj z)⁻¹ * (I * ((2 / Real.pi * (ζ 1).im : ℝ) : ℂ)) := by
  set c := circleDiameter
  set X := stripMap c 0 z with hXdef
  set w := halfLog z + ((0 : ℝ) : ℂ) with hw
  have hx : X.2 ≠ 0 := stripMap_snd_ne_zero c 0 z
  have hn : ‖c.start.2‖ = 1 := norm_vec_eq_one (by ring)
  have hp : c.start.2 1 = 0 := by simp [c, circleDiameter]
  have e : (fun v => complexFrame standard (stripMap c 0 v)) =
      fun v : ℂ => horizontalRe +
        Real.exp (c.length / Real.pi * (halfLog v + (0 : ℝ)).re) • verticalIm :=
    funext fun v => by
      rw [complexFrame_standard_eq]
      simp [stripMap, stripLine, norm_smul, hn]
  have hA : HasFDerivAt (fun v : ℂ => Real.exp (c.length / Real.pi * (halfLog v + (0 : ℝ)).re))
      (((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) • Complex.reCLM).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z := by
    have h1 : HasFDerivAt (fun v : ℂ => Real.exp (c.length / Real.pi * v.re))
        ((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) • Complex.reCLM) w := by
      have h := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul (c.length / Real.pi)).exp
      rw [smul_smul] at h
      exact h
    exact HasFDerivAt.comp (g := fun v : ℂ => Real.exp (c.length / Real.pi * v.re))
      (f := fun v : ℂ => halfLog v + ((0 : ℝ) : ℂ)) z h1
      (((hasDerivAt_halfLog h h0).add_const ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  rw [e, ((hA.smul_const verticalIm).const_add horizontalRe).hasFDerivWithinAt.fderivWithin
      (uniqueDiffWithinAt_upper h),
    fderivWithin_stripMap_eq c h h0, inverse_complexFrame_standard_apply hx]
  have hX : ‖X.2‖ = Real.exp (c.length / Real.pi * w.re) := by
    rw [hXdef]
    simp [stripMap, stripLine, norm_smul, hn, hw]
  simp only [stripLineDeriv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.reCLM_apply, Prod.smul_mk,
    smul_zero, Prod.mk_add_mk, add_zero, zero_add, fderiv_standard_apply hx,
    complexFrame_standard_apply]
  have hl : c.length = 2 := rfl
  apply Complex.ext <;>
    simp [verticalIm, horizontalIm, standard_apply, hp, hX, hl, Complex.inv_re, Complex.inv_im,
      Complex.normSq_conj] <;>
    field_simp <;> ring

end KnotContact

end
