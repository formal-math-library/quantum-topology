/-
A connection over the product of a torus and a sphere, in the coordinates of the plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointFormChange
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A standard connection over the product of a torus and a sphere

The product of a torus and a sphere is covered by a vector space of dimension four and a copy of it
that contains the infinite points.  This file gives an abelian connection with a four-form of
integral `4 π ^ 2`.

## Main definitions

* `FurtherProofs.InstantonKnot.planePart`: the last two coordinates as a complex number.
* `FurtherProofs.InstantonKnot.planeInversion`: the change of coordinates.
* `FurtherProofs.InstantonKnot.planeConnection`: the standard connection.

## Main results

* `FurtherProofs.InstantonKnot.isGaugeAt_planeConnection`: the connection extends over the
  infinite points.
* `FurtherProofs.InstantonKnot.pointForm_planeConnection`: its four-form.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The last two coordinates as a complex number. -/
def planePart (p : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨p 2, p 3⟩

/-- The inversion of the last two coordinates. -/
def planeInversion (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p 0, p 1, (planePart p)⁻¹.re, (planePart p)⁻¹.im]

variable {p : EuclideanSpace ℝ (Fin 4)}

private theorem exists_coe_eq_planePart : ∃ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ, ⇑L = planePart :=
  ⟨(EuclideanSpace.proj (2 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight Complex.I, funext fun p => by
      apply Complex.ext <;> simp [planePart]⟩

/-- The last two coordinates depend smoothly on the point. -/
theorem contDiff_planePart : ContDiff ℝ ∞ planePart := by
  obtain ⟨L, h⟩ := exists_coe_eq_planePart
  exact h ▸ L.contDiff

/-- The derivative of the last two coordinates. -/
theorem hasFDerivAt_planePart (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ, HasFDerivAt planePart L p ∧ ⇑L = planePart := by
  obtain ⟨L, h⟩ := exists_coe_eq_planePart
  exact ⟨L, h ▸ L.hasFDerivAt, h⟩

/-- The inversion is smooth. -/
theorem contDiffAt_planeInversion (hp : planePart p ≠ 0) : ContDiffAt ℝ ∞ planeInversion p := by
  have h : ContDiffAt ℝ ∞ (fun q => (planePart q)⁻¹) p := contDiff_planePart.contDiffAt.inv hp
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  · exact Complex.reCLM.contDiff.contDiffAt.comp p h
  · exact Complex.imCLM.contDiff.contDiffAt.comp p h

/-- The derivative of the inversion. -/
theorem fderiv_planeInversion (hp : planePart p ≠ 0) (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ planeInversion p w = WithLp.toLp 2 ![w 0, w 1,
      (-(planePart w / planePart p ^ 2)).re, (-(planePart w / planePart p ^ 2)).im] := by
  have hd := ((contDiffAt_planeInversion hp).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL, e⟩ := hasFDerivAt_planePart p
  have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hp).comp p hL
  have hw : ((-ContinuousLinearMap.mulLeftRight ℝ ℂ (planePart p)⁻¹ (planePart p)⁻¹).comp L) w =
      -(planePart w / planePart p ^ 2) := by
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply, e]
    field_simp
  ext i
  fin_cases i
  · exact congrArg (· w) (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp p hd).unique
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt)
  · exact congrArg (· w) (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp p hd).unique
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt)
  · exact (congrArg (· w) (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp p hd).unique
      (Complex.reCLM.hasFDerivAt.comp p hi))).trans (congrArg Complex.re hw)
  · exact (congrArg (· w) (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp p hd).unique
      (Complex.imCLM.hasFDerivAt.comp p hi))).trans (congrArg Complex.im hw)

/-- The one-form of the standard connection. -/
def planeOneForm (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -((π * p 0) • EuclideanSpace.proj (1 : Fin 4)) -
    (2 * (1 + p 2 ^ 2 + p 3 ^ 2))⁻¹ • (p 2 • EuclideanSpace.proj (3 : Fin 4) -
      p 3 • EuclideanSpace.proj (2 : Fin 4))

theorem planeOneForm_apply (p w : EuclideanSpace ℝ (Fin 4)) : planeOneForm p w =
    -(π * p 0 * w 1) - (2 * (1 + p 2 ^ 2 + p 3 ^ 2))⁻¹ * (p 2 * w 3 - p 3 * w 2) := by
  simp [planeOneForm]

/-- The standard connection over the product of a torus and a sphere. -/
def planeConnection (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
  (planeOneForm p).smulRight ((Complex.I : ℂ) : ℍ[ℝ])

theorem planeConnection_apply (p w : EuclideanSpace ℝ (Fin 4)) :
    planeConnection p w = ((planeOneForm p w * Complex.I : ℂ) : ℍ[ℝ]) := by
  rw [← Complex.real_smul]
  exact (map_smul Quaternion.ofComplex (planeOneForm p w) Complex.I).symm

/-- The standard connection is smooth. -/
theorem contDiff_planeConnection : ContDiff ℝ ∞ planeConnection := by
  have h (i : Fin 4) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => (2 * (1 + p 2 ^ 2 + p 3 ^ 2))⁻¹ :=
    (contDiff_const.mul ((contDiff_const.add ((h 2).pow 2)).add ((h 3).pow 2))).inv
      fun p => by positivity
  have h2 : ContDiff ℝ ∞ planeOneForm :=
    ((contDiff_const.mul (h 0)).smul contDiff_const).neg.sub
      (h1.smul (((h 2).smul contDiff_const).sub ((h 3).smul contDiff_const)))
  exact h2.smulRight contDiff_const

/-- The one-form in the other coordinates. -/
theorem planeOneForm_planeInversion (hp : planePart p ≠ 0) (w : EuclideanSpace ℝ (Fin 4)) :
    planeOneForm (planeInversion p) (fderiv ℝ planeInversion p w) =
      planeOneForm p w + (planePart w / planePart p).im / 2 := by
  have h : p 2 ^ 2 + p 3 ^ 2 ≠ 0 := by
    simpa [Complex.normSq_apply, planePart, pow_two] using Complex.normSq_eq_zero.not.2 hp
  have h1 : 1 + p 2 ^ 2 + p 3 ^ 2 ≠ 0 := by positivity
  have e1 : (planePart w / planePart p ^ 2).re =
      (w 2 * (p 2 ^ 2 - p 3 ^ 2) + 2 * w 3 * p 2 * p 3) / (p 2 ^ 2 + p 3 ^ 2) ^ 2 := by
    rw [Complex.div_re, map_pow, Complex.normSq_apply]
    simp only [planePart, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have e2 : (planePart w / planePart p ^ 2).im =
      (w 3 * (p 2 ^ 2 - p 3 ^ 2) - 2 * w 2 * p 2 * p 3) / (p 2 ^ 2 + p 3 ^ 2) ^ 2 := by
    rw [Complex.div_im, map_pow, Complex.normSq_apply]
    simp only [planePart, pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have e3 : (planePart w / planePart p).im = (w 3 * p 2 - w 2 * p 3) / (p 2 ^ 2 + p 3 ^ 2) := by
    rw [Complex.div_im, Complex.normSq_apply]
    simp only [planePart, pow_two]
    ring
  have e4 : (planePart p)⁻¹.re = p 2 / (p 2 ^ 2 + p 3 ^ 2) := by
    simp [planePart, Complex.normSq_apply, pow_two]
  have e5 : (planePart p)⁻¹.im = -p 3 / (p 2 ^ 2 + p 3 ^ 2) := by
    simp [planePart, Complex.normSq_apply, pow_two]
  rw [fderiv_planeInversion hp, planeOneForm_apply, planeOneForm_apply]
  simp only [planeInversion, Complex.neg_re, Complex.neg_im, e1, e2, e3, e4, e5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

/-- The derivative of a complex function as a function with values in the quaternions. -/
theorem fderiv_coeComplex {g : EuclideanSpace ℝ (Fin 4) → ℂ}
    (h : DifferentiableAt ℝ (fun q => (g q : ℍ[ℝ])) p) : DifferentiableAt ℝ g p ∧
      ∀ w, fderiv ℝ (fun q => (g q : ℍ[ℝ])) p w = (fderiv ℝ g p w : ℂ) := by
  obtain ⟨L, hL⟩ := Quaternion.ofComplex.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (RingHom.injective (Quaternion.ofComplex : ℂ →+* ℍ[ℝ])))
  have h1 : HasFDerivAt g _ p := (L.toContinuousLinearMap.hasFDerivAt.comp p
    h.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q =>
      (DFunLike.congr_fun hL (g q)).symm)
  exact ⟨h1.differentiableAt, fun w => congrArg (· w) ((LinearMap.toContinuousLinearMap
    Quaternion.ofComplex.toLinearMap).hasFDerivAt.comp p h1.differentiableAt.hasFDerivAt).fderiv⟩

/-- The logarithmic derivative of a root of the direction. -/
theorem fderiv_root {g : EuclideanSpace ℝ (Fin 4) → ℂ} (hp : planePart p ≠ 0)
    (hg : ∀ᶠ q in 𝓝 p, g q ^ 2 * planePart q = ‖planePart q‖) (hd : DifferentiableAt ℝ g p)
    (w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ g p w = -((planePart w / planePart p).im / 2 : ℝ) * Complex.I * g p := by
  obtain ⟨L, hL, e⟩ := hasFDerivAt_planePart p
  have h1 : ∀ᶠ q in 𝓝 p, g q ^ 4 * planePart q = starRingEnd ℂ (planePart q) := by
    filter_upwards [hg, contDiff_planePart.continuous.continuousAt.eventually_ne hp] with q hq h0
    refine mul_right_cancel₀ h0 ?_
    rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
      ← hq]
    ring
  have h2 := congrArg (· w) (((hd.hasFDerivAt.pow 4).mul hL).unique
    ((Complex.conjCLE.hasFDerivAt.comp p hL).congr_of_eventuallyEq h1))
  have h3 : g p ^ 4 * planePart w + planePart p * (4 * g p ^ 3 * fderiv ℝ g p w) =
      starRingEnd ℂ (planePart w) := by
    simpa [e] using h2
  have h4 := h1.self_of_nhds
  have h5 : starRingEnd ℂ (planePart p) ≠ 0 := (map_ne_zero _).2 hp
  have h6 : g p ≠ 0 := fun h => h5 (by rw [← h4, h]; simp)
  have h7 : ((planePart w / planePart p).im : ℂ) * Complex.I =
      (planePart w / planePart p -
        starRingEnd ℂ (planePart w) / starRingEnd ℂ (planePart p)) / 2 := by
    rw [← map_div₀, Complex.sub_conj]
    push_cast
    ring
  have h8 : 4 * g p ^ 3 * planePart p ≠ 0 := by simp [h6, hp]
  refine mul_left_cancel₀ h8 ?_
  push_cast
  rw [neg_mul, div_mul_eq_mul_div, h7, ← h3, ← h4]
  field_simp
  ring

/-- **The connection extends over the infinite points**, up to gauge. -/
theorem isGaugeAt_planeConnection {g : EuclideanSpace ℝ (Fin 4) → ℂ} (hp : planePart p ≠ 0)
    (hg : ∀ᶠ q in 𝓝 p, g q ^ 2 * planePart q = ‖planePart q‖)
    (hc : ContDiffAt ℝ 2 (fun q => (g q : ℍ[ℝ])) p) : IsGaugeAt (fun q => (g q : ℍ[ℝ]))
      (fun q => (planeConnection (planeInversion q)).comp (fderiv ℝ planeInversion q))
      planeConnection p where
  ne_zero h := by
    have h1 : g p = 0 := RingHom.injective (Quaternion.ofComplex : ℂ →+* ℍ[ℝ]) h
    exact hp (by simpa [h1] using hg.self_of_nhds.symm)
  contDiffAt := hc
  differentiableAt_left := by
    have h := contDiffAt_planeInversion hp
    exact ((contDiff_planeConnection.contDiffAt.comp p h).differentiableAt (by simp)).clm_comp
      ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  differentiableAt_right := contDiff_planeConnection.differentiable (by simp) p
  eventually := by
    filter_upwards [hg.eventually_nhds, hc.eventually (by simp),
      contDiff_planePart.continuous.continuousAt.eventually_ne hp] with q h1 h2 h3 w
    obtain ⟨h4, h5⟩ := fderiv_coeComplex (h2.differentiableAt (by simp))
    rw [h5, fderiv_root h3 h1 h4, ContinuousLinearMap.comp_apply, planeConnection_apply,
      planeConnection_apply, planeOneForm_planeInversion h3, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add]
    congr 1
    push_cast
    ring

/-- **The first period** of the connection, up to gauge. -/
theorem isGaugeAt_planeConnection_zero (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    IsGaugeAt (fun q => ((Circle.exp (c - 2 * π * q 1) : ℂ) : ℍ[ℝ])) planeConnection
      (fun q => planeConnection (q + EuclideanSpace.single 0 2)) p := by
  let C := LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap
  have h1 : ContDiff ℝ 2 fun q : EuclideanSpace ℝ (Fin 4) =>
      (Circle.exp (c - 2 * π * q 1) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff))).mul contDiff_const).cexp
  have h2 (q w : EuclideanSpace ℝ (Fin 4)) : fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin 4) => (Circle.exp (c - 2 * π * q 1) : ℂ)) q w =
        -(2 * π * w 1) * Complex.I * (Circle.exp (c - 2 * π * q 1) : ℂ) := by
    simp only [Circle.coe_exp]
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp q (((EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 4)).hasFDerivAt.const_mul (2 * π)).const_sub c)).mul_const Complex.I).cexp
    refine (congrArg (· w) h.fderiv).trans ?_
    simp
    ring
  refine ⟨fun h => (Circle.exp (c - 2 * π * p 1)).coe_ne_zero
    (RingHom.injective (Quaternion.ofComplex : ℂ →+* ℍ[ℝ]) h),
    (C.contDiff.comp h1).contDiffAt,
    contDiff_planeConnection.differentiable (by simp) p,
    (contDiff_planeConnection.comp (contDiff_id.add contDiff_const)).differentiable (by simp) p,
    Filter.Eventually.of_forall fun q w => ?_⟩
  rw [(fderiv_coeComplex ((C.contDiff.comp h1).differentiable (by simp) q)).2, h2,
    planeConnection_apply, planeConnection_apply, ← Quaternion.coeComplex_mul,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_add]
  congr 1
  simp [planeOneForm_apply]
  ring

/-- **The second period** of the connection, up to a constant gauge. -/
theorem isGaugeAt_planeConnection_one (c : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    IsGaugeAt (fun _ => ((Circle.exp c : ℂ) : ℍ[ℝ])) planeConnection
      (fun q => planeConnection (q + EuclideanSpace.single 1 2)) p := by
  refine ⟨fun h => (Circle.exp c).coe_ne_zero
    (RingHom.injective (Quaternion.ofComplex : ℂ →+* ℍ[ℝ]) h), contDiffAt_const,
    contDiff_planeConnection.differentiable (by simp) p,
    (contDiff_planeConnection.comp (contDiff_id.add contDiff_const)).differentiable (by simp) p,
    Filter.Eventually.of_forall fun q w => ?_⟩
  rw [fderiv_fun_const, planeConnection_apply, planeConnection_apply, Pi.zero_apply, zero_apply,
    zero_add, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]
  simp [planeOneForm_apply]

/-- The curvature of the standard connection. -/
theorem localCurvature_planeConnection (p s t : EuclideanSpace ℝ (Fin 4)) :
    localCurvature planeConnection univ p s t =
      (π * (s 1 * t 0 - s 0 * t 1) - (s 2 * t 3 - s 3 * t 2) * (1 + p 2 ^ 2 + p 3 ^ 2)⁻¹ ^ 2) •
        ((Complex.I : ℂ) : ℍ[ℝ]) := by
  have h (i : Fin 4) : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) => p i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h0 : 2 * (1 + p 2 ^ 2 + p 3 ^ 2) ≠ 0 := by positivity
  have h1 (t : EuclideanSpace ℝ (Fin 4)) := ((((h 0).const_mul π).mul_const (t 1)).neg.sub
    (((hasDerivAt_inv h0).comp_hasFDerivAt p ((((h 2).pow 2).const_add 1).add
      ((h 3).pow 2) |>.const_mul 2)).mul
      (((h 2).mul_const (t 3)).sub ((h 3).mul_const (t 2))))).smul_const ((Complex.I : ℂ) : ℍ[ℝ])
  have h2 (s t : EuclideanSpace ℝ (Fin 4)) : fderiv ℝ planeConnection p s t =
      (-(π * s 0 * t 1) - ((2 * (1 + p 2 ^ 2 + p 3 ^ 2))⁻¹ * (s 2 * t 3 - s 3 * t 2) -
        (p 2 * s 2 + p 3 * s 3) * (1 + p 2 ^ 2 + p 3 ^ 2)⁻¹ ^ 2 * (p 2 * t 3 - p 3 * t 2))) •
        ((Complex.I : ℂ) : ℍ[ℝ]) := by
    have h3 := (hasFDerivAt_apply_const (contDiff_planeConnection.differentiable (by simp) p)
      t).unique ((h1 t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
        simp [planeConnection, planeOneForm_apply]))
    refine (congrArg (· s) h3).trans ?_
    rw [ContinuousLinearMap.smulRight_apply]
    congr 1
    simp
    field_simp
    ring
  rw [localCurvature, fderivWithin_univ, h2, h2, planeConnection_apply, planeConnection_apply,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm (planeOneForm p s * _ : ℂ),
    sub_self, add_zero, ← sub_smul]
  congr 1
  field_simp
  ring

/-- **The four-form of the standard connection.** -/
theorem pointForm_planeConnection (p : EuclideanSpace ℝ (Fin 4)) :
    pointForm planeConnection p (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) (EuclideanSpace.single 3 1) =
        π * (1 + ‖planePart p‖ ^ 2)⁻¹ ^ 2 := by
  have h : ‖((Complex.I : ℂ) : ℍ[ℝ])‖ ^ 2 = 1 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def']
  have h1 : ‖planePart p‖ ^ 2 = p 2 ^ 2 + p 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [planePart, pow_two]
  simp only [pointForm, localCurvature_planeConnection, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, h, h1]
  simp [add_assoc, mul_comm]

end FurtherProofs.InstantonKnot
