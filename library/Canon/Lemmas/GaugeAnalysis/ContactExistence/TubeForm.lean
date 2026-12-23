/-
Contact forms on a tube around a curve, in polar coordinates.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Contact forms on a tube

In a surgery the punctured tube around a curve becomes a punctured solid torus with the two circles
exchanged. We write `u` for the position along the curve, `r` for the radius and `t` for the angle.
The form `2π r² du - ε dt` is contact and extends over the core of the new solid torus. A contact
form that is positive along the curve can be joined to it through contact forms.

## Main definitions

* `GaugeAnalysis.ContactSurgery.solidForm`, `GaugeAnalysis.ContactSurgery.coreForm`: the form on the
  solid torus and in the coordinates of the tube.
* `GaugeAnalysis.ContactSurgery.solidPoint`: the point of the solid torus at a point of the tube.

## Main results

* `GaugeAnalysis.ContactSurgery.exists_mixedForm`: the contact form on the tube.
-/

open Set Filter Real
open scoped Topology ContDiff Manifold

noncomputable section

namespace GaugeAnalysis.ContactSurgery

/-! ### Steps of large slope -/

/-- The slope of the smooth transition is at least the product of its distances to `0` and `1`. -/
theorem smoothTransition_mul_le_deriv (x : ℝ) :
    smoothTransition x * (1 - smoothTransition x) ≤ deriv smoothTransition x := by
  have hE : ∀ y, HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h1 : deriv smoothTransition x = _ := ((hE x).div ((hE x).add
    ((hE (1 - x)).comp_const_sub 1 x)) (smoothTransition.pos_denom x).ne').deriv
  rw [h1, smoothTransition]
  have h3 : 0 ≤ expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 - 1) := by
    rcases le_or_gt x 0 with h | h
    · simp [expNegInvGlue.zero_of_nonpos h]
    rcases le_or_gt 1 x with h' | h'
    · simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h')]
    refine mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) ?_
    have : 1 ≤ x⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ h).2 h'.le)
    nlinarith [sq_nonneg (1 - x)⁻¹]
  simp only [Pi.add_apply]
  have := (smoothTransition.pos_denom x).ne'
  rw [← sub_nonneg]
  refine (div_nonneg h3 (sq_nonneg (expNegInvGlue x + expNegInvGlue (1 - x)))).trans_eq ?_
  field_simp
  ring

/-- A smooth step on a given interval whose slope is large. -/
theorem exists_step (K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∃ δ > 0, ∀ r ≤ δ, χ r = 0) ∧ (∀ r, ρ ≤ r → χ r = 1) ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
    ∀ r, K * (χ r * (1 - χ r)) ≤ deriv χ r := by
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ > 0, 2 * δ ≤ ρ ∧ K ≤ δ⁻¹ := by
    refine ⟨(2 / ρ + |K|)⁻¹, by positivity, ?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hρ.ne']
      exact le_add_of_nonneg_right (by positivity)
    · rw [inv_inv]
      exact (le_abs_self K).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨fun r => smoothTransition (δ⁻¹ * r - 1), ?_, ⟨δ, hδ, fun r hr => ?_⟩,
    fun r hr => ?_, fun r => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun r => ?_⟩
  · exact smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · refine smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
    rwa [inv_mul_le_iff₀ hδ, mul_one]
  · refine smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_inv_mul_iff₀ hδ]
    linarith
  · have h3 : HasDerivAt (fun r => smoothTransition (δ⁻¹ * r - 1))
        (deriv smoothTransition (δ⁻¹ * r - 1) * δ⁻¹) r :=
      HasDerivAt.comp r (h := fun r => δ⁻¹ * r - 1)
        ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        (by simpa using ((hasDerivAt_id r).const_mul δ⁻¹).sub_const 1)
    rw [h3.deriv, mul_comm]
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (smoothTransition.nonneg _)
      (sub_nonneg.2 (smoothTransition.le_one _)))).trans
        (mul_le_mul_of_nonneg_right (smoothTransition_mul_le_deriv _) (by positivity))

/-! ### The form on the solid torus -/

/-- Points of a tube: the position along the curve, the radius and the angle. -/
abbrev TubePoint : Type := ℝ × ℝ × ℝ

/-- The form `2π r² du - ε dt` in the coordinates of the tube. -/
def coreForm (ε : ℝ) (x : TubePoint) : TubePoint [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ TubePoint ℝ (0 : Fin 1)
    ((2 * π * x.2.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      ε • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The values of the form. -/
theorem coreForm_apply (ε : ℝ) (x v : TubePoint) :
    coreForm ε x ![v] = 2 * π * x.2.1 ^ 2 * v.1 - ε * v.2.2 := rfl

/-- The form is smooth. -/
theorem contDiff_coreForm (ε : ℝ) : ContDiff ℝ ∞ (coreForm ε) := by
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TubePoint) (F := ℝ)
    (0 : Fin 1)).contDiff.comp (f := fun x : TubePoint =>
      (2 * π * x.2.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) - _) ?_
  fun_prop

/-- The exterior derivative is `4π r dr ∧ du`. -/
theorem extDeriv_coreForm (ε : ℝ) (x u v : TubePoint) :
    extDeriv (coreForm ε) x ![u, v] = 4 * π * x.2.1 * (u.2.1 * v.1 - v.2.1 * u.1) := by
  have h : ∀ v, HasFDerivAt (fun y => coreForm ε y ![v]) _ x := fun v =>
    ((((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      (x := x)).pow 2).const_mul (2 * π)).mul_const v.1).sub_const (ε * v.2.2)
  refine (congrArg (fun ζ : TubePoint [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, v])
    (congrFun (Manifold.extDeriv_self (coreForm ε)) x)).symm.trans
      ((Manifold.extDeriv_oneForm_apply ((contDiff_coreForm ε).differentiable (by simp) x)
        u v).trans ?_)
  rw [(h _).fderiv, (h _).fderiv]
  simp
  ring

/-- The form on the solid torus that is `2π r² du - ε dt` in polar coordinates. -/
def solidForm (ε : ℝ) (q : ℝ × ℂ) : (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ (0 : Fin 1)
    (-ε • ContinuousLinearMap.fst ℝ ℝ ℂ + (innerSL ℝ).bilinearComp
      (Complex.I • ContinuousLinearMap.snd ℝ ℝ ℂ) (ContinuousLinearMap.snd ℝ ℝ ℂ) q)

/-- The values of the form. -/
theorem solidForm_apply (ε : ℝ) (q v : ℝ × ℂ) :
    solidForm ε q ![v] = -ε * v.1 + inner ℝ (Complex.I * q.2) v.2 := rfl

/-- The form is smooth. -/
theorem contDiff_solidForm (ε : ℝ) : ContDiff ℝ ∞ (solidForm ε) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp (contDiff_const.add (ContinuousLinearMap.contDiff _))

/-- The exterior derivative of the form. -/
theorem extDeriv_solidForm (ε : ℝ) (q u v : ℝ × ℂ) :
    extDeriv (solidForm ε) q ![u, v] =
      inner ℝ (Complex.I * u.2) v.2 - inner ℝ (Complex.I * v.2) u.2 :=
  ContinuousAlternatingMap.extDeriv_ofSubsingleton_add_apply _ _ _ _ _

/-- The point of the new solid torus at a point of the tube: the angle of the tube is the position
along the new core. -/
def solidPoint (x : TubePoint) : ℝ × ℂ := (x.2.2, Manifold.polar (2 * π) (x.2.1, x.1))

/-- The derivative of the point of the new solid torus. -/
def solidPointDeriv (x : TubePoint) : TubePoint →L[ℝ] ℝ × ℂ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((Manifold.polarFDeriv (2 * π) (x.2.1, x.1)).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))))

theorem hasFDerivAt_solidPoint (x : TubePoint) :
    HasFDerivAt solidPoint (solidPointDeriv x) x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk
    (HasFDerivAt.comp (g := Manifold.polar (2 * π)) x (Manifold.hasFDerivAt_polar (2 * π) _)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt)

/-- Off the core the coordinates of the tube are coordinates of the new solid torus. -/
theorem isLocalDiffeomorphAt_solidPoint {x : TubePoint} (hx : x.2.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TubePoint) 𝓘(ℝ, ℝ × ℂ) ∞ solidPoint x := by
  have hs : ContDiff ℝ ∞ solidPoint := (contDiff_snd.comp contDiff_snd).prodMk
    ((Manifold.contDiff_polar (2 * π)).comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst))
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun y => hs.contDiffAt) (hasFDerivAt_solidPoint x) ?_
  obtain ⟨hi, hs⟩ := Manifold.bijective_polarFDeriv (c := 2 * π) (p := (x.2.1, x.1))
    (by positivity) hx
  refine ⟨fun v w h => ?_, fun w => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hi h2)
    exact Prod.ext h4 (Prod.ext h3 h1)
  · obtain ⟨v, hv⟩ := hs w.2
    exact ⟨(v.2, v.1, w.1), Prod.ext rfl hv⟩

/-- In the coordinates of the tube the form on the solid torus is `2π r² du - ε dt`. -/
theorem solidForm_comp_solidPoint (ε : ℝ) (x : TubePoint) :
    (solidForm ε (solidPoint x)).compContinuousLinearMap (solidPointDeriv x) = coreForm ε x := by
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  set e : ℂ := Complex.exp ((2 * π * x.1 : ℝ) * Complex.I)
  have h : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have h1 : e * (v.2.1 + (2 * π * x.2.1 : ℝ) * Complex.I * v.1) *
      starRingEnd ℂ (Complex.I * (x.2.1 * e)) =
        ((2 * π * x.2.1 ^ 2 * v.1 : ℝ) : ℂ) + ((-(x.2.1 * v.2.1) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination (-Complex.I * x.2.1 * (v.2.1 + 2 * π * x.2.1 * Complex.I * v.1)) * h -
      2 * π * x.2.1 ^ 2 * v.1 * Complex.I_sq
  show -ε * v.2.2 + inner ℝ (Complex.I * (x.2.1 * e))
    (e * (v.2.1 + (2 * π * x.2.1 : ℝ) * Complex.I * v.1)) = 2 * π * x.2.1 ^ 2 * v.1 - ε * v.2.2
  rw [Complex.inner, h1, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
  ring

/-! ### Joining the forms -/

/-- The value of `c ∧ dc` on the directions of the coordinates. -/
def tubeVolume (c : TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ) (x : TubePoint) : ℝ :=
  c x ![(1, 0, 0)] * extDeriv c x ![(0, 1, 0), (0, 0, 1)] -
    c x ![(0, 1, 0)] * extDeriv c x ![(1, 0, 0), (0, 0, 1)] +
      c x ![(0, 0, 1)] * extDeriv c x ![(1, 0, 0), (0, 1, 0)]

/-- The form that is `a` for large radii and `2π r² du - ε dt` for small ones. -/
def mixedForm (ε : ℝ) (χ : ℝ → ℝ) (a : TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ) (x : TubePoint) :
    TubePoint [⋀^Fin 1]→L[ℝ] ℝ :=
  χ x.2.1 • a x + (1 - χ x.2.1) • coreForm ε x

variable {ε : ℝ} {χ : ℝ → ℝ} {a : TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values of the exterior derivative are continuous. -/
theorem continuous_extDeriv_apply (ha : ContDiff ℝ ∞ a) (v : Fin 2 → TubePoint) :
    Continuous fun x => extDeriv a x v :=
  (ContinuousAlternatingMap.apply ℝ TubePoint ℝ v).continuous.comp
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ TubePoint ℝ).continuous.comp
      (ha.continuous_fderiv (by simp)))

/-- Off the core the volume of a contact form has one sign. -/
theorem exists_sign (ha : ContDiff ℝ ∞ a) (h : ∀ x, 0 < x.2.1 → tubeVolume a x ≠ 0) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ x, 0 < x.2.1 → 0 < ε * tubeVolume a x := by
  have hc : ∀ v, Continuous fun x => a x v := fun v =>
    (ContinuousAlternatingMap.apply ℝ TubePoint ℝ v).continuous.comp ha.continuous
  have hdc := continuous_extDeriv_apply ha
  have hF : Continuous (tubeVolume a) := by
    unfold tubeVolume
    fun_prop
  have hS : IsPreconnected ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    isPreconnected_univ.prod (isPreconnected_Ioi.prod isPreconnected_univ)
  have key : ∀ x y : TubePoint, 0 < x.2.1 → 0 < y.2.1 → tubeVolume a x < 0 →
      ¬ 0 < tubeVolume a y := fun x y hx hy h1 h2 => by
    obtain ⟨z, hz, hz0⟩ := hS.intermediate_value (a := x) (b := y) ⟨trivial, hx, trivial⟩
      ⟨trivial, hy, trivial⟩ hF.continuousOn ⟨h1.le, h2.le⟩
    exact h z hz.2.1 hz0
  rcases (h (0, 1, 0) one_pos).lt_or_gt with h0 | h0
  · refine ⟨-1, by norm_num, fun x hx => ?_⟩
    have := (h x hx).lt_or_gt.resolve_right (key _ x one_pos hx h0)
    exact mul_pos_of_neg_of_neg (by norm_num) this
  · refine ⟨1, by norm_num, fun x hx => ?_⟩
    have := (h x hx).lt_or_gt.resolve_left fun h1 => key x _ hx one_pos h1 h0
    exact mul_pos zero_lt_one this

/-- The mixed form is smooth. -/
theorem contDiff_mixedForm (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (mixedForm ε χ a) := by
  have h : ContDiff ℝ ∞ fun x : TubePoint => χ x.2.1 := hχ.comp (contDiff_fst.comp contDiff_snd)
  exact (h.smul ha).add ((contDiff_const.sub h).smul (contDiff_coreForm ε))

/-- The exterior derivative of the mixed form. -/
theorem extDeriv_mixedForm (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) (x u v : TubePoint) :
    extDeriv (mixedForm ε χ a) x ![u, v] =
      χ x.2.1 * extDeriv a x ![u, v] + (1 - χ x.2.1) * extDeriv (coreForm ε) x ![u, v] +
        deriv χ x.2.1 * (u.2.1 * (a x ![v] - coreForm ε x ![v]) -
          v.2.1 * (a x ![u] - coreForm ε x ![u])) := by
  have h1 : HasFDerivAt (fun y : TubePoint => χ y.2.1) _ x :=
    HasDerivAt.comp_hasFDerivAt x (hχ.differentiable (by simp) x.2.1).hasDerivAt
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (mixedForm ε χ a) _ x :=
    (h1.smul (ha.differentiable (by simp) x).hasFDerivAt).add
      ((h1.const_sub 1).smul ((contDiff_coreForm ε).differentiable (by simp) x).hasFDerivAt)
  have h3 : ∀ c : TubePoint → TubePoint [⋀^Fin 1]→L[ℝ] ℝ, extDeriv c x ![u, v] =
      fderiv ℝ c x u ![v] - fderiv ℝ c x v ![u] := fun c => by
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ]
  rw [h3, h3, h3, h2.fderiv]
  simp
  ring

/-- The volume of the mixed form. -/
theorem mul_tubeVolume_mixedForm (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) (hε : ε ^ 2 = 1)
    (x : TubePoint) : ε * tubeVolume (mixedForm ε χ a) x =
      χ x.2.1 ^ 2 * (ε * tubeVolume a x) + (1 - χ x.2.1) ^ 2 * (4 * π * x.2.1) +
      χ x.2.1 * (1 - χ x.2.1) * (2 * π * ε * x.2.1 ^ 2 *
        extDeriv a x ![(0, 1, 0), (0, 0, 1)] - 4 * π * ε * x.2.1 * a x ![(0, 0, 1)] -
          extDeriv a x ![(1, 0, 0), (0, 1, 0)]) +
      deriv χ x.2.1 * (a x ![(1, 0, 0)] + 2 * π * ε * x.2.1 ^ 2 * a x ![(0, 0, 1)]) := by
  have hm : ∀ v, mixedForm ε χ a x v = χ x.2.1 * a x v + (1 - χ x.2.1) * coreForm ε x v :=
    fun v => rfl
  simp only [tubeVolume, extDeriv_mixedForm hχ ha, hm, coreForm_apply, extDeriv_coreForm]
  linear_combination ((1 - χ x.2.1) ^ 2 * (4 * π * x.2.1) - χ x.2.1 * (1 - χ x.2.1) *
    extDeriv a x ![(1, 0, 0), (0, 1, 0)] + deriv χ x.2.1 * a x ![(1, 0, 0)]) * hε

/-- **Contact forms on a tube.** A contact form that is positive along a curve can be joined to
`2π r² du - ε dt` near the curve through contact forms. -/
theorem exists_mixedForm (ha : ContDiff ℝ ∞ a) (hε : ε ^ 2 = 1)
    (h0 : ∀ u t, 0 < a (u, 0, t) ![(1, 0, 0)]) (hv : ∀ x, 0 < x.2.1 → 0 < ε * tubeVolume a x) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∃ δ > 0, ∀ r ≤ δ, χ r = 0) ∧ (∃ ρ, ∀ r, ρ ≤ r → χ r = 1) ∧
      ∀ x, x.1 ∈ Icc (0 : ℝ) 1 → x.2.2 ∈ Icc (0 : ℝ) 1 → 0 < x.2.1 →
        tubeVolume (mixedForm ε χ a) x ≠ 0 := by
  have hc : ∀ v, Continuous fun x => a x v := fun v =>
    (ContinuousAlternatingMap.apply ℝ TubePoint ℝ v).continuous.comp ha.continuous
  have hdc := continuous_extDeriv_apply ha
  set H : TubePoint → ℝ := fun x =>
    a x ![(1, 0, 0)] + 2 * π * ε * x.2.1 ^ 2 * a x ![(0, 0, 1)] with hH
  set G : TubePoint → ℝ := fun x => 2 * π * ε * x.2.1 ^ 2 *
    extDeriv a x ![(0, 1, 0), (0, 0, 1)] - 4 * π * ε * x.2.1 * a x ![(0, 0, 1)] -
      extDeriv a x ![(1, 0, 0), (0, 1, 0)]
  have hHc : Continuous H := by fun_prop
  have hGc : Continuous G := by fun_prop
  obtain ⟨ρ, hρ, hpos⟩ : ∃ ρ > 0, ∀ r ∈ Icc 0 ρ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      0 < H (p.1, r, p.2) := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < H (p.1, r, p.2) := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        (P := fun r p => 0 < H (p.1, r, p.2)) fun p _ => ?_
      have h2 : Continuous fun z : ℝ × ℝ × ℝ => H (z.2.1, z.1, z.2.2) := by fun_prop
      exact h2.continuousAt.eventually (lt_mem_nhds (by simpa [hH] using h0 p.1 p.2))
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
    exact ⟨ρ, hρ, fun r hr => h (by simpa [abs_of_nonneg hr.1] using hr.2)⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 ρ ×ˢ Icc (0 : ℝ) 1) (f := fun x => G x / H x)
      (hGc.continuousOn.div hHc.continuousOn fun x hx => (hpos x.2.1 hx.2.1 (x.1, x.2.2)
        ⟨hx.1, hx.2.2⟩).ne')
  obtain ⟨χ, hχ, hδ, h1, h01, hd⟩ := exists_step K hρ
  refine ⟨χ, hχ, hδ, ⟨ρ, h1⟩, fun x hu ht hr h => ?_⟩
  have e := mul_tubeVolume_mixedForm hχ ha hε x
  rw [h, mul_zero] at e
  have hva := hv x hr
  obtain ⟨hχ0, hχ1⟩ := h01 x.2.1
  have h2 : 0 ≤ χ x.2.1 * (1 - χ x.2.1) * G x + deriv χ x.2.1 * H x := by
    rcases le_or_gt x.2.1 ρ with hle | hlt
    · have hH0 : 0 < H x := hpos x.2.1 ⟨hr.le, hle⟩ (x.1, x.2.2) ⟨hu, ht⟩
      have h3 := (abs_le.1 (hK x ⟨hu, ⟨hr.le, hle⟩, ht⟩)).1
      rw [le_div_iff₀ hH0] at h3
      have h4 := mul_le_mul_of_nonneg_right (hd x.2.1) hH0.le
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hχ0 (sub_nonneg.2 hχ1))
      linarith
    · have h3 : χ =ᶠ[𝓝 x.2.1] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hlt] with r hr using h1 r hr.le
      rw [h3.deriv_eq, h3.self_of_nhds]
      simp
  have h3 : 0 < χ x.2.1 ^ 2 * (ε * tubeVolume a x) + (1 - χ x.2.1) ^ 2 * (4 * π * x.2.1) := by
    rcases hχ0.eq_or_lt with h | h
    · rw [← h]
      have : 0 < 4 * π * x.2.1 := by positivity
      simpa using this
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  linarith

end GaugeAnalysis.ContactSurgery
