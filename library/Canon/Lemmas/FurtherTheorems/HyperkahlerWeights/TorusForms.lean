import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.SemiFlat
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Constant forms on a complex torus

The forms `∂̄ψ` on the complex torus of dimension two have mean zero, so a constant form of type
`(0, 2)` is exact only if it is zero.

* `FurtherTheorems.HyperkahlerWeights.TorusForms.eq_zero_of_dolbeault_eq`: this fact.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Manifold RozanskyWitten FurtherTheorems.HyperkahlerWeights.SemiFlat
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights.TorusForms

/-- The derivative of a function on a compact group along a one-parameter subgroup has integral
zero. -/
theorem integral_eq_zero_of_hasDerivAt {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousAdd G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddLeftInvariant] {f f' : G → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (γ : ℝ →+ G)
    (h : ∀ x, HasDerivAt (fun t => f (γ t + x)) (f' x) 0) : ∫ x, f' x ∂μ = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf'.continuousOn
  have h1 : ∀ x t, HasDerivAt (fun s => f (γ s + x)) (f' (γ t + x)) t := fun x t => by
    have h2 := HasDerivAt.comp_sub_const t t (by simpa using h (γ t + x))
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [← add_assoc]
  have h2 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := univ) (x₀ := (0 : ℝ))
    (F := fun t x => f (γ t + x)) (F' := fun t x => f' (γ t + x)) (bound := fun _ => C)
    univ_mem (Eventually.of_forall fun t => (by fun_prop : Continuous fun x =>
      f (γ t + x)).aestronglyMeasurable) ((by fun_prop : Continuous fun x =>
      f (γ 0 + x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (by fun_prop : Continuous fun x => f' (γ 0 + x)).aestronglyMeasurable
      (Eventually.of_forall fun x t _ => hC _ (mem_univ _))
      (integrable_const C) (Eventually.of_forall fun x t _ => h1 x t)).2
  have h3 : (fun t => ∫ x, f (γ t + x) ∂μ) = fun _ => ∫ x, f x ∂μ :=
    funext fun t => integral_add_left_eq_self f (γ t)
  rw [h3] at h2
  simpa using h2.unique (hasDerivAt_const _ _)

/-- The group underlying the complex torus. -/
abbrev Circles : Type := Fin 2 → AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The covering projection as a homomorphism. -/
def projHom : Coord 2 →+ Circles where
  toFun := TwoTorus.proj
  map_zero' := by ext i <;> simp [TwoTorus.proj]
  map_add' u v := by
    funext i
    exact Prod.ext (by simp [TwoTorus.proj]; rfl) (by simp [TwoTorus.proj]; rfl)

/-- A one-form on the torus, read on the plane. -/
def onPlane (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ) :
    Coord 2 → Coord 2 [⋀^Fin 1]→L[ℝ] ℂ := fun z => ψ (TwoTorus.proj z)

theorem form_eqOn (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
    (x : TwoTorus) : EqOn (formInChartB 𝓘(ℝ, Coord 2) x ψ) (onPlane ψ)
      (extChartAt 𝓘(ℝ, Coord 2) x).target := fun z hz => by
  have hz' : (chartAt (Coord 2) x).symm z ∈ (chartAt (Coord 2) x).source :=
    (chartAt (Coord 2) x).map_target (by simpa using hz)
  have h1 : (chartAt (Coord 2) x).symm z = TwoTorus.proj z := TwoTorus.extChartAt_symm_apply x z
  refine ContinuousAlternatingMap.ext fun v => ?_
  show ψ ((chartAt (Coord 2) x).symm z) (fun i => tangentCoordChange 𝓘(ℝ, Coord 2) x
    ((chartAt (Coord 2) x).symm z) ((chartAt (Coord 2) x).symm z) (v i)) = ψ (TwoTorus.proj z) v
  rw [hasTranslationAtlas_torus.tangentCoordChange_eq hz' (mem_chart_source _ _), h1]
  rfl

theorem exists_mem_target (z : Coord 2) : ∃ c ∈ (extChartAt 𝓘(ℝ, Coord 2) (TwoTorus.proj z)).target,
    TwoTorus.proj c = TwoTorus.proj z := by
  refine ⟨extChartAt 𝓘(ℝ, Coord 2) (TwoTorus.proj z) (TwoTorus.proj z), mem_extChartAt_target _, ?_⟩
  exact (TwoTorus.extChartAt_symm_apply _ _).symm.trans (extChartAt_to_inv (I := 𝓘(ℝ, Coord 2)) _)

/-- The form on the plane at two points over one point of the torus. -/
theorem onPlane_eq (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
    {z c : Coord 2} (h : TwoTorus.proj z = TwoTorus.proj c) : onPlane ψ z = onPlane ψ c :=
  congrArg (fun q => (show Coord 2 [⋀^Fin 1]→L[ℝ] ℂ from ψ q)) h

/-- The form on the plane is periodic. -/
theorem onPlane_translate (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
    {z c : Coord 2} (h : TwoTorus.proj z = TwoTorus.proj c) :
    (fun w => onPlane ψ (w + (c - z))) = onPlane ψ :=
  funext fun w => onPlane_eq ψ (TwoTorus.proj_translate h w)

/-- The form on the plane is smooth. -/
theorem contDiff_onPlane {ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hψ : IsSmoothForm 𝓘(ℝ, Coord 2) ψ) : ContDiff ℝ ∞ (onPlane ψ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  obtain ⟨c, hc, hcz⟩ := exists_mem_target z
  have h1 : ContDiffAt ℝ ∞ (onPlane ψ) c := ((hψ (TwoTorus.proj z)).congr fun _ hw =>
    (form_eqOn ψ (TwoTorus.proj z) hw).symm).contDiffAt
      ((isOpen_extChartAt_target (TwoTorus.proj z)).mem_nhds hc)
  rw [← onPlane_translate ψ hcz.symm]
  exact ContDiffAt.comp (g := onPlane ψ) (f := fun w => w + (c - z)) z
    (by rwa [add_sub_cancel]) (contDiffAt_id.add contDiffAt_const)

/-- The derivative of the form on the plane is periodic. -/
theorem fderiv_onPlane_eq (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
    {z c : Coord 2} (h : TwoTorus.proj z = TwoTorus.proj c) :
    fderiv ℝ (onPlane ψ) z = fderiv ℝ (onPlane ψ) c := by
  conv_lhs => rw [← onPlane_translate ψ h]
  rw [fderiv_comp_add_right, add_sub_cancel]

/-- The exterior derivative on the torus, read on the plane. -/
theorem extDeriv_apply (ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ)
    (z u v : Coord 2) :
    (show Coord 2 [⋀^Fin 2]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, Coord 2) ψ (TwoTorus.proj z)) ![u, v] =
      fderiv ℝ (onPlane ψ) z u (fun _ => v) - fderiv ℝ (onPlane ψ) z v (fun _ => u) := by
  set x := TwoTorus.proj z
  set c := extChartAt 𝓘(ℝ, Coord 2) x x
  have hc : TwoTorus.proj c = TwoTorus.proj z :=
    (TwoTorus.extChartAt_symm_apply _ _).symm.trans (extChartAt_to_inv (I := 𝓘(ℝ, Coord 2)) _)
  have h2 : formInChartB 𝓘(ℝ, Coord 2) x ψ =ᶠ[𝓝 c] onPlane ψ :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      (form_eqOn ψ x)
  change extDerivWithin (formInChartB 𝓘(ℝ, Coord 2) x ψ) (range 𝓘(ℝ, Coord 2)) c ![u, v] = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, h2.extDeriv_eq,
    ← fderiv_onPlane_eq ψ hc]
  simp only [_root_.extDeriv]
  refine (ContinuousAlternatingMap.alternatizeUncurryFin_apply _ ![u, v]).trans ?_
  have e0 : Fin.removeNth 0 ![u, v] = fun _ => v := funext fun i => by fin_cases i; rfl
  have e1 : Fin.removeNth 1 ![u, v] = fun _ => u := funext fun i => by fin_cases i; rfl
  rw [Fin.sum_univ_two, e0, e1]
  simp [sub_eq_add_neg]

theorem isQuotientMap_proj : IsQuotientMap projHom :=
  TwoTorus.isLocalHomeomorph_proj.isOpenMap.isQuotientMap TwoTorus.isLocalHomeomorph_proj.continuous
    TwoTorus.proj_lift.surjective

/-- The derivative of a coefficient of a smooth one-form has mean zero. -/
theorem exists_deriv {ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hψ : IsSmoothForm 𝓘(ℝ, Coord 2) ψ) (u v : Coord 2) :
    ∃ f : Circles → ℂ, Continuous f ∧ (∀ z, f (projHom z) = fderiv ℝ (onPlane ψ) z u (fun _ => v)) ∧
      ∫ x, f x ∂Measure.addHaar = 0 := by
  have hd := contDiff_onPlane hψ
  have hf : ∀ z, fderiv ℝ (onPlane ψ) (TwoTorus.lift (projHom z)) = fderiv ℝ (onPlane ψ) z :=
    fun z => fderiv_onPlane_eq ψ (TwoTorus.proj_lift _)
  have h1 : Continuous fun x : Circles =>
      fderiv ℝ (onPlane ψ) (TwoTorus.lift x) u (fun _ => v) := by
    refine isQuotientMap_proj.continuous_iff.2 ?_
    have h := (hd.continuous_fderiv (by simp)).clm_apply (continuous_const (y := u))
    refine ((ContinuousAlternatingMap.apply ℝ (Coord 2) ℂ (fun _ : Fin 1 => v)).continuous.comp
      h).congr fun z => ?_
    simp [hf]
  have h2 : Continuous fun x : Circles => onPlane ψ (TwoTorus.lift x) (fun _ => v) := by
    refine isQuotientMap_proj.continuous_iff.2 ?_
    refine ((ContinuousAlternatingMap.apply ℝ (Coord 2) ℂ (fun _ : Fin 1 => v)).continuous.comp
      hd.continuous).congr fun z => ?_
    exact congrArg (fun T : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ => T fun _ => v)
      (onPlane_eq ψ (TwoTorus.proj_lift (projHom z)).symm)
  refine ⟨_, h1, fun z => by rw [hf], integral_eq_zero_of_hasDerivAt _ h2 h1
    (projHom.comp (LinearMap.toSpanSingleton ℝ (Coord 2) u).toAddMonoidHom) fun x => ?_⟩
  have h3 : HasDerivAt (fun t : ℝ => onPlane ψ (t • u + TwoTorus.lift x))
      (fderiv ℝ (onPlane ψ) (TwoTorus.lift x) u) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => t • u + TwoTorus.lift x) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).add_const (TwoTorus.lift x)
    have h5 := (hd.differentiable (by simp) ((0 : ℝ) • u + TwoTorus.lift x)).hasFDerivAt
    have h6 := h5.comp_hasDerivAt (0 : ℝ) h4
    rw [zero_smul, zero_add] at h6
    exact h6
  have h6 := ((ContinuousAlternatingMap.apply ℝ (Coord 2) ℂ
    (fun _ : Fin 1 => v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  refine h6.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  refine congrArg (fun T : Coord 2 [⋀^Fin 1]→L[ℝ] ℂ => T fun _ => v) (onPlane_eq ψ ?_)
  exact (TwoTorus.proj_lift _).trans ((congrArg (projHom (t • u) + ·)
    (TwoTorus.proj_lift x).symm).trans (projHom.map_add (t • u) (TwoTorus.lift x)).symm)

/-- The form `∂̄ψ` of a smooth form of type `(0, 1)` on the torus is constant only if it is zero. -/
theorem eq_zero_of_dolbeault_eq {ψ : (x : TwoTorus) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hψ : ψ ∈ antilinearForms (Coord 2) TwoTorus 1) {η : Coord 2 [⋀^Fin 2]→L[ℝ] ℂ}
    (h : dolbeault ψ = fun _ => η) : η = 0 := by
  have hψ' : IsSmoothForm 𝓘(ℝ, Coord 2) (rotateForm (-I) ψ) := by
    rw [rotateForm_neg_I hψ.2]
    exact ((antilinearForms (Coord 2) TwoTorus 1).smul_mem _ hψ).1
  refine ContinuousAlternatingMap.ext fun w => ?_
  obtain ⟨f, hf, hf', hf0⟩ := exists_deriv hψ.1 (w 0) (w 1)
  obtain ⟨g, hg, hg', hg0⟩ := exists_deriv hψ.1 (w 1) (w 0)
  obtain ⟨p, hp, hp', hp0⟩ := exists_deriv hψ' (I • w 0) (I • w 1)
  obtain ⟨q, hq, hq', hq0⟩ := exists_deriv hψ' (I • w 1) (I • w 0)
  have hw : w = ![w 0, w 1] := funext fun i => by fin_cases i <;> rfl
  have key : ∀ x, η w = 2⁻¹ * ((f x - g x) + I * (p x - q x)) := fun x => by
    obtain ⟨z, rfl⟩ := isQuotientMap_proj.surjective x
    rw [hf', hg', hp', hq', ← extDeriv_apply, ← extDeriv_apply, ← hw]
    have h1 := congrArg (fun T : Coord 2 [⋀^Fin 2]→L[ℝ] ℂ => T w) (congrFun h (TwoTorus.proj z))
    have h2 : (![I • w 0, I • w 1] : Fin 2 → Coord 2) = fun l => I • w l :=
      funext fun i => by fin_cases i <;> rfl
    rw [h2]
    exact h1.symm
  have hi : ∀ {k : Circles → ℂ}, Continuous k → Integrable k Measure.addHaar := fun hk =>
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ x, (f x - g x) ∂Measure.addHaar = 0 := by
    rw [integral_sub (hi hf) (hi hg), hf0, hg0, sub_zero]
  have e2 : ∫ x, I * (p x - q x) ∂Measure.addHaar = 0 := by
    rw [integral_const_mul, integral_sub (hi hp) (hi hq), hp0, hq0, sub_zero, mul_zero]
  have h2 : ∫ _ : Circles, η w ∂Measure.addHaar = 0 := by
    rw [integral_congr_ae (Eventually.of_forall key), integral_const_mul,
      integral_add (f := fun x => f x - g x) (g := fun x => I * (p x - q x))
        ((hi hf).sub (hi hg)) (((hi hp).sub (hi hq)).const_mul I), e1, e2, add_zero, mul_zero]
  rw [integral_const] at h2
  exact (smul_eq_zero.1 h2).resolve_left (ENNReal.toReal_ne_zero.2
    ⟨isOpen_univ.measure_ne_zero _ univ_nonempty, measure_ne_top _ _⟩)

end FurtherTheorems.HyperkahlerWeights.TorusForms
