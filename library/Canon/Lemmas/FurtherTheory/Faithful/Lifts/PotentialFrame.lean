/-
Frames of the line bundle of a circle bundle with a given connection form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.ParametricIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.GlobalLift
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic

/-!
# Frames with a given connection form

A one-form on the base of a circle bundle with connection that has the curvature of the bundle is
locally the connection form of a frame of the associated line bundle.

## Main definition

* `FurtherTheory.Faithful.frameSection`: the section of the line bundle with given values on a
  section of the circle bundle.

## Main results

* `FurtherTheory.Faithful.exists_primitive_family`: primitives of closed one-forms with a parameter.
* `FurtherTheory.Faithful.IsCircleConnection.covDeriv_frameSection`: the covariant derivative.
* `FurtherTheory.Faithful.IsCircleConnection.exists_potentialFrame`: the frames.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E T : Type} {F P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **Primitives of closed one-forms on a ball** that depend smoothly on a parameter. -/
theorem exists_primitive_family {γ : T × E → E →L[ℝ] ℂ} {U : Set T} {x₀ : E} {r : ℝ}
    (hγ : ∀ z ∈ U, ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ ∞ γ (z, x))
    (hd : ∀ z ∈ U, ∀ x ∈ Metric.ball x₀ r, ∀ u v,
      fderiv ℝ (fun x => γ (z, x)) x u v = fderiv ℝ (fun x => γ (z, x)) x v u) :
    ∃ H : T × E → ℂ, ∀ z ∈ U, ∀ x ∈ Metric.ball x₀ r,
      ContDiffAt ℝ ∞ H (z, x) ∧ HasFDerivAt (fun x => H (z, x)) (γ (z, x)) x := by
  have hb : ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x - x₀) ∈ Metric.ball x₀ r :=
    fun x hx t ht => (convex_ball x₀ r).add_smul_sub_mem
      (Metric.mem_ball_self (Metric.pos_of_mem_ball hx)) hx ht
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, γ (y.1, x₀ + t • (y.2 - x₀)) (y.2 - x₀), fun z hz x hx =>
    ⟨?_, ?_⟩⟩
  · refine contDiffAt_integral (f := fun y : (T × E) × ℝ =>
      γ (y.1.1, x₀ + y.2 • (y.1.2 - x₀)) (y.1.2 - x₀)) fun t ht => ?_
    exact (ContDiffAt.comp ((z, x), t) (hγ z hz _ (hb x hx t ht)) (by fun_prop)).clm_apply
      (by fun_prop)
  · have hγz : ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ ∞ (fun x => γ (z, x)) x := fun x hx =>
      ContDiffAt.comp x (hγ z hz x hx) (by fun_prop)
    obtain ⟨H, hH⟩ := (convex_ball x₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
      Metric.isOpen_ball (fun x hx => ((hγz x hx).differentiableAt
        (by simp)).differentiableWithinAt) (hd z hz)
    refine ((hH x hx).sub_const (H x₀)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => H (x₀ + t • (y - x₀))) (a := 0) (b := 1)
      (f' := fun t => γ (z, x₀ + t • (y - x₀)) (y - x₀)) (fun t ht => ?_) ?_
    · rw [h1]
      simp
    · rw [uIcc_of_le zero_le_one] at ht
      have h2 : HasDerivAt (fun t : ℝ => x₀ + t • (y - x₀)) (y - x₀) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x₀)).const_add x₀
      exact (hH _ (hb y hy t ht)).comp_hasDerivAt t h2
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
      exact (((hγz _ (hb y hy t ht)).continuousAt.comp (f := fun t : ℝ => x₀ + t • (y - x₀))
        (by fun_prop)).clm_apply continuousAt_const).continuousWithinAt

variable [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P]
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

/-- The section of the line bundle with the values `w` on the section `σ` of the circle bundle. -/
def frameSection (π : P → M) (σ : M → P) (w : M → ℂ) (p : P) : ℂ :=
  w (π p) * ((circlePhase (σ (π p)) p)⁻¹ : Circle)

namespace IsCircleConnection

variable (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The phase of a rotated point. -/
theorem circlePhase_eq {p q : P} {c : Circle} (hc : c • p = q) : circlePhase p q = c := by
  have h1 : (c⁻¹ * circlePhase p q) • p = p := by
    rw [mul_smul, circlePhase_smul ⟨c, hc⟩, inv_smul_eq_iff, hc]
  exact (inv_mul_eq_one.1 (h.eq_one_of_smul_eq _ _ h1)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The section has weight one. -/
theorem frameSection_smul_mul {σ : M → P} {p : P} (hp : π (σ (π p)) = π p) (w : M → ℂ)
    (c : Circle) : frameSection π σ w (c • p) * c = frameSection π σ w p := by
  obtain ⟨b, hb⟩ := (h.proj_eq_iff_smul _ _).1 hp
  rw [frameSection, frameSection, h.proj_smul, h.circlePhase_eq hb,
    h.circlePhase_eq (c := c * b) (by rw [mul_smul, hb]), mul_assoc, ← Circle.coe_mul, mul_inv_rev,
    inv_mul_cancel_right]

/-- **The covariant derivative of the section** with given values on a section of the circle
bundle. -/
theorem covDeriv_frameSection (hd : finrank ℝ F = finrank ℝ E + 1) {σ : M → P} {w : M → ℂ} {p : P}
    (hσ : ∀ᶠ m in 𝓝 (π p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ m ∧ π (σ m) = m)
    (hw : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ w (π p)) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (frameSection π σ w) p ∧ ∀ (v : F) (b : ℂ),
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) w (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) =
        (b - θ (σ (π p)) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ (π p)
          (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)) * Complex.I) * w (π p) →
      covDeriv 𝓘(ℝ, F) θ 1 (frameSection π σ w) p v = b * frameSection π σ w p := by
  have hπt : Tendsto π (𝓝 p) (𝓝 (π p)) := h.contMDiff_proj.continuous.tendsto p
  have hπp := h.contMDiff_proj.mdifferentiableAt (by simp) (x := p)
  obtain ⟨a, ha, has⟩ := h.exists_angle hd (J := 𝓘(ℝ, F)) (σ := fun q => σ (π q))
    (σ' := fun q => q) (x₀ := p) (by
      filter_upwards [hπt.eventually hσ] with q hq
      exact hq.1.comp q h.contMDiff_proj.contMDiffAt) (Eventually.of_forall fun q => contMDiffAt_id)
    (by filter_upwards [hπt.eventually hσ] with q hq using hq.2)
  have ha0 := ha.self_of_nhds
  set g : ℝ → ℂ := fun t => Complex.exp (-(t * Complex.I)) with hg
  have hgs : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp
  have hgd : HasDerivAt g (-Complex.I * g (a p)) (a p) := by
    have := (((hasDerivAt_id (a p)).ofReal_comp.mul_const Complex.I).neg).cexp
    simpa [hg, mul_comm] using this
  have h1 : frameSection π σ w =ᶠ[𝓝 p] (w ∘ π) * (g ∘ a) := by
    filter_upwards [has] with q hq
    rw [frameSection, h.circlePhase_eq hq, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      ← Circle.exp_neg, Circle.coe_exp, hg]
    push_cast
    ring_nf
  have hwπ : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (w ∘ π) p := hw.comp p h.contMDiff_proj.contMDiffAt
  have hga : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (g ∘ a) p := hgs.contMDiff.contMDiffAt.comp p ha0
  refine ⟨(contDiff_mul.contMDiff.contMDiffAt.comp p (hwπ.prodMk_space hga)).congr_of_eventuallyEq
    h1, fun v b hb => ?_⟩
  have hσp := hσ.self_of_nhds.1
  -- the connection form in terms of the angle
  have h2 : θ p v = rawDeriv 𝓘(ℝ, F) 𝓘(ℝ) a p v + θ (σ (π p))
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)) := by
    have e1 := (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, F)) has v).symm.trans
      (h.form_smul (ha0.mdifferentiableAt (by simp))
        ((hσp.comp p h.contMDiff_proj.contMDiffAt).mdifferentiableAt (by simp)) v)
    have e2 := congrArg (θ p) (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, F)) (x := p)) v)
    have e3 := congrArg (θ (σ (π p))) (DFunLike.congr_fun
      ((hσp.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hπp.hasMFDerivAt).mfderiv v)
    exact e2.symm.trans (e1.trans (congrArg (_ + ·) e3))
  have h3 : covDeriv 𝓘(ℝ, F) θ 0 (w ∘ π) p v =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) w (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) := by
    have e1 := DFunLike.congr_fun
      ((hw.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hπp.hasMFDerivAt).mfderiv v
    rw [covDeriv, Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
    exact e1
  have h4 : covDeriv 𝓘(ℝ, F) θ 1 (g ∘ a) p v = θ (σ (π p))
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)) * Complex.I *
        g (a p) := by
    have e1 : (id (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) (g ∘ a) p v) : ℂ) =
        rawDeriv 𝓘(ℝ, F) 𝓘(ℝ) a p v • (-Complex.I * g (a p)) := DFunLike.congr_fun
      (hgd.hasFDerivAt.hasMFDerivAt.comp p (ha0.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
    rw [covDeriv, e1, h2, Function.comp_apply, Complex.real_smul]
    push_cast
    ring
  have h5 : covDeriv 𝓘(ℝ, F) θ 1 (frameSection π σ w) p v =
      covDeriv 𝓘(ℝ, F) θ (0 + 1) ((w ∘ π) * (g ∘ a)) p v := by
    rw [covDeriv, covDeriv, h1.mfderiv_eq, h1.self_of_nhds]
  rw [h5, covDeriv_mul θ 0 1 (hwπ.mdifferentiableAt (by simp)) (hga.mdifferentiableAt (by simp)),
    h3, h4, hb, h1.self_of_nhds]
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

/-- **Frames with given connection forms.**  Let `f` parametrise the base near `f x₀`, and let
`β z` be one-forms on the base, with the pullbacks `a (z, x)` along `f`, that have the curvature of
the bundle.  Then near `f x₀` they are the connection forms of frames of the line bundle, which are
smooth in the point and the parameter `z` together. -/
theorem exists_potentialFrame [T2Space P] (hd : finrank ℝ F = finrank ℝ E + 1)
    (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {f : E → M} {x₀ : E} (hf : ∀ᶠ x in 𝓝 x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x)
    (hf₀ : Function.Bijective (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) f x₀)) {U : Set T} {β : T → M → E → ℂ}
    {a : T × E → E →L[ℝ] ℂ} (ha : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ContDiffAt ℝ ∞ a (z, x))
    (haβ : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ∀ v, a (z, x) v = β z (f x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v))
    (hda : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fun x => a (z, x)) x u v - fderiv ℝ (fun x => a (z, x)) x v u =
        -(2 * Real.pi * Complex.I) * pullTwoForm Ω f x u v) :
    ∃ s : T → P → ℂ, ∀ᶠ m in 𝓝 (f x₀), ∀ p, π p = m → ∀ z ∈ U,
      s z p ≠ 0 ∧ (∀ c : Circle, s z (c • p) * c = s z p) ∧
        ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℂ) ∞ (fun y : T × P => s y.1 y.2) (z, p) ∧
          ∀ v, covDeriv 𝓘(ℝ, F) θ 1 (s z) p v =
            β z m (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) * s z p := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨p₀, hp₀⟩ := hπ (f x₀)
  obtain ⟨σ, -, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p₀)
  rw [hp₀] at hσ hπσ
  obtain ⟨G, hG0, -, hG⟩ := exists_smoothInverse_mfderiv hf hf₀
  have hft : Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := hf.self_of_nhds.continuousAt
  have hGt : Tendsto G (𝓝 (f x₀)) (𝓝 x₀) := by
    simpa only [hG0] using hG.self_of_nhds.2.continuousAt.tendsto
  have hτ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (σ ∘ f) x := by
    filter_upwards [hf, hft.eventually hσ] with x hx hx' using hx'.comp x hx
  -- the difference of the two connection forms is closed
  set L : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℂ :=
    ContinuousLinearMap.compL ℝ E ℝ ℂ (.toSpanSingleton ℝ Complex.I) with hL
  have hLv : ∀ α v, L α v = α v * Complex.I := fun α v => by simp [hL]
  set γ : T × E → E →L[ℝ] ℂ := fun y => a y - L (pullForm θ (σ ∘ f) y.2) with hγ
  have hγs : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ContDiffAt ℝ ∞ γ (z, x) := by
    filter_upwards [ha, hτ.eventually_nhds] with x hx hx' z hz
    exact (hx z hz).sub (L.contDiff.contDiffAt.comp (z, x)
      (ContDiffAt.comp (z, x) (contDiffAt_pullForm h.contMDiff_form hx') contDiffAt_snd))
  have hγd : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ U, ∀ u v,
      fderiv ℝ (fun x => γ (z, x)) x u v = fderiv ℝ (fun x => γ (z, x)) x v u := by
    filter_upwards [ha, hτ.eventually_nhds, hda, hf, (hft.eventually hπσ).eventually_nhds]
      with x hx hx' hxd hxf hxπ z hz u v
    have e0 : DifferentiableAt ℝ (fun x => a (z, x)) x :=
      ((hx z hz).differentiableAt (by simp)).comp x (by fun_prop)
    have e1 := (contDiffAt_pullForm h.contMDiff_form hx').differentiableAt (by simp)
    have e2 : ∀ u v, fderiv ℝ (fun x => γ (z, x)) x u v = fderiv ℝ (fun x => a (z, x)) x u v -
        fderiv ℝ (pullForm θ (σ ∘ f)) x u v * Complex.I := fun u v => by
      have e2 : HasFDerivAt (fun x => γ (z, x)) _ x :=
        e0.hasFDerivAt.sub (L.hasFDerivAt.comp x e1.hasFDerivAt)
      rw [e2.fderiv]
      simp [hLv]
    have e3 := fderiv_pullForm_sub_of_map h.contMDiff_form hΩ hx' u v
    have e4 : π ∘ σ ∘ f =ᶠ[𝓝 x] f := hxπ
    rw [pullTwoForm_proj (h.contMDiff_proj.mdifferentiableAt (by simp))
      (hx'.self_of_nhds.mdifferentiableAt (by simp)), pullTwoForm_congr e4] at e3
    have e5 := congrArg (fun t : ℝ => (t : ℂ) * Complex.I) e3
    push_cast at e5
    rw [e2, e2, ← sub_eq_zero]
    linear_combination hxd z hz u v - e5
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hγs.and hγd)
  obtain ⟨H, hH⟩ := exists_primitive_family (fun z hz x hx => (hball x hx).1 z hz)
    fun z hz x hx => (hball x hx).2 z hz
  set w : T → M → ℂ := fun z m => Complex.exp (H (z, G m)) with hw
  refine ⟨fun z => frameSection π σ (w z), ?_⟩
  filter_upwards [(hσ.and hπσ).eventually_nhds, hG.eventually_nhds,
    hGt.eventually (Metric.ball_mem_nhds x₀ hr), hGt.eventually hτ, hGt.eventually hf,
    hGt.eventually haβ] with m hm hmG hmr hmτ hmf hmβ
  rintro p rfl z hz
  have hGm := hmG.self_of_nhds
  have hHm := hH z hz _ hmr
  have hwm : ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞ (fun y : T × M => w y.1 y.2)
      (z, π p) := ContMDiffAt.comp (g := fun y : T × E => Complex.exp (H y)) (z, π p)
    hHm.1.cexp.contMDiffAt (contMDiffAt_fst.prodMk_space (hGm.2.comp (z, π p) contMDiffAt_snd))
  have hwz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (w z) (π p) :=
    ContMDiffAt.comp (g := fun y : T × M => w y.1 y.2) (π p) hwm
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have h1 := (h.covDeriv_frameSection hd hm (w := fun _ => 1) contMDiffAt_const).1
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (Circle.coe_ne_zero _),
    h.frameSection_smul_mul hm.self_of_nhds.2 (w z), ?_, fun v =>
      (h.covDeriv_frameSection hd hm hwz).2 v _ ?_⟩
  · have h2 : (fun y : T × P => frameSection π σ (w y.1) y.2) =
        fun y => w y.1 (π y.2) * frameSection π σ (fun _ => 1) y.2 := by
      funext y
      rw [frameSection, frameSection, one_mul]
    rw [h2]
    exact contDiff_mul.contMDiff.contMDiffAt.comp (z, p) ((ContMDiffAt.comp
      (g := fun y : T × M => w y.1 y.2) (z, p) hwm (contMDiffAt_fst.prodMk
        (h.contMDiff_proj.contMDiffAt.comp (z, p) contMDiffAt_snd))).prodMk_space
          (h1.comp (z, p) contMDiffAt_snd))
  set u := rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v
  have hGd := hGm.2.mdifferentiableAt (by simp)
  have e1 : rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (w z) (π p) u =
      w z (π p) * γ (z, G (π p)) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) G (π p) u) := DFunLike.congr_fun
    (hHm.2.cexp.hasMFDerivAt.comp (π p) hGd.hasMFDerivAt).mfderiv u
  have e2 : rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) f (G (π p)) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) G (π p) u) = u := by
    have e3 : f ∘ G =ᶠ[𝓝 (π p)] id := hmG.mono fun y hy => hy.1
    have e4 := ((hmf.mdifferentiableAt (by simp)).hasMFDerivAt.comp (π p) hGd.hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun (e4.symm.trans e3.mfderiv_eq) u).trans
      (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, E)) (x := π p)) u)
  have e3 : pullForm θ (σ ∘ f) (G (π p)) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) G (π p) u) =
      θ (σ (π p)) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ (π p) u) := by
    have e4 : (σ ∘ f) ∘ G =ᶠ[𝓝 (π p)] σ := hmG.mono fun y hy => congrArg σ hy.1
    have e5 := ((hmτ.mdifferentiableAt (by simp)).hasMFDerivAt.comp (π p) hGd.hasMFDerivAt).mfderiv
    exact (congrArg (θ (((σ ∘ f) ∘ G) (π p))) (DFunLike.congr_fun e5 u)).symm.trans
      (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, E)) e4 u)
  rw [e1, hγ]
  simp only [sub_apply, hLv]
  rw [e3, hmβ z hz, e2, hGm.1, mul_comm]

end IsCircleConnection

end FurtherTheory.Faithful
