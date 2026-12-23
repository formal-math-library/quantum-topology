/-
Strictly plurisubharmonic functions on the fibres of holomorphic functions.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Manifold3.SteinFillable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Maxima on fibres

A function with a local maximum on a fibre of a submersion is, to the second order along the
fibre, not above the composite of the submersion with the Lagrange multiplier.  The second
derivatives of a holomorphic function along `v` and `i v` cancel, so a strictly plurisubharmonic
function has no local maximum on a regular fibre of a holomorphic function.

## Main results

* `FurtherProofs.ContactClass.not_isLocalMaxOn_fibre`
* `FurtherProofs.ContactClass.not_isLocalMaxOn_fibre_of_holomorphic`
-/

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics Manifold3

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z a : E}

/-- The second order expansion of a function at a critical point. -/
theorem isLittleO_sub_half_fderiv_fderiv {g : E → ℝ} (hg : ContDiffAt ℝ 2 g z)
    (h0 : fderiv ℝ g z = 0) :
    (fun y => g y - g z - 2⁻¹ * fderiv ℝ (fderiv ℝ g) z (y - z) (y - z)) =o[𝓝 z]
      fun y => ‖y - z‖ ^ 2 := by
  have hsymm : IsSymmSndFDerivAt ℝ g z := hg.isSymmSndFDerivAt (by simp)
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hg.eventually (by simp)).mono
    fun y hy => (hy.differentiableAt two_ne_zero).hasFDerivAt)
  have hu : ∀ y ∈ Metric.ball z δ, HasFDerivWithinAt
      (fun y => g y - 2⁻¹ * fderiv ℝ (fderiv ℝ g) z (y - z) (y - z))
      (fderiv ℝ g y - fderiv ℝ (fderiv ℝ g) z (y - z)) (Metric.ball z δ) y := fun y hy => by
    have h1 : HasFDerivAt (fun y => y - z) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const z
    have h2 := ((fderiv ℝ (fderiv ℝ g) z).hasFDerivAt.comp y h1).clm_apply h1
    refine (((hball y hy).sub (h2.const_mul 2⁻¹)).congr_fderiv ?_).hasFDerivWithinAt
    ext v
    have := hsymm v (y - z)
    simp only [sub_apply, smul_apply, smul_eq_mul, add_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, this]
    ring
  have h := (convex_ball z δ).isLittleO_pow_succ (n := 1) (Metric.mem_ball_self hδ) hu (by
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds z hδ)]
    have := hd.isLittleO
    simpa [h0] using this)
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds z hδ)] at h
  refine h.congr_left fun y => ?_
  simp
  ring

/-- The second derivative along a fibre is not positive at a critical point which is a local
maximum on the fibre. -/
theorem fderiv_fderiv_nonpos_of_isLocalMaxOn_fibre [CompleteSpace E] {g : E → ℝ} {f : E → ℂ}
    (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0) {f' : E →L[ℝ] ℂ}
    (hf : HasStrictFDerivAt f f' z) (hsurj : Function.Surjective f') (ha : f' a = 0)
    (h : IsLocalMaxOn g (f ⁻¹' {f z}) z) : fderiv ℝ (fderiv ℝ g) z a a ≤ 0 := by
  have hr : f'.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  let γ : ℝ → E := fun t => hf.implicitFunction f f' hr (f z) (t • ⟨a, ha⟩)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ a 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (⟨a, ha⟩ : f'.ker)) ⟨a, ha⟩ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨a, ha⟩ : f'.ker)
    have h2 : HasFDerivAt (hf.implicitFunction f f' hr (f z)) f'.ker.subtypeL
      ((0 : ℝ) • (⟨a, ha⟩ : f'.ker)) := by simpa using (hf.to_implicitFunction hr).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hγt : Tendsto γ (𝓝[≠] 0) (𝓝 z) := by
    simpa [hγ0] using hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (γ t - z)) (𝓝[≠] 0) (𝓝 a) := by
    simpa [hγ0] using hasDerivAt_iff_tendsto_slope_zero.1 hγ
  have hfibre : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (γ t) = f z := by
    have h1 : Tendsto (fun t : ℝ => (f z, t • (⟨a, ha⟩ : f'.ker))) (𝓝[≠] 0) (𝓝 (f z, 0)) := by
      refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
    exact h1.eventually (hf.map_implicitFunction_eq hr)
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g (γ t) ≤ g z :=
    (tendsto_nhdsWithin_iff.2 ⟨hγt, hfibre⟩).eventually h
  have hO : (fun t => ‖γ t - z‖ ^ 2) =O[𝓝[≠] 0] fun t : ℝ => t ^ 2 := by
    simpa [hγ0] using (hγ.isBigO_sub.mono nhdsWithin_le_nhds).norm_left.pow 2
  have hR := (((isLittleO_sub_half_fderiv_fderiv hg h0).comp_tendsto hγt).trans_isBigO
    hO).tendsto_div_nhds_zero
  have hB : Tendsto (fun t : ℝ => 2⁻¹ * fderiv ℝ (fderiv ℝ g) z (t⁻¹ • (γ t - z))
      (t⁻¹ • (γ t - z))) (𝓝[≠] 0) (𝓝 (2⁻¹ * fderiv ℝ (fderiv ℝ g) z a a)) :=
    ((by fun_prop : Continuous fun v => 2⁻¹ * fderiv ℝ (fderiv ℝ g) z v v).tendsto a).comp hslope
  have hlim := le_of_tendsto (hR.add hB) (b := 0) ?_
  · linarith
  filter_upwards [hle, self_mem_nhdsWithin] with t ht ht0
  have ht0 : t ≠ 0 := ht0
  have h1 : (g (γ t) - g z) / t ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sq_nonneg t)
  refine le_trans (le_of_eq ?_) h1
  simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul]
  field_simp
  exact sub_add_cancel _ _

/-- The second derivative of a difference with a linear function of a function. -/
theorem fderiv_fderiv_sub_comp_apply {r : E → ℝ} {f : E → ℂ} (hr : ContDiffAt ℝ 2 r z)
    (hf : ContDiffAt ℝ 2 f z) (m : ℂ →L[ℝ] ℝ) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y => r y - m (f y)) z v w =
      fderiv ℝ (fderiv ℝ r) z v w - m (fderiv ℝ (fderiv ℝ f) z v w) := by
  have h1 : (fderiv ℝ fun y => r y - m (f y)) =ᶠ[𝓝 z]
      fun y => fderiv ℝ r y - m.comp (fderiv ℝ f y) := by
    filter_upwards [hr.eventually (by simp), hf.eventually (by simp)] with y h1 h2
    exact ((h1.differentiableAt two_ne_zero).hasFDerivAt.sub
      (m.hasFDerivAt.comp y (h2.differentiableAt two_ne_zero).hasFDerivAt)).fderiv
  have h2 := ((hr.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  rw [h1.fderiv_eq, (h2.fun_sub ((hasFDerivAt_const m z).clm_comp h3)).fderiv]
  simp

/-- **The second order test on a fibre.**  Let `f` be a submersion at `z`.  If two vectors `a`, `b`
tangent to the fibre make the sum of the second derivatives of `r` along the fibre positive,
`r` has no local maximum at `z` on the fibre. -/
theorem not_isLocalMaxOn_fibre [FiniteDimensional ℝ E] {r : E → ℝ} {f : E → ℂ}
    (hr : ContDiffAt ℝ 2 r z) (hf : ContDiffAt ℝ 2 f z)
    (hsurj : Function.Surjective (fderiv ℝ f z)) {b : E}
    (ha : fderiv ℝ f z a = 0) (hb : fderiv ℝ f z b = 0)
    (h : ∀ m : ℂ →L[ℝ] ℝ, fderiv ℝ r z = m.comp (fderiv ℝ f z) →
      m (fderiv ℝ (fderiv ℝ f) z a a + fderiv ℝ (fderiv ℝ f) z b b) <
        fderiv ℝ (fderiv ℝ r) z a a + fderiv ℝ (fderiv ℝ r) z b b) :
    ¬IsLocalMaxOn r (f ⁻¹' {f z}) z := by
  intro hmax
  have := FiniteDimensional.complete ℝ E
  have hf1 := hf.hasStrictFDerivAt (by simp)
  obtain ⟨Λ, c, hne, hΛ⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt
    (f := f) (Or.inr hmax) hf1 (hr.hasStrictFDerivAt (by simp))
  have hc : c ≠ 0 := by
    rintro rfl
    refine hne (Prod.ext (LinearMap.ext fun w => ?_) rfl)
    obtain ⟨v, rfl⟩ := hsurj w
    simpa using hΛ v
  let m : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (-c⁻¹ • Λ)
  have hm : fderiv ℝ r z = m.comp (fderiv ℝ f z) := by
    ext v
    have := hΛ v
    rw [smul_eq_mul] at this
    simp only [ContinuousLinearMap.comp_apply, m, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linarith
  have hg : ContDiffAt ℝ 2 (fun y => r y - m (f y)) z :=
    hr.sub (m.contDiff.contDiffAt.comp z hf)
  have hg0 : fderiv ℝ (fun y => r y - m (f y)) z = 0 :=
    ((hr.differentiableAt two_ne_zero).hasFDerivAt.fun_sub (m.hasFDerivAt.comp z
      (hf.differentiableAt two_ne_zero).hasFDerivAt)).fderiv.trans (sub_eq_zero.2 hm)
  have hgmax : IsLocalMaxOn (fun y => r y - m (f y)) (f ⁻¹' {f z}) z := by
    filter_upwards [hmax, self_mem_nhdsWithin] with y hy hyf
    rw [show f y = f z from hyf]
    exact sub_le_sub_right hy _
  have h1 := fderiv_fderiv_nonpos_of_isLocalMaxOn_fibre hg hg0 hf1 hsurj ha hgmax
  have h2 := fderiv_fderiv_nonpos_of_isLocalMaxOn_fibre hg hg0 hf1 hsurj hb hgmax
  rw [fderiv_fderiv_sub_comp_apply hr hf] at h1 h2
  have h3 := h m hm
  rw [map_add] at h3
  linarith

/-- The second derivatives of a holomorphic function along `v` and `i v` cancel. -/
theorem fderiv_fderiv_add_fderiv_fderiv_smul_I {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] {f : W → ℂ} {z : W} (hf : ContDiffAt ℂ 2 f z) (v : W) :
    fderiv ℝ (fderiv ℝ f) z v v +
      fderiv ℝ (fderiv ℝ f) z (Complex.I • v) (Complex.I • v) = 0 := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 z] fun y => (fderiv ℂ f y).restrictScalars ℝ := by
    filter_upwards [hf.eventually (by simp)] with y h1
    exact ((h1.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt (fun y => (fderiv ℂ f y).restrictScalars ℝ)
      ((ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).comp
        ((fderiv ℂ (fderiv ℂ f) z).restrictScalars ℝ)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ W ℂ ℝ ℝ).hasFDerivAt.comp z (h2.restrictScalars ℝ)
  rw [h1.fderiv_eq, h3.fderiv]
  simp [← mul_assoc]

/-- **Strictly plurisubharmonic functions have no maximum on regular fibres.** -/
theorem not_isLocalMaxOn_fibre_of_holomorphic {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {x : V}
    (hx : IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x) {F : V → ℂ}
    (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F x)) :
    ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x := by
  set e := chartAt (ℂ × ℂ) x with he
  have hz : e x ∈ e.target := mem_chart_target (ℂ × ℂ) x
  have hex : e.symm (e x) = x := e.left_inv (mem_chart_source (ℂ × ℂ) x)
  have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := (e.continuousAt_symm hz).tendsto
    rwa [hex] at this
  have hr : ContDiffAt ℝ 2 (ρ ∘ e.symm) (e x) := by
    have := (contMDiffAt_iff.1 (hρ x)).2
    simp only [mfld_simps] at this
    exact this.of_le ENat.LEInfty.out
  have hf : ContDiffAt ℂ 2 (F ∘ e.symm) (e x) := by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
      ((hcont.eventually hF).and (e.open_target.mem_nhds hz))
    have hd : DifferentiableOn ℂ (F ∘ e.symm) U := fun w hw => by
      have h1 : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) e.symm w :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) (hU w hw).2
      exact (mdifferentiableAt_iff_differentiableAt.1
        ((hU w hw).1.comp w h1)).differentiableWithinAt
    exact ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hUo hd).contDiffAt
      (hUo.mem_nhds hxU)).of_le ENat.LEInfty.out
  have hfd : mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F x = fderiv ℂ (F ∘ e.symm) (e x) := by
    rw [hF.self_of_nhds.mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  have hfr : fderiv ℝ (F ∘ e.symm) (e x) = (fderiv ℂ (F ∘ e.symm) (e x)).restrictScalars ℝ :=
    ((hf.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℂ (F ∘ e.symm) (e x)).toLinearMap) (by simp))
  have ha : fderiv ℂ (F ∘ e.symm) (e x) a = 0 := ha
  have hle := not_isLocalMaxOn_fibre hr (hf.restrict_scalars ℝ) (a := a) (b := Complex.I • a)
    (by rw [hfr]; rw [hfd] at hsurj; exact hsurj) (by rw [hfr]; exact ha)
    (by rw [hfr]; simp [ha]) fun m _ => by
      rw [fderiv_fderiv_add_fderiv_fderiv_smul_I hf a, map_zero]
      exact hx a ha0
  refine fun hmax => hle ?_
  have hto : Tendsto e.symm (𝓝[(F ∘ e.symm) ⁻¹' {(F ∘ e.symm) (e x)}] (e x))
      (𝓝[F ⁻¹' {F x}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa [hex] using hw
  filter_upwards [hto.eventually hmax] with w hw
  simpa [hex] using hw

end FurtherProofs.ContactClass
