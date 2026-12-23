import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Wirtinger
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Dolbeault's lemma with parameters

The equations `∂̄ f / ∂z̄ⱼ = aⱼ` are solved near a point of a complex vector space, when the smooth
functions `aⱼ` satisfy the integrability condition. The functions may depend on a parameter in a
real normed space; the solution is smooth in the point and in the parameter.

The variables are treated one after another: the Cauchy transform in one variable, of `aⱼ` times
a cut-off function of that variable, solves one equation and disturbs none of those in which the
right-hand side is zero.

## Main results

* `FurtherTheory.Faithful.exists_dBar_eq`: Dolbeault's lemma.
* `FurtherTheory.Faithful.exists_dBar_eq_mul`: functions `g` without zeros with `∂̄ⱼ g = aⱼ g`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology Real Convolution

noncomputable section

namespace FurtherTheory.Faithful

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Twice the derivative of type `(0, 1)` in the complex direction `s`. -/
private def lineBar (s : ℂ →L[ℝ] X) (f : X → ℂ) (x : X) : ℂ :=
  fderiv ℝ f x (s 1) + Complex.I * fderiv ℝ f x (s Complex.I)

private theorem contDiffOn_lineBar {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (s : ℂ →L[ℝ] X) : ContDiffOn ℝ ∞ (lineBar s f) U :=
  have h := fun v : X => (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply
    (contDiffOn_const (c := v))
  (h _).add (contDiffOn_const.mul (h _))

private theorem lineBar_comm {f : X → ℂ} {x : X} (hf : ContDiffAt ℝ ∞ f x) (s t : ℂ →L[ℝ] X) :
    lineBar s (lineBar t f) x = lineBar t (lineBar s f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hd : ∀ v, HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x :=
    fun v => by simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
    hf.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have key : ∀ (t : ℂ →L[ℝ] X) (w : X), fderiv ℝ (lineBar t f) x w =
      fderiv ℝ (fderiv ℝ f) x w (t 1) + Complex.I * fderiv ℝ (fderiv ℝ f) x w (t Complex.I) :=
    fun t w => by
      have h3 : HasFDerivAt (lineBar t f) _ x := (hd (t 1)).add ((hd (t Complex.I)).const_mul _)
      rw [h3.fderiv]
      simp
  simp only [lineBar] at key ⊢
  rw [key, key, key, key, h2 (s 1), h2 (s 1), h2 (s Complex.I), h2 (s Complex.I)]
  ring

/-- The kernel `1 / (π w)` of the Cauchy transform. -/
private def cauchyKernel (w : ℂ) : ℂ := (π : ℂ)⁻¹ * w⁻¹

private theorem locallyIntegrable_cauchyKernel : LocallyIntegrable cauchyKernel :=
  StableMappingClass.Moduli.locallyIntegrable_inv.smul (π : ℂ)⁻¹

/-- **One variable**: every smooth function `a` is the derivative of type `(0, 1)` in the
direction `s` of a smooth function `u`, whose derivatives of type `(0, 1)` in directions without
component along `s` vanish where those of `a` do. -/
private theorem exists_lineBar_eq_single (p : X →L[ℝ] ℂ) (s : ℂ →L[ℝ] X) (hs : ∀ t, p (s t) = t)
    {a : X → ℂ} {U : Set X} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set X) (u : X → ℂ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ u V ∧
      (∀ x ∈ V, lineBar s u x = 2 * a x) ∧
      ∀ s' : ℂ →L[ℝ] X, (∀ t, p (s' t) = 0) → (∀ x ∈ U, lineBar s' a x = 0) →
        ∀ x ∈ V, lineBar s' u x = 0 := by
  -- the point `x` with its coordinate `p x` replaced by `t`
  set m : X × ℂ → X := fun y => y.1 + s (y.2 - p y.1) with hm
  have hmc : ContDiff ℝ ∞ m := by
    simp only [hm]; fun_prop
  have hm0 : m (x₀, p x₀) ∈ U := by simpa [hm] using hx₀
  obtain ⟨V₀, hV₀, T, hT, hVT⟩ := mem_nhds_prod_iff.1
    ((hU.preimage hmc.continuous).mem_nhds hm0)
  obtain ⟨V₁, hV₁, hV₁o, hxV₁⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  let χ : ContDiffBump (p x₀) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hχT : ∀ t ∈ tsupport χ, t ∈ T := fun t ht => by
    rw [χ.tsupport_eq] at ht
    exact hεT (Metric.closedBall_subset_ball (by simp only [χ]; linarith) ht)
  set V : Set X := (V₁ ∩ p ⁻¹' Metric.ball (p x₀) (ε / 4)) ∩ U with hV
  have hVo : IsOpen V := (hV₁o.inter (Metric.isOpen_ball.preimage p.continuous)).inter hU
  have hmU : ∀ x ∈ V, ∀ t ∈ tsupport χ, m (x, t) ∈ U := fun x hx t ht =>
    hVT (mk_mem_prod (hV₁ hx.1.1) (hχT t ht))
  -- the function that is transformed
  set g : X → ℂ → ℂ := fun x t => χ t * a (m (x, t)) with hg
  have hk : IsCompact (tsupport χ) := χ.hasCompactSupport
  have hgk : ∀ x t, x ∈ V → t ∉ tsupport χ → g x t = 0 := fun x t _ ht => by
    simp [hg, image_eq_zero_of_notMem_tsupport ht]
  have hg0 : ∀ x t, t ∉ tsupport χ → Function.uncurry g =ᶠ[𝓝 (x, t)] fun _ => 0 := fun x t ht => by
    have h := (isClosed_tsupport χ).isOpen_compl.mem_nhds ht
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h] with y hy
    simp [hg, Function.uncurry, image_eq_zero_of_notMem_tsupport hy]
  have hχc : ContDiff ℝ ∞ fun t => ((χ t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hga : ∀ x ∈ V, ∀ t, ContDiffAt ℝ ∞ (Function.uncurry g) (x, t) := fun x hx t => by
    by_cases ht : t ∈ tsupport χ
    · have h1 : ContDiffAt ℝ ∞ a (m (x, t)) := ha.contDiffAt (hU.mem_nhds (hmU x hx t ht))
      exact (hχc.comp contDiff_snd).contDiffAt.mul (h1.comp (x, t) hmc.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hg0 x t ht)
  have hgs : ContDiffOn ℝ ∞ (Function.uncurry g) (V ×ˢ univ) := fun y hy =>
    (hga y.1 hy.1 y.2).contDiffWithinAt
  set u : X → ℂ := fun x =>
    (cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g x) (p x) with hu
  have hus : ContDiffOn ℝ ∞ u V :=
    contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.mul ℝ ℂ)
      p.contDiff.contDiffOn hVo hk hgk locallyIntegrable_cauchyKernel hgs
  refine ⟨V, u, hVo, ⟨⟨hxV₁, Metric.mem_ball_self (by positivity)⟩, hx₀⟩, inter_subset_right, hus,
    fun x hx => ?_, fun s' hs' hs'a x hx => ?_⟩
  · -- on the line through `x` the function `u` is the Cauchy transform of `g x`
    obtain ⟨u₁, hu₁, hb, hf⟩ := StableMappingClass.Moduli.exists_wirtingerBar_eq (σ := g x)
      (contDiff_iff_contDiffAt.2 fun t => (hga x hx t).comp t
        (f := fun t => (x, t)) (by fun_prop)) (HasCompactSupport.intro hk fun t => hgk x t hx)
    have hline : ∀ t, u (x + s t) = u₁ (p x + t) := fun t => by
      have h1 : g (x + s t) = g x := funext fun r => by
        simp only [hg, hm, map_add, map_sub, hs]
        congr 2
        abel
      rw [hf, ← integral_const_mul, hu]
      simp only [h1, convolution, map_add, hs, ContinuousLinearMap.mul_apply', cauchyKernel]
      congr 1 with w
      ring
    have hd : ∀ t, fderiv ℝ u x (s t) = fderiv ℝ u₁ (p x) t := fun t => by
      have h1 : HasFDerivAt (fun t => u (x + s t)) ((fderiv ℝ u x).comp s) 0 := by
        have h2 : HasFDerivAt u (fderiv ℝ u x) (x + s 0) := by
          simpa using ((hus.contDiffAt (hVo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        exact h2.comp (0 : ℂ) (s.hasFDerivAt.const_add x)
      have h3 : HasFDerivAt (fun t => u₁ (p x + t)) (fderiv ℝ u₁ (p x)) 0 := by
        have h2 : HasFDerivAt u₁ (fderiv ℝ u₁ (p x)) (p x + 0) := by
          simpa using (hu₁.differentiable (by simp) (p x)).hasFDerivAt
        exact h2.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add (p x))
      simp only [hline] at h1
      exact congrArg (fun A => A t) (h1.unique h3)
    have hx1 : χ (p x) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2)
    have h4 := hb (p x)
    simp only [StableMappingClass.Moduli.wirtingerBar, hg, hx1, hm, sub_self, map_zero, add_zero,
      Complex.ofReal_one, one_mul] at h4
    rw [lineBar, hd, hd, ← h4]
    ring
  · -- differentiation under the integral
    have hd : HasFDerivAt u _ x :=
      (hasFDerivAt_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℂ) hVo hk hgk
        locallyIntegrable_cauchyKernel (hgs.of_le (by simp)) (x, p x) hx).comp x
        (f := fun x => (x, p x)) ((hasFDerivAt_id x).prodMk p.hasFDerivAt)
    have hline : ∀ v, p v = 0 → ∀ t, fderiv ℝ (Function.uncurry g) (x, t) (v, 0) =
        χ t * fderiv ℝ a (m (x, t)) v := fun v hv t => by
      rw [← ((hga x hx t).differentiableAt (by simp)).lineDeriv_eq_fderiv]
      have h1 : lineDeriv ℝ (Function.uncurry g) (x, t) (v, 0) =
          χ t * lineDeriv ℝ a (m (x, t)) v := by
        rw [lineDeriv, lineDeriv, ← deriv_const_mul_field]
        congr 1 with r
        simp only [Function.uncurry, hg, hm, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
          map_add, map_smul, hv]
        congr 2
        abel
      rw [h1]
      by_cases ht : t ∈ tsupport χ
      · rw [((ha.contDiffAt (hU.mem_nhds (hmU x hx t ht))).differentiableAt
          (by simp)).lineDeriv_eq_fderiv]
      · simp [image_eq_zero_of_notMem_tsupport ht]
    have hcont : Continuous fun t => fderiv ℝ (Function.uncurry g) (x, t) :=
      continuous_iff_continuousAt.2 fun t => ((hga x hx t).continuousAt_fderiv (by simp)).comp
        (f := fun t => (x, t)) (by fun_prop)
    have hcomp : HasCompactSupport fun t => fderiv ℝ (Function.uncurry g) (x, t) :=
      HasCompactSupport.intro hk fun t ht => by
        rw [(hg0 x t ht).fderiv_eq, fderiv_fun_const, Pi.zero_apply]
    have hf : ∀ v, p v = 0 → fderiv ℝ u x v =
        ∫ r, cauchyKernel r * (χ (p x - r) * fderiv ℝ a (m (x, p x - r)) v) := fun v hv => by
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv]
      refine (convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ)
        locallyIntegrable_cauchyKernel hcomp hcont (p x) (v, 0)).trans ?_
      simp only [convolution, ContinuousLinearMap.mul_apply', hline v hv]
    have hI : ∀ r, cauchyKernel r * (χ (p x - r) * fderiv ℝ a (m (x, p x - r)) (s' 1)) =
        -Complex.I * (cauchyKernel r *
          (χ (p x - r) * fderiv ℝ a (m (x, p x - r)) (s' Complex.I))) := fun r => by
      by_cases ht : p x - r ∈ tsupport χ
      · have h := hs'a _ (hmU x hx _ ht)
        rw [lineBar] at h
        linear_combination cauchyKernel r * χ (p x - r) * h
      · simp [image_eq_zero_of_notMem_tsupport ht]
    rw [lineBar, hf _ (hs' 1), hf _ (hs' _), integral_congr_ae (ae_of_all _ hI),
      integral_const_mul]
    ring

/-- The equations `∂̄ⱼ f = aⱼ` in finitely many independent complex directions `sⱼ`, by induction
on the number of the functions `aⱼ` that are not zero. -/
private theorem exists_lineBar_eq {ι : Type*} [DecidableEq ι] (p : ι → X →L[ℝ] ℂ)
    (s : ι → ℂ →L[ℝ] X) (hs : ∀ i t, p i (s i t) = t) (hps : ∀ i j t, i ≠ j → p i (s j t) = 0)
    (J : Finset ι) {x₀ : X} : ∀ {a : ι → X → ℂ} {U : Set X}, IsOpen U → x₀ ∈ U →
    (∀ j, ContDiffOn ℝ ∞ (a j) U) →
    (∀ x ∈ U, ∀ i j, lineBar (s i) (a j) x = lineBar (s j) (a i) x) →
    (∀ j ∉ J, ∀ x ∈ U, a j x = 0) →
    ∃ (V : Set X) (f : X → ℂ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ x ∈ V, ∀ j, lineBar (s j) f x = 2 * a j x := by
  induction J using Finset.induction_on with
  | empty =>
    intro a U hU hx₀ _ _ h0
    refine ⟨U, fun _ => 0, hU, hx₀, subset_rfl, contDiffOn_const, fun x hx j => ?_⟩
    simp [lineBar, h0 j (by simp) x hx]
  | insert k J _ ih =>
    intro a U hU hx₀ ha hcl h0
    obtain ⟨V, u, hV, hxV, hVU, hu, hku, hju⟩ :=
      exists_lineBar_eq_single (p k) (s k) (hs k) hU (ha k) hx₀
    have hju' : ∀ j ∉ insert k J, ∀ x ∈ V, lineBar (s j) u x = 0 := fun j hj =>
      hju _ (fun t => hps k j t fun h => hj (h ▸ Finset.mem_insert_self k J)) fun x hx => by
        have h1 : a j =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hU.mem_nhds hx] with y hy using h0 j hj y hy
        rw [hcl x hx j k]
        simp [lineBar, h1.fderiv_eq]
    have hsub : ∀ x ∈ V, ∀ i j, lineBar (s i) (fun x => a j x - 2⁻¹ * lineBar (s j) u x) x =
        lineBar (s i) (a j) x - 2⁻¹ * lineBar (s i) (lineBar (s j) u) x := fun x hx i j => by
      have h1 := (((ha j).contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := (((contDiffOn_lineBar hV hu (s j)).contDiffAt (hV.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt
      rw [lineBar, (h1.fun_sub (h2.const_mul 2⁻¹)).fderiv]
      simp only [lineBar, sub_apply, smul_apply, smul_eq_mul]
      ring
    obtain ⟨W, f, hW, hxW, hWV, hf, hjf⟩ := ih (a := fun j x => a j x - 2⁻¹ * lineBar (s j) u x)
      hV hxV (fun j => ((ha j).mono hVU).sub (contDiffOn_const.mul (contDiffOn_lineBar hV hu _)))
      (fun x hx i j => by
        rw [hsub x hx, hsub x hx, hcl x (hVU hx), lineBar_comm (hu.contDiffAt (hV.mem_nhds hx))])
      fun j hj x hx => by
        by_cases hjk : j = k
        · subst hjk
          linear_combination (-2⁻¹ : ℂ) * hku x hx
        · have hj' : j ∉ insert k J := by simp [hjk, hj]
          simp [hju' j hj' x hx, h0 j hj' x (hVU hx)]
    refine ⟨W, fun x => f x + u x, hW, hxW, hWV.trans hVU, hf.add (hu.mono hWV), fun x hx j => ?_⟩
    have h1 := ((hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hu.contDiffAt (hV.mem_nhds (hWV hx))).differentiableAt (by simp)).hasFDerivAt
    have h3 := hjf x hx j
    rw [lineBar, (h1.fun_add h2).fderiv]
    simp only [lineBar, add_apply] at h3 ⊢
    linear_combination h3

variable {Q E ι : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Finite ι]

/-- **Dolbeault's lemma with parameters**: a closed form `∑ aⱼ dz̄ⱼ` whose coefficients are
smooth in the point `z` of a complex vector space and in a parameter `q` is, near every point, the
derivative of type `(0, 1)` in `z` of a function that is smooth in `q` and `z`. -/
theorem exists_dBar_eq (b : Module.Basis ι ℂ E) {a : ι → Q × E → ℂ} {U : Set (Q × E)}
    (hU : IsOpen U) (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U)
    (hcl : ∀ x ∈ U, ∀ i j, dBar (b i) (fun z => a j (x.1, z)) x.2 =
      dBar (b j) (fun z => a i (x.1, z)) x.2) {x₀ : Q × E} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (Q × E)) (f : Q × E → ℂ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ x ∈ V, ∀ j, dBar (b j) (fun z => f (x.1, z)) x.2 = a j x := by
  classical
  have := Fintype.ofFinite ι
  let s : ι → ℂ →L[ℝ] Q × E := fun j => (ContinuousLinearMap.inr ℝ Q E).comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (b j)).restrictScalars ℝ)
  let p : ι → Q × E →L[ℝ] ℂ := fun j =>
    ((b.coord j).toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ Q E)
  have hbar : ∀ {V : Set (Q × E)} {f : Q × E → ℂ}, IsOpen V → ContDiffOn ℝ ∞ f V → ∀ x ∈ V, ∀ j,
      dBar (b j) (fun z => f (x.1, z)) x.2 = 2⁻¹ * lineBar (s j) f x := fun {V f} hV hf x hx j => by
    have h1 : HasFDerivAt (fun z => f (x.1, z))
        ((fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ Q E)) x.2 :=
      ((hf.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x.2
        (hasFDerivAt_prodMk_right x.1 x.2)
    rw [dBar, wirtinger, h1.fderiv]
    simp [lineBar, s]
  obtain ⟨V, f, hV, hxV, hVU, hf, hjf⟩ := exists_lineBar_eq p s (fun i t => by simp [p, s])
    (fun i j t hij => by simp [p, s, hij]) Finset.univ hU hx₀ ha (fun x hx i j => by
      have := hcl x hx i j
      rw [hbar hU (ha j) x hx, hbar hU (ha i) x hx] at this
      linear_combination 2 * this) (fun j hj => (hj (Finset.mem_univ j)).elim)
  exact ⟨V, f, hV, hxV, hVU, hf, fun x hx j => by
    rw [hbar hV hf x hx, hjf x hx, inv_mul_cancel_left₀ two_ne_zero]⟩

/-- A closed form `∑ aⱼ dz̄ⱼ` is near every point the logarithmic derivative of type `(0, 1)` of a
smooth function without zeros. -/
theorem exists_dBar_eq_mul (b : Module.Basis ι ℂ E) {a : ι → Q × E → ℂ} {U : Set (Q × E)}
    (hU : IsOpen U) (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U)
    (hcl : ∀ x ∈ U, ∀ i j, dBar (b i) (fun z => a j (x.1, z)) x.2 =
      dBar (b j) (fun z => a i (x.1, z)) x.2) {x₀ : Q × E} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (Q × E)) (g : Q × E → ℂ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ g V ∧
      (∀ x, g x ≠ 0) ∧ ∀ x ∈ V, ∀ j, dBar (b j) (fun z => g (x.1, z)) x.2 = a j x * g x := by
  obtain ⟨V, f, hV, hxV, hVU, hf, hjf⟩ := exists_dBar_eq b hU ha hcl hx₀
  refine ⟨V, fun x => Complex.exp (f x), hV, hxV, hVU, hf.cexp, fun x => Complex.exp_ne_zero _,
    fun x hx j => ?_⟩
  have h1 : DifferentiableAt ℝ (fun z => f (x.1, z)) x.2 :=
    ((hf.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)).comp x.2
      (f := fun z => (x.1, z)) (by fun_prop)
  rw [← hjf x hx, dBar, wirtinger, h1.hasFDerivAt.cexp.fderiv, dBar, wirtinger]
  simp only [smul_apply, smul_eq_mul]
  ring

end FurtherTheory.Faithful
