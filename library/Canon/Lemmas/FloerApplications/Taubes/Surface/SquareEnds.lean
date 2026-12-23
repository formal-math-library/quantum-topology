/-
Operators on a punctured surface are bounded below in L² far out.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SquareGap
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSolutions

/-!
# The ends of a punctured surface in `L²`

On a function with support far out the operator `f ↦ df(X) + i df(iX) + T f` is bounded below in
`L²`, if its limits at the punctures are nondegenerate: on each end the function is one on the
cylinder, where the operator has a gap.

## Main results

* `FarFloer.Taubes.exists_mem_surfaceTests`: functions with compact support on the punctured
  surface.
* `FarFloer.Taubes.exists_endField`: functions on an end as functions on the cylinder.
* `FarFloer.Taubes.IsSurfacePotential.exists_norm_jetValue_le`: the bound.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {a N : v.Domain → ℝ} {p : v.Domain}

/-- Far up a property holds that holds near the punctures. -/
theorem IsHeight.exists_forall_lt [CompactSpace v.Domain] [T1Space v.Domain]
    (hN : IsHeight v σ a N) {P : v.Domain → Prop}
    (h : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, P z) : ∃ R, ∀ z ∈ v.interior, R < N z → P z := by
  have h1 := isCompact_univ.induction_on (p := fun U : Set v.Domain =>
    ∃ R, ∀ z ∈ U, z ∈ v.interior → R < N z → P z) ⟨0, by simp⟩
    (fun U V hUV ⟨R, hR⟩ => ⟨R, fun z hz => hR z (hUV hz)⟩)
    (fun U V ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', fun z hz hzi hz' => hz.elim
      (fun h => hR z h hzi ((le_max_left _ _).trans_lt hz'))
      fun h => hR' z h hzi ((le_max_right _ _).trans_lt hz')⟩)
    fun p _ => by
      by_cases hp : p ∈ v.punctures
      · exact ⟨_, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 (h p hp)), 0,
          fun z hz hzi _ => hz fun e => hzi (e ▸ hp)⟩
      · exact ⟨_, nhdsWithin_le_nhds ((hN.contMDiffOn.continuousOn.continuousAt
          (isOpen_punctured.mem_nhds hp)).eventually_lt_const (lt_add_one (N p))), N p + 1,
          fun z hz _ h => absurd h (not_lt.2 (le_of_lt hz))⟩
  obtain ⟨R, hR⟩ := h1
  exact ⟨R, fun z => hR z (mem_univ z)⟩

/-- The potential in the coordinate of an end. -/
private theorem exists_norm_turn_smul_sub_le [T1Space v.Domain] {A : ℝ → ℂ →L[ℝ] ℂ}
    (hA : Function.Periodic A 1)
    (hTA : Tendsto (fun z => endTurn v p (σ p) (l p) z • T z - A (endCoordinate v p (σ p) z).im)
      (𝓝[≠] p) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ ζ : ℂ, R < σ p * ζ.re →
      ‖exp (2 * Real.pi * l p * ζ.im * I) • T (endMap v p (σ p) ζ) - A ζ.im‖ ≤ ε := by
  obtain ⟨R, hR⟩ := exists_endMap (σ p)
    ((tendsto_zero_iff_norm_tendsto_zero.1 hTA).eventually_le_const hε)
  refine ⟨R, fun ζ hζ => ?_⟩
  obtain ⟨h1, -, h2⟩ := hR ζ hζ
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h1
  have h3 : (endCoordinate v p (σ p) (endMap v p (σ p) ζ)).im = ζ.im - n := by simp [hn]
  have h4 : A (ζ.im - n) = A ζ.im := by simpa using hA.sub_int_mul_eq n
  rwa [h3, h4, endTurn_endMap _ h1] at h2

variable [T2Space v.Domain]

/-- Smooth functions with compact support on the punctured surface are test functions. -/
theorem exists_mem_surfaceTests {u : surface v → ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u)
    (hc : HasCompactSupport u) : ∃ f ∈ surfaceTests v, ∀ z : surface v, f z = u z := by
  obtain ⟨f, hf, hf0⟩ : ∃ f : v.Domain → ℂ, (∀ z : surface v, f z = u z) ∧
      ∀ z ∈ v.punctures, f z = 0 :=
    ⟨Function.extend Subtype.val u 0, fun z => Subtype.val_injective.extend_apply _ _ _,
      fun z hz => Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => w.2 (hw ▸ hz)⟩
  refine ⟨f, ⟨fun z hz => ?_, fun p hp => ?_⟩, hf⟩
  · rw [← funext hf] at hu
    exact (contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : surface v)).1 (hu _)).contMDiffWithinAt
  · have h1 : IsClosed (Subtype.val '' tsupport u : Set v.Domain) :=
      (hc.isCompact.image continuous_subtype_val).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => w.2 (hw ▸ hp)] with z hz
    by_contra h2
    have h3 : z ∈ v.interior := fun h => h2 (hf0 z h)
    exact hz ⟨⟨z, h3⟩, subset_tsupport u (show u ⟨z, h3⟩ ≠ 0 from hf ⟨z, h3⟩ ▸ h2), rfl⟩

variable [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

include hX in
/-- A function that vanishes near a puncture and near a circle around it is a field on the cylinder,
with the same square integral. -/
theorem exists_endField (hp : p ∈ v.punctures) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ f : v.Domain → ℂ,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ᶠ z in 𝓝[≠] p, f z = 0) →
    (∀ ζ : ℂ, R < σ p * ζ.re → σ p * ζ.re < R + 1 → f (endMap v p (σ p) ζ) = 0) →
      ∃ (W : ℝ → ℝ → ℂ) (hW : IsPeriodicField W), HasCompactSupport W ∧
        (∀ ζ : ℂ, R < σ p * ζ.re → W ζ.re ζ.im = f (endMap v p (σ p) ζ)) ∧
        (∀ x, σ p * x < R + 1 → W x = 0) ∧
        ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R},
          ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume = ENNReal.ofReal (∫ x, ‖hW.loop x‖ ^ 2) := by
  classical
  obtain ⟨R₁, hR₁, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R₂, hR₂⟩ := exists_setLIntegral_endStrip hX hp
  refine ⟨max R₁ R₂, fun R hR f hf hfp hfR => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  set W : ℝ → ℝ → ℂ := fun x t => if R < σ p * x then f (endMap v p (σ p) (x + t * I)) else 0
    with hWd
  have h0 (x : ℝ) (hx : σ p * x < R + 1) : W x = 0 := funext fun t => by
    simp only [hWd]
    split_ifs with h
    · exact hfR _ (by simpa using h) (by simpa using hx)
    · rfl
  have h1 (ζ : ℂ) (hζ : R < σ p * ζ.re) : W ζ.re ζ.im = f (endMap v p (σ p) ζ) := by
    simp only [hWd, if_pos hζ, re_add_im]
  have hW : IsPeriodicField W := by
    refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, fun x t => ?_⟩
    · by_cases h : R < σ p * q.1
      · have h2 : ContDiffAt ℝ ∞ (f ∘ endMap v p (σ p)) (q.1 + q.2 * I) :=
          (hR₁.contDiffOn_comp hf).contDiffAt (hR₁.isOpen.mem_nhds (by
            simpa using hR1.trans_lt h))
        have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ) :=
          (ofRealCLM.contDiff.comp contDiff_fst).add
            ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
        refine (h2.comp q h3.contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(continuousAt_const.mul continuousAt_fst).eventually_const_lt h] with r hr
        exact if_pos hr
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        have h2 : σ p * q.1 < R + 1 := (not_lt.1 h).trans_lt (lt_add_one R)
        filter_upwards [(continuousAt_const.mul continuousAt_fst).eventually_lt_const h2] with r hr
        exact congrFun (h0 r.1 hr) r.2
    · have h2 : (x + (t + 1 : ℝ) * I : ℂ) = x + t * I + I := by
        push_cast
        ring
      simp only [hWd, h2, endMap_add_I]
  have hWc : HasCompactSupport W := by
    obtain ⟨R', hR'⟩ := exists_endMap (σ p) hfp
    refine HasCompactSupport.intro (isCompact_Icc (a := -max |R| |R'|) (b := max |R| |R'|))
      fun x hx => ?_
    have h2 : max |R| |R'| < |x| := not_le.1 fun h => hx (abs_le.1 h)
    have h3 : |σ p * x| = |x| := by
      rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
    by_cases h4 : σ p * x < R + 1
    · exact h0 x h4
    · have h5 := (le_max_left |R| |R'|).trans_lt h2
      have h6 := (le_max_right |R| |R'|).trans_lt h2
      have h7 : R' < σ p * x := by
        rw [← h3] at h5 h6
        rcases abs_cases (σ p * x : ℝ) with ⟨h, -⟩ | ⟨h, h'⟩
        · exact (le_abs_self R').trans_lt (h ▸ h6)
        · linarith [neg_abs_le R]
      funext t
      simp only [hWd]
      rw [(hR' (x + t * I) (by simpa using h7)).2.2, ite_self, Pi.zero_apply]
  refine ⟨W, hW, hWc, h1, h0, ?_⟩
  have h2 : MeasurableSet {x : ℝ | R < σ p * x} :=
    measurableSet_lt measurable_const (measurable_id.const_mul _)
  rw [hR₂ R ((le_max_right _ _).trans hR) fun z => ‖f z‖ₑ ^ 2, setLIntegral_congr_fun
    (measurableSet_endStrip R) fun ζ hζ => congrArg (‖·‖ₑ ^ 2) (h1 ζ hζ.1).symm]
  refine (hW.setLIntegral_enorm_sq h2).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hW.integrable_norm_loop hWc)
    (ae_of_all _ fun x => sq_nonneg _), ← lintegral_indicator h2]
  refine lintegral_congr fun x => ?_
  rw [indicator_apply, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  split_ifs with h
  · rfl
  · rw [show hW.loop x = 0 from Subtype.ext (h0 x ((not_lt.1 h).trans_lt (lt_add_one R)))]
    simp

/-- The bound on one end. -/
private theorem exists_setLIntegral_le (hp : p ∈ v.punctures) {A : ℝ → ℂ →L[ℝ] ℂ}
    (hA : Ends.IsSymmetricLoop A) (hn : IsNondegeneratePotential A)
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior)
    (hTA : Tendsto (fun z => endTurn v p (σ p) (l p) z • T z - A (endCoordinate v p (σ p) z).im)
      (𝓝[≠] p) (𝓝 0)) : ∃ (C : ℝ≥0) (R₀ : ℝ), ∀ R ≥ R₀, ∀ f : v.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ᶠ z in 𝓝[≠] p, f z = 0) →
      (∀ ζ : ℂ, R < σ p * ζ.re → σ p * ζ.re < R + 1 → f (endMap v p (σ p) ζ) = 0) →
      ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R},
        ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume ≤
      C * ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R},
        ‖surfaceOperator v X T f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume := by
  obtain ⟨ε, hε, C, hC⟩ := exists_integral_norm_loop_le hA hn
  obtain ⟨R₁, hR₁, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R₂, hR₂⟩ := exists_endField hX hp
  obtain ⟨R₃, hR₃⟩ := exists_norm_turn_smul_sub_le hA.periodic hTA hε
  refine ⟨C.toNNReal, max R₁ (max R₂ R₃), fun R hR f hf hfp hfR => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₂ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR3 : R₃ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hd {ζ : ℂ} (hζ : R < σ p * ζ.re) : DifferentiableAt ℝ (f ∘ endMap v p (σ p)) ζ :=
    ((hR₁.contDiffOn_comp hf).contDiffAt (hR₁.isOpen.mem_nhds (hR1.trans_lt hζ))).differentiableAt
      (by simp)
  have he {ζ : ℂ} (hζ : R < σ p * ζ.re) := hR₁.operator_eq (T := T) (hR1.trans_lt hζ)
    (mdifferentiableAt_of_contMDiffOn hf (hR₁.mem_interior (hR1.trans_lt hζ)))
  have hgp : ∀ᶠ z in 𝓝[≠] p, surfaceOperator v X T f z = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hfp, self_mem_nhdsWithin] with z hz hzp
    rw [isOpen_compl_singleton.nhdsWithin_eq hzp] at hz
    exact surfaceOperator_eq_zero fun _ => hz
  have hgR (ζ : ℂ) (hζ : R < σ p * ζ.re) (hζ' : σ p * ζ.re < R + 1) :
      surfaceOperator v X T f (endMap v p (σ p) ζ) = 0 := by
    have h1 := he hζ
    have h2 : f ∘ endMap v p (σ p) =ᶠ[𝓝 ζ] fun _ => 0 := by
      have h3 : Continuous fun ζ : ℂ => σ p * ζ.re := continuous_const.mul continuous_re
      filter_upwards [h3.continuousAt.eventually_const_lt hζ,
        h3.continuousAt.eventually_lt_const hζ'] with ξ h h'
      exact hfR ξ h h'
    rw [h2.fderiv_eq, hfR ζ hζ hζ'] at h1
    have h3 := hR₁.ne_zero (hR1.trans_lt hζ)
    simpa using h1
  obtain ⟨W, hW, hWc, hW1, hW0, hWi⟩ := hR₂ R hR2 f hf hfp hfR
  obtain ⟨V, hV, hVc, hV1, hV0, hVi⟩ := hR₂ R hR2 _
    (contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hX) hT hf) hgp hgR
  have h1 := hC hW hV hWc hVc fun x t => ?_
  · rw [hWi, hVi, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe,
      Real.coe_toNNReal']
    exact ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun x => sq_nonneg _)))
  · by_cases h : R < σ p * x
    · obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = x + t * I := ⟨_, rfl⟩
      have hre : ζ.re = x := by simp [hζ]
      have him : ζ.im = t := by simp [hζ]
      have h2 : R < σ p * ζ.re := by rwa [hre]
      have h3 (x' : ℝ) (hx' : R < σ p * x') (t' : ℝ) :
          W x' t' = (f ∘ endMap v p (σ p)) (x' + t' * I) := by
        simpa using hW1 (x' + t' * I) (by simpa using hx')
      have hF : HasFDerivAt (f ∘ endMap v p (σ p)) (fderiv ℝ (f ∘ endMap v p (σ p)) ζ)
          (x + t * I) := by
        rw [← hζ]
        exact (hd h2).hasFDerivAt
      have h4 : HasDerivAt (fun x' => W x' t) (fderiv ℝ (f ∘ endMap v p (σ p)) ζ 1) x := by
        have h5 : HasDerivAt (fun x' : ℝ => (x' + t * I : ℂ)) 1 x :=
          (hasDerivAt_id x).ofReal_comp.add_const _
        refine (hF.comp_hasDerivAt x h5).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_const_lt h]
          with x' hx'
        exact h3 x' hx' t
      have h5 : HasDerivAt (W x) (fderiv ℝ (f ∘ endMap v p (σ p)) ζ I) t := by
        have h6 : HasDerivAt (fun t' : ℝ => (x + t' * I : ℂ)) I t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (x : ℂ)
        exact (hF.comp_hasDerivAt t h6).congr_of_eventuallyEq (.of_forall (h3 x h))
      have h6 : W x t = f (endMap v p (σ p) ζ) := by rw [h3 x h, ← hζ, Function.comp_apply]
      have h7 : V x t = surfaceOperator v X T f (endMap v p (σ p) ζ) := by
        rw [← hre, ← him]
        exact hV1 ζ h2
      have h8 := he h2
      have h9 := hR₃ ζ (hR3.trans_lt h2)
      have h10 := norm_exp_turn (l p) ζ.im
      set b := exp (2 * Real.pi * l p * ζ.im * I)
      have h11 : cylinderOperator (fun _ => A) W x t =
          b * V x t - (b • T (endMap v p (σ p) ζ) - A ζ.im) (W x t) := by
        rw [cylinderOperator, h4.deriv, h5.deriv, h8, h6, h7, ← him]
        simp only [sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [h11]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, h10, one_mul]
      · exact ((b • T (endMap v p (σ p) ζ) - A ζ.im).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))
    · have h2 : W =ᶠ[𝓝 x] 0 := by
        filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_lt_const
          ((not_lt.1 h).trans_lt (lt_add_one R))] with x' hx'
        exact hW0 x' hx'
      have h3 : (fun x' => W x' t) =ᶠ[𝓝 x] fun _ => 0 := h2.mono fun x' h => congrFun h t
      rw [cylinderOperator, h3.deriv_eq, h2.self_of_nhds]
      simp

/-- The square of the norm of a square integrable function. -/
private theorem enorm_sq_eq {Y W : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup W] {f : Lp W 2 μ} {g : Y → W} (h : f =ᵐ[μ] g) :
    ‖f‖ₑ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := μ) (p := 2) two_ne_zero
  rw [Lp.enorm_def, eLpNorm_congr_ae h]
  simpa using h1

/-- **The operator is bounded below far out**, if its limits are nondegenerate. -/
theorem IsSurfacePotential.exists_norm_jetValue_le [CompactSpace v.Domain]
    {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    (hN : IsHeight v σ (fun p => (σ p : ℤ)) N) : ∃ C R : ℝ, ∀ (J : SobolevField hX)
      (u : surface v → ℂ), (MetricBundle.trivial (surfaceMetric hX) ℂ).IsJet J.1 u →
        HasCompactSupport u → tsupport u ⊆ {z | R < N z} →
          ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ ≤
            C * ‖surfaceMap hX (hT.memLp hX) J‖ := by
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) := exists_setLIntegral_le hX hp
    (hT.isSymmetricLoop p hp) (hA p hp) hT.contMDiffOn (hT.tendsto p hp)
  choose! C R₀ hC using h1
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) : ∃ R ≥ R₀ p, ∀ ζ : ℂ, R < σ p * ζ.re →
      N (endMap v p (σ p) ζ) = σ p * ζ.re := by
    obtain ⟨R, hR⟩ := exists_endMap (σ p) (hN.eventually_eq p hp)
    refine ⟨max (R₀ p) R, le_max_left _ _, fun ζ hζ => ?_⟩
    obtain ⟨h3, -, h4⟩ := hR ζ ((le_max_right _ _).trans_lt hζ)
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h3
    rw [h4, hn]
    simp
  choose! R hR hR' using h2
  obtain ⟨R₁, hR₁⟩ := hN.exists_forall_lt (P := fun z =>
    ∃ p : v.punctures, z ∈ endMap v p (σ p) '' endStrip (σ p) (R p))
    fun p hp => (eventually_mem_endStrip p (σ p) (R p)).mono fun z hz => ⟨⟨p, hp⟩, hz⟩
  obtain ⟨R₂, hR₂⟩ := (v.punctures.image fun p => R p + 1).exists_le
  refine ⟨√(∑ p : v.punctures, C p), max R₁ R₂, fun J u hJ hu hs => ?_⟩
  obtain ⟨f, hf, hfu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hu
  rw [← funext hfu] at hJ
  have hfN (z : v.Domain) (hz : f z ≠ 0) : max R₁ R₂ < N z := by
    have h3 : z ∈ v.interior := fun h => hz (hf.2 z h).self_of_nhds
    exact hs (subset_tsupport u (show u ⟨z, h3⟩ ≠ 0 from hfu ⟨z, h3⟩ ▸ hz))
  have h3 : MeasurableSet {z : surface v | max R₁ R₂ < N z} :=
    (isOpen_lt continuous_const (hN.isExhaustion hX).contMDiff.continuous).measurableSet
  have h4 : ‖(MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J‖ₑ ^ 2 ≤
      (∑ p : v.punctures, C p : ℝ≥0) * ‖surfaceMap hX (hT.memLp hX) J‖ₑ ^ 2 := by
    rw [enorm_sq_eq (f := (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue J)
      (g := fun z : surface v => f z) hJ.fst_ae_eq,
      enorm_sq_eq (surfaceMap_ae_eq hX (hT.memLp hX) hJ)]
    calc
      _ = ∫⁻ z in {z : surface v | max R₁ R₂ < N z}, ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume := by
        rw [← lintegral_indicator h3]
        refine lintegral_congr fun z => ?_
        rw [indicator_apply]
        split_ifs with hz
        · rfl
        · rw [not_not.1 fun h => hz (hfN z h), enorm_zero, zero_pow two_ne_zero]
      _ ≤ ∫⁻ z in ⋃ p : v.punctures, {z : surface v | (z : v.Domain) ∈
          endMap v p (σ p) '' endStrip (σ p) (R p)}, ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume :=
        lintegral_mono_set fun z hz => mem_iUnion.2
          (hR₁ z z.2 ((le_max_left _ _).trans_lt hz))
      _ ≤ ∑' p : v.punctures, ∫⁻ z in {z : surface v | (z : v.Domain) ∈
          endMap v p (σ p) '' endStrip (σ p) (R p)}, ‖f z‖ₑ ^ 2 ∂(surfaceMetric hX).volume :=
        lintegral_iUnion_le _ _
      _ ≤ ∑' p : v.punctures, C p * ∫⁻ z : surface v, ‖surfaceOperator v X T f z‖ₑ ^ 2
          ∂(surfaceMetric hX).volume := ENNReal.tsum_le_tsum fun p => by
        refine (hC p p.2 (R p) (hR p p.2) f hf.1 ((hf.2 p p.2).filter_mono nhdsWithin_le_nhds)
          fun ζ hζ hζ' => ?_).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
        by_contra h4
        have h5 := hfN _ h4
        rw [hR' p p.2 ζ hζ] at h5
        have h6 := hR₂ _ (Finset.mem_image_of_mem _ p.2)
        exact absurd (h5.trans hζ') (not_lt.2 (h6.trans (le_max_right _ _)))
      _ = _ := by rw [tsum_fintype, ← Finset.sum_mul, ENNReal.ofNNReal_finsetSum]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_le_ofReal_iff (by positivity),
    NNReal.coe_sum] at h4
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

end FarFloer.Taubes
