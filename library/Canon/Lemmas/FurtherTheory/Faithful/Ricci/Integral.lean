/-
The curvature identity integrated over the surface.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Identity
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# The integrated curvature identity

For families on a product of a parameter space and the half-plane the derivatives along parameters
are taken under the integral over a quotient of the half-plane, and exact terms integrate to zero.
The pointwise identity of `Identity` becomes a formula for the derivative of the integral of
`tr (n β) + tr (ε D)`.

## Main results

* `FurtherTheory.Faithful.cderiv_integral`: differentiation under the integral.
* `FurtherTheory.Faithful.cderiv_integral_density`: the integrated identity.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (E) in
/-- The vector `∂/∂z̄` of the second factor. -/
def barVector : (E × ℂ) × (E × ℂ) :=
  ((0, 2⁻¹), (0, I / 2))

/-- A complexified vector of the first factor. -/
def paramVector (ξ : E × E) : (E × ℂ) × (E × ℂ) :=
  ((ξ.1, 0), (ξ.2, 0))

/-- The derivative along `∂/∂z̄` is that of the restriction to a fibre. -/
theorem cderiv_barVector {f : E × ℂ → V} {s : E} {z : ℂ} (hf : DifferentiableAt ℝ f (s, z)) :
    cderiv (barVector E) f (s, z) = dzbar (fun w => f (s, w)) z := by
  have h : ∀ v, fderiv ℝ (fun w => f (s, w)) z v = fderiv ℝ f (s, z) (0, v) := fun v => by
    have e := (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
    exact (DFunLike.congr_fun e v).trans (by simp)
  rw [dzbar, h, h, cderiv, barVector, smul_add, smul_smul]
  have e1 : ((0 : E), (2⁻¹ : ℂ)) = (2⁻¹ : ℝ) • ((0 : E), (1 : ℂ)) := by
    simp [Complex.real_smul]
  have e2 : ((0 : E), I / 2) = (2⁻¹ : ℝ) • ((0 : E), I) := by
    simp [Complex.real_smul, div_eq_inv_mul]
  rw [e1, e2, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  congr 2 <;> simp [mul_comm]

/-- The derivative along a parameter is that of the restriction to a slice. -/
theorem cderiv_paramVector {f : E × ℂ → V} {s : E} {z : ℂ} {ξ : E × E}
    (hf : DifferentiableAt ℝ f (s, z)) :
    cderiv (paramVector ξ) f (s, z) = cderiv ξ (fun r => f (r, z)) s := by
  have h : ∀ v, fderiv ℝ (fun r => f (r, z)) s v = fderiv ℝ f (s, z) (v, 0) := fun v => by
    have e := (HasFDerivAt.comp (f := fun r : E => (r, z)) s hf.hasFDerivAt
      (hasFDerivAt_prodMk_left s z)).fderiv
    exact (DFunLike.congr_fun e v).trans (by simp)
  rw [cderiv, cderiv, h, h, paramVector]

/-- An integral over a cut-off is one over its support. -/
theorem integral_cutoff_eq_setIntegral (f : ℂ → V) :
    ∫ z, χ z • f z = ∫ z in tsupport χ, χ z • f z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]).symm

/-- An integrand cut off on the surface is integrable. -/
theorem integrable_cutoff (hχ : IsCutoff ι χ) {f : ℂ → V}
    (hf : ContinuousOn f upperHalfPlaneSet) : Integrable fun z => χ z • f z :=
  Continuous.integrable_of_hasCompactSupport (ContinuousOn.continuous_of_tsupport_subset
    (hχ.contDiff.continuous.continuousOn.smul hf) isOpen_upperHalfPlaneSet
    ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset)) hχ.hasCompactSupport.smul_right

/-- **Integrals over the surface** of invariant densities do not depend on the cut-off. -/
theorem integral_cutoff_congr (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) {χ' : ℂ → ℝ}
    (hχ' : IsCutoff ι χ') {f : ℂ → ℂ} (hf : ContinuousOn f upperHalfPlaneSet)
    (hfγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖deriv (moebius (ι γ)) z‖ ^ 2 • f (moebius (ι γ) z) = f z) :
    ∫ z, χ z • f z = ∫ z, χ' z • f z := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    (h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport hχ.tsupport_subset
      hχ.periodize_eq (q := fun z => χ' z • f z)
      (ContinuousOn.continuous_of_tsupport_subset (hχ'.contDiff.continuous.continuousOn.smul hf)
        isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans hχ'.tsupport_subset))
      hχ'.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left _ _).trans hχ'.tsupport_subset))
  by_cases hz : χ z = 0
  · simp [hz]
  have hz' := hχ.tsupport_subset (subset_tsupport _ hz)
  refine congrArg (χ z • ·) ((hχ'.finsum_smul h hz' (f z)).symm.trans (finsum_congr fun γ => ?_))
  rw [smul_comm, hfγ γ z hz']

section Parameter

variable [FiniteDimensional ℝ E] [CompleteSpace V] {U : Set E} {s : E}

/-- An integral over the surface of a smooth family is smooth in the parameter. -/
theorem contDiffOn_integral_cutoff (hχ : IsCutoff ι χ) (hU : IsOpen U) {f : E × ℂ → V}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ upperHalfPlaneSet)) :
    ContDiffOn ℝ ∞ (fun r => ∫ z, χ z • f (r, z)) U := by
  simp only [integral_cutoff_eq_setIntegral]
  exact ParametricSetIntegral.contDiffOn_setIntegral hU
    isOpen_upperHalfPlaneSet.uniqueDiffOn hχ.hasCompactSupport.isCompact hχ.tsupport_subset
    hχ.contDiff.continuous.continuousOn hf

/-- **Differentiation under the integral over the surface.** -/
theorem cderiv_integral (hχ : IsCutoff ι χ) (hU : IsOpen U) {f : E × ℂ → V}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ upperHalfPlaneSet)) (hs : s ∈ U) (ξ : E × E) :
    cderiv ξ (fun r => ∫ z, χ z • f (r, z)) s =
      ∫ z, χ z • cderiv (paramVector ξ) f (s, z) := by
  have hUH : IsOpen (U ×ˢ upperHalfPlaneSet) := hU.prod isOpen_upperHalfPlaneSet
  have key : ∀ v, fderiv ℝ (fun r => ∫ z, χ z • f (r, z)) s v =
      ∫ z, χ z • fderiv ℝ f (s, z) (v, 0) := fun v => by
    simp only [integral_cutoff_eq_setIntegral]
    rw [ParametricSetIntegral.fderiv_setIntegral_apply hU isOpen_upperHalfPlaneSet.uniqueDiffOn
      hχ.hasCompactSupport.isCompact hχ.tsupport_subset hχ.contDiff.continuous.continuousOn
      (hf.of_le (by norm_num)) hs]
    refine setIntegral_congr_fun hχ.hasCompactSupport.isCompact.measurableSet fun z hz => ?_
    rw [fderivWithin_of_isOpen hUH (mk_mem_prod hs (hχ.tsupport_subset hz))]
  have hint : ∀ v, Integrable fun z => χ z • fderiv ℝ f (s, z) (v, 0) := fun v => by
    have hc : ContinuousOn (fun z => fderiv ℝ f (s, z) (v, 0)) upperHalfPlaneSet :=
      ((hf.continuousOn_fderiv_of_isOpen hUH (by norm_num)).comp (by fun_prop)
        fun z hz => mk_mem_prod hs hz).clm_apply continuousOn_const
    exact integrable_cutoff hχ hc
  rw [cderiv, key, key, ← integral_smul]
  refine (integral_add (hint _) ((hint _).smul I)).symm.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [cderiv, paramVector, smul_add, Pi.smul_apply]
  rw [smul_comm]

end Parameter

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [FiniteDimensional ℝ E] {U : Set E} {s : E}

/-- **The integrated identity.** -/
theorem cderiv_integral_density (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (hU : IsOpen U)
    (hs : s ∈ U) {ξ η : E × E} {A A' n α : E × ℂ → V →L[ℂ] V} {Θ : E × ℂ → V →L[ℂ] W}
    {ε σ : E × ℂ → W →L[ℂ] V} {G : E → W →L[ℂ] W} {c : ℂ}
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ upperHalfPlaneSet))
    (hA' : ContDiffOn ℝ ∞ A' (U ×ˢ upperHalfPlaneSet))
    (hn : ContDiffOn ℝ ∞ n (U ×ˢ upperHalfPlaneSet))
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ upperHalfPlaneSet))
    (hε : ContDiffOn ℝ ∞ ε (U ×ˢ upperHalfPlaneSet))
    (hσ : ContDiffOn ℝ ∞ σ (U ×ˢ upperHalfPlaneSet)) (hG : ContDiffOn ℝ ∞ G U)
    (h1 : ∀ p ∈ U ×ˢ upperHalfPlaneSet, cderiv (barVector E) A p = 0)
    (h2 : ∀ p ∈ U ×ˢ upperHalfPlaneSet, cderiv (barVector E) Θ p = 0)
    (h3 : ∀ p ∈ U ×ˢ upperHalfPlaneSet,
      cderiv (paramVector ξ) Θ p = G p.1 ∘L Θ p - Θ p ∘L A p)
    (h4 : ∀ z ∈ upperHalfPlaneSet, cderiv (barVector E) n (s, z) = -(ε (s, z) ∘L Θ (s, z)))
    (h5 : ∀ z ∈ upperHalfPlaneSet, cderiv (paramVector ξ) n (s, z) = σ (s, z) ∘L Θ (s, z) +
      c • α (s, z) + A (s, z) ∘L n (s, z) - n (s, z) ∘L A (s, z))
    (h6 : ∀ z ∈ upperHalfPlaneSet, cderiv (paramVector ξ) ε (s, z) = A (s, z) ∘L ε (s, z) -
      cderiv (barVector E) σ (s, z) - ε (s, z) ∘L G s)
    (h7 : ∫ z, χ z • (Θ (s, z) ∘L ε (s, z)) = ContinuousLinearMap.id ℂ W)
    (hα : ContinuousOn (fun z => α (s, z)) upperHalfPlaneSet)
    (h8 : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ θ : E × ℂ → ℂ,
      (θ = fun p => traceCLM V (σ p ∘L covForms (paramVector η) Θ A' p) +
        traceCLM V (n p ∘L curvature (paramVector ξ) (paramVector η) A A' p)) →
      θ (s, moebius (ι γ) z) * deriv (moebius (ι γ)) z = θ (s, z)) :
    cderiv ξ (fun r => ∫ z, χ z • (traceCLM V (n (r, z) ∘L (-cderiv (barVector E) A' (r, z))) +
        traceCLM V (ε (r, z) ∘L covForms (paramVector η) Θ A' (r, z)))) s =
      (c * ∫ z, χ z • traceCLM V (α (s, z) ∘L (-cderiv (barVector E) A' (s, z)))) +
        traceCLM W (cderiv η G s) := by
  have hUH : IsOpen (U ×ˢ upperHalfPlaneSet) := hU.prod isOpen_upperHalfPlaneSet
  have hmem : ∀ p ∈ U ×ˢ upperHalfPlaneSet, U ×ˢ upperHalfPlaneSet ∈ 𝓝 p := fun p hp =>
    hUH.mem_nhds hp
  set κ : E × ℂ → ℂ := fun p => traceCLM V (n p ∘L (-cderiv (barVector E) A' p)) +
    traceCLM V (ε p ∘L covForms (paramVector η) Θ A' p) with hκdef
  set θ : E × ℂ → ℂ := fun p => traceCLM V (σ p ∘L covForms (paramVector η) Θ A' p) +
    traceCLM V (n p ∘L curvature (paramVector ξ) (paramVector η) A A' p) with hθdef
  have hGa : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun p : E × ℂ => G p.1) p :=
    fun p hp => (hG.contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
  have hcov : ∀ p ∈ U ×ˢ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (covForms (paramVector η) Θ A') p := fun p hp =>
    (contDiffAt_cderiv (hΘ.contDiffAt (hmem p hp))).add
      (contDiffAt_clm_comp (hΘ.contDiffAt (hmem p hp)) (hA'.contDiffAt (hmem p hp)))
  have hcurv : ∀ p ∈ U ×ˢ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (curvature (paramVector ξ) (paramVector η) A A') p := fun p hp =>
    (((contDiffAt_cderiv (hA'.contDiffAt (hmem p hp))).sub
      (contDiffAt_cderiv (hA.contDiffAt (hmem p hp)))).sub
      (contDiffAt_clm_comp (hA.contDiffAt (hmem p hp)) (hA'.contDiffAt (hmem p hp)))).add
      (contDiffAt_clm_comp (hA'.contDiffAt (hmem p hp)) (hA.contDiffAt (hmem p hp)))
  have htr : ∀ {f : E × ℂ → V →L[ℂ] V} {p}, ContDiffAt ℝ ∞ f p →
      ContDiffAt ℝ ∞ (fun q => traceCLM V (f q)) p := fun hf =>
    ((traceCLM V).restrictScalars ℝ).contDiff.contDiffAt.comp _ hf
  have hκ : ContDiffOn ℝ ∞ κ (U ×ˢ upperHalfPlaneSet) := fun p hp =>
    ((htr (contDiffAt_clm_comp (hn.contDiffAt (hmem p hp))
      (contDiffAt_cderiv (hA'.contDiffAt (hmem p hp))).neg)).add
      (htr (contDiffAt_clm_comp (hε.contDiffAt (hmem p hp)) (hcov p hp)))).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ θ (U ×ˢ upperHalfPlaneSet) := fun p hp =>
    ((htr (contDiffAt_clm_comp (hσ.contDiffAt (hmem p hp)) (hcov p hp))).add
      (htr (contDiffAt_clm_comp (hn.contDiffAt (hmem p hp)) (hcurv p hp)))).contDiffWithinAt
  have hpt : ∀ z ∈ upperHalfPlaneSet, cderiv (paramVector ξ) κ (s, z) =
      c * traceCLM V (α (s, z) ∘L (-cderiv (barVector E) A' (s, z))) +
        traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) - cderiv (barVector E) θ (s, z) := by
    intro z hz
    have hp : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
    have hG' : cderiv (paramVector η) (fun p : E × ℂ => G p.1) (s, z) = cderiv η G s :=
      cderiv_paramVector ((hGa _ hp).differentiableAt (by simp))
    rw [← hG']
    exact cderiv_density (hA.contDiffAt (hmem _ hp)) (hA'.contDiffAt (hmem _ hp))
      (hn.contDiffAt (hmem _ hp)) (hΘ.contDiffAt (hmem _ hp)) (hε.contDiffAt (hmem _ hp))
      (hσ.contDiffAt (hmem _ hp)) (hGa _ hp) (eventually_of_mem (hmem _ hp) h1)
      (eventually_of_mem (hmem _ hp) h2) (eventually_of_mem (hmem _ hp) h3) (h4 z hz) (h5 z hz)
      (h6 z hz)
  have hsl : MapsTo (fun z : ℂ => (s, z)) upperHalfPlaneSet (U ×ˢ upperHalfPlaneSet) :=
    fun z hz => ⟨hs, hz⟩
  have hsc : ContinuousOn (fun z : ℂ => (s, z)) upperHalfPlaneSet := by fun_prop
  have hB : ContinuousOn (fun z => -cderiv (barVector E) A' (s, z)) upperHalfPlaneSet :=
    ContinuousOn.neg (ContinuousOn.comp (t := U ×ˢ upperHalfPlaneSet) (fun p hp =>
      (contDiffAt_cderiv (hA'.contDiffAt (hmem p hp))).continuousAt.continuousWithinAt) hsc hsl)
  have hT : ContinuousOn (fun z => Θ (s, z) ∘L ε (s, z)) upperHalfPlaneSet :=
    (hΘ.continuousOn.comp hsc hsl).clm_comp (hε.continuousOn.comp hsc hsl)
  have hi1 : Integrable fun z => χ z • (c * traceCLM V (α (s, z) ∘L
      (-cderiv (barVector E) A' (s, z)))) := integrable_cutoff hχ
    (continuousOn_const.mul ((traceCLM V).continuous.comp_continuousOn (hα.clm_comp hB)))
  have e2 : ∀ z, traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) =
      (traceCLM W ∘L ContinuousLinearMap.compL ℂ W W W (cderiv η G s)) (Θ (s, z) ∘L ε (s, z)) :=
    fun z => by
      rw [← traceCLM_comp_comm]
      rfl
  have hi2 : Integrable fun z => χ z • traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) := by
    simp only [e2]
    exact integrable_cutoff hχ (ContinuousLinearMap.continuous _ |>.comp_continuousOn hT)
  have e3 : ∀ z ∈ upperHalfPlaneSet, cderiv (barVector E) θ (s, z) = dzbar (fun w => θ (s, w)) z :=
    fun z hz => cderiv_barVector ((hθ.contDiffAt (hmem _ ⟨hs, hz⟩)).differentiableAt (by simp))
  have hθs : ContDiffOn ℝ 1 (fun w => θ (s, w)) upperHalfPlaneSet :=
    (hθ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn hsl
  have hi3 : Integrable fun z => χ z • dzbar (fun w => θ (s, w)) z :=
    integrable_cutoff hχ (continuousOn_dz isOpen_upperHalfPlaneSet hθs).2
  have e4 : ∀ z, χ z • cderiv (paramVector ξ) κ (s, z) =
      χ z • (c * traceCLM V (α (s, z) ∘L (-cderiv (barVector E) A' (s, z)))) +
        χ z • traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) -
        χ z • dzbar (fun w => θ (s, w)) z := fun z => by
    by_cases hz : z ∈ upperHalfPlaneSet
    · rw [hpt z hz, e3 z hz, smul_sub, smul_add]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  refine (cderiv_integral hχ hU hκ hs ξ).trans
    ((integral_congr_ae (Eventually.of_forall e4)).trans ?_)
  have hi12 : Integrable fun z => χ z • (c * traceCLM V (α (s, z) ∘L
      (-cderiv (barVector E) A' (s, z)))) +
      χ z • traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) := hi1.add hi2
  have e5 : ∫ z, χ z • (c * traceCLM V (α (s, z) ∘L (-cderiv (barVector E) A' (s, z)))) =
      c * ∫ z, χ z • traceCLM V (α (s, z) ∘L (-cderiv (barVector E) A' (s, z))) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_smul_comm _ _ _ |>.symm)
  have e6 : ∫ z, χ z • traceCLM V (ε (s, z) ∘L cderiv η G s ∘L Θ (s, z)) =
      traceCLM W (cderiv η G s) := by
    have e := (traceCLM W ∘L ContinuousLinearMap.compL ℂ W W W (cderiv η G s)).integral_comp_comm
      (integrable_cutoff hχ hT)
    rw [h7] at e
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (e.trans (by simp))
    simp only [e2, ← Complex.coe_smul, map_smul]
  rw [integral_sub hi12 hi3, integral_add hi1 hi2,
    hχ.integral_dzbar_eq_zero h hθs fun γ z hz => h8 γ z hz θ rfl, sub_zero, e5, e6]

end FurtherTheory.Faithful
