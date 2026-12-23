/-
The form of the constant term of a kernel is closed along conjugate directions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.CrossDensity

/-!
# The form of the constant term along conjugate directions

The integral of the trace of the constant term of a kernel with the variations of the complex
structure is a form of type `(0, 1)` on the parameters.  Its derivative along the conjugate
directions is symmetric: the antisymmetric part is the double integral of an antisymmetric function,
by the residue theorem.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.integral_crossDensity`: the antisymmetric part as
  an integral.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.cderiv_bar_integral_trace`: the symmetry.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful.FormFrame

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (F : FormFrame ι U κ V W) {s : E} {z w : ℂ} (i j : κ)

/-- The covariant derivative of the constant term of a kernel along a conjugate direction. -/
def constDerivBar (N : E → ℂ → ℂ → V →L[ℂ] V) (i : κ) (s : E) (z : ℂ) : V →L[ℂ] V :=
  cderiv (paramVector (conjVector (F.vec i))) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) -
    F.connBar i (s, z) ∘L N s z z + N s z z ∘L F.connBar i (s, z)

namespace IsPoleKernel

variable {F} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N)

include hN

/-- The residue of the form whose derivative `∂̄` gives the density of two variations. -/
theorem tendsto_trace_kernelDerivBar (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun u => (u - z) *
      (traceCLM V (N s z u ∘L F.kernelDerivBar N i s u z ∘L (F.variation j (s, z))†) -
        traceCLM V (N s z u ∘L F.kernelDerivBar N j s u z ∘L (F.variation i (s, z))†))) (𝓝[≠] z)
      (𝓝 (-((π : ℂ)⁻¹ * (traceCLM V (F.constDerivBar N i s z ∘L (F.variation j (s, z))†) -
        traceCLM V (F.constDerivBar N j s z ∘L (F.variation i (s, z))†))))) := by
  obtain ⟨κ₁, σ₁, hκ₁, hσ₁, h₁⟩ := hN.exists_kernelDerivBar_eq i hι hs hz
  obtain ⟨κ₂, σ₂, hκ₂, hσ₂, h₂⟩ := hN.exists_kernelDerivBar_eq j hι hs hz
  have hM := hN.tendsto_smul_right hs hz
  set a := (F.variation i (s, z))† with ha
  set b := (F.variation j (s, z))† with hb
  have hT : ∀ {f : ℂ → V →L[ℂ] V} {x c : V →L[ℂ] V}, Tendsto f (𝓝[≠] z) (𝓝 x) →
      Tendsto (fun u => traceCLM V (((u - z) • N s z u) ∘L f u ∘L c)) (𝓝[≠] z)
        (𝓝 (-((π : ℂ)⁻¹ * traceCLM V (F.proj ∘L x ∘L c)))) := by
    intro f x c hf
    have h3 : Continuous fun p : (V →L[ℂ] V) × (V →L[ℂ] V) => traceCLM V (p.1 ∘L p.2 ∘L c) :=
      (traceCLM V).continuous.comp (continuous_fst.clm_comp (continuous_snd.clm_comp
        continuous_const))
    refine ((h3.tendsto _).comp (hM.prodMk_nhds hf)).trans_eq ?_
    simp
  have hP : ∀ (x : V →L[ℂ] V) (i : κ), traceCLM V (F.proj ∘L x ∘L (F.variation i (s, z))†) =
      traceCLM V (x ∘L (F.variation i (s, z))†) := fun x i => by
    rw [traceCLM_comp_comm, ContinuousLinearMap.comp_assoc,
      (F.adjoint_variation_comp_proj i hs hz).1]
  have h3 : Tendsto (fun u => (conj (u - z) * ((π : ℂ) * (u - z))⁻¹) *
      (traceCLM V (((u - z) • N s z u) ∘L σ₁ u ∘L b) -
        traceCLM V (((u - z) • N s z u) ∘L σ₂ u ∘L a))) (𝓝[≠] z) (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero ⟨‖(π : ℂ)⁻¹‖, eventually_map.2
      (Eventually.of_forall fun u => ?_)⟩ ?_
    · rw [Function.comp_apply, mul_inv, mul_left_comm, norm_mul, norm_mul, RCLike.norm_conj,
        norm_inv (u - z)]
      exact mul_le_of_le_one_right (norm_nonneg _) (mul_inv_le_one)
    · have h4 := (hT (c := b) hσ₁).sub (hT (c := a) hσ₂)
      rw [hP, hP, traceCLM_comp_comm, sub_self] at h4
      exact h4
  have h5 := ((hT (c := b) hκ₁).sub (hT (c := a) hκ₂)).add h3
  rw [hP, hP, add_zero, ← neg_sub', ← mul_sub] at h5
  refine h5.congr' ?_
  filter_upwards [h₁, h₂] with u e₁ e₂
  rw [e₁, e₂]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_add, map_smul, smul_eq_mul]
  ring

/-- **The integral of the density of two variations.** -/
theorem integral_crossDensity [FiniteDimensional ℝ E] (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    ∫ u, χ u • F.crossDensity N i j s z u =
      traceCLM V (F.constDerivBar N i s z ∘L (F.variation j (s, z))†) -
        traceCLM V (F.constDerivBar N j s z ∘L (F.variation i (s, z))†) := by
  set q : ℂ → ℂ := fun u =>
    traceCLM V (N s z u ∘L F.kernelDerivBar N i s u z ∘L (F.variation j (s, z))†) -
      traceCLM V (N s z u ∘L F.kernelDerivBar N j s u z ∘L (F.variation i (s, z))†) with hq
  let L : κ → κ → (W →L[ℂ] V) →L[ℂ] ℂ := fun i j =>
    traceCLM V ∘L (ContinuousLinearMap.compL ℂ V W V).flip
      (covForms (paramVector (conjVector (F.vec i))) F.frame (F.connBar i) (s, z) ∘L
        (F.variation j (s, z))†)
  have hdual := hN.isPoleBounded_dual hι hχ hs
  have hcross := hN.isPoleBounded_crossDensity i j hs
  have hint1 := integrable_smul_of_locallyIntegrableOn (hdual.locallyIntegrableOn hι hz)
    hχ.contDiff.continuous hχ.hasCompactSupport hχ.tsupport_subset
  have hint2 := integrable_smul_of_locallyIntegrableOn (hcross.locallyIntegrableOn hι hz)
    hχ.contDiff.continuous hχ.hasCompactSupport hχ.tsupport_subset
  have hNr : ∀ u ∈ upperHalfPlaneSet, OffOrbit ι z u → ContDiffAt ℝ ∞ (fun u => N s z u) u :=
    fun u hu h => (hN.contDiffAt s hs z hz u hu h).comp u (f := fun u : ℂ => (s, z, u))
      (by fun_prop)
  have hK : ∀ i, ∀ u ∈ upperHalfPlaneSet, OffOrbit ι u z →
      ContDiffAt ℝ ∞ (fun u => F.kernelDerivBar N i s u z) u := fun i u hu h =>
    ContDiffAt.comp (g := fun p : E × ℂ => F.kernelDerivBar N i p.1 p.2 z)
      (f := fun u : ℂ => (s, u)) u (hN.contDiffAt_kernelDerivBar i hι hs hu hz h) (by fun_prop)
  have hNK : ∀ i (c : V →L[ℂ] V), ∀ u ∈ upperHalfPlaneSet, OffOrbit ι z u → ContDiffAt ℝ ∞
      (fun u => N s z u ∘L F.kernelDerivBar N i s u z ∘L c) u := fun i c u hu h =>
    contDiffAt_clm_comp (hNr u hu h) (contDiffAt_clm_comp (hK i u hu (h.symm hu)) contDiffAt_const)
  have htr : ∀ {f : ℂ → V →L[ℂ] V} {u : ℂ}, ContDiffAt ℝ ∞ f u →
      ContDiffAt ℝ ∞ (fun u => traceCLM V (f u)) u := fun hf =>
    ((traceCLM V).restrictScalars ℝ).contDiff.contDiffAt.comp _ hf
  have key := hχ.integral_eq_neg_sum_of_tendsto hι (F := {z}) (q := q)
    (D := fun u => F.crossDensity N i j s z u - (L i j - L j i)
      (F.proj ∘L N s z u ∘L F.dual χ (s, u)))
    (r := fun _ => -((π : ℂ)⁻¹ * (traceCLM V (F.constDerivBar N i s z ∘L (F.variation j (s, z))†) -
        traceCLM V (F.constDerivBar N j s z ∘L (F.variation i (s, z))†)))) (by simpa using hz)
    (by simpa using fun γ h => hfree γ z hz h) (fun u hu h => ?_) (fun γ u hu h => ?_)
    (by simpa using hN.tendsto_trace_kernelDerivBar i j hι hs hz) ?_ fun u hu h => ?_
  · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [Finset.sum_singleton, neg_mul_neg, mul_inv_cancel_left₀ hπ] at key
    rw [← key]
    have e1 := ((L i j - L j i).restrictScalars ℝ).integral_comp_comm hint1
    rw [hN.integral_proj_comp_dual hι hfree hχ hs hz, map_zero] at e1
    simp only [smul_sub]
    rw [integral_sub hint2, sub_eq_self.2]
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) e1
      simp only [map_smul]
      rfl
    · exact (((L i j - L j i).restrictScalars ℝ).integrable_comp hint1).congr
        (ae_of_all _ fun u => map_smul ((L i j - L j i).restrictScalars ℝ) _ _)
  · have h1 := h z (by simp)
    exact ((htr (hNK i _ u hu h1)).sub (htr (hNK j _ u hu h1))).of_le (by norm_num)
  · have h1 := h z (by simp)
    have h2 := OffOrbit.symm h1 hu
    simp only [hq]
    rw [hN.kernelDerivBar_moebius_left i hs γ hu hz h2,
      hN.kernelDerivBar_moebius_left j hs γ hu hz h2, ← hN.moebius_right s hs γ z hz u hu h1]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, map_smul, smul_eq_mul]
    ring
  · refine (hcross.locallyIntegrableOn hι hz).sub fun x hx => ?_
    obtain ⟨t, ht, hi⟩ := hdual.locallyIntegrableOn hι hz x hx
    exact ⟨t, ht, (L i j - L j i).integrable_comp hi⟩
  · have h1 := h z (by simp)
    have h2 := OffOrbit.symm h1 hu
    have h3 : ∀ i (c : V →L[ℂ] V), dzbar (fun u => traceCLM V (N s z u ∘L
        F.kernelDerivBar N i s u z ∘L c)) u = traceCLM V (N s z u ∘L
          ((F.variation i (s, u))† ∘L N s u z - F.dual χ (s, u) ∘L covForms (paramVector (conjVector
            (F.vec i))) F.frame (F.connBar i) (s, z)) ∘L c) := fun i c => by
      have h4 := hN.dzbar_right s hs z hz u hu h1
      have h5 := hN.dzbar_kernelDerivBar i hι hχ hs hu hz h2
      rw [dzbar_eq_cderiv] at h4 h5 ⊢
      rw [cderiv_clm (traceCLM V) ((hNK i c u hu h1).differentiableAt (by simp)),
        cderiv_comp ((hNr u hu h1).differentiableAt (by simp))
          ((contDiffAt_clm_comp (hK i u hu h2) contDiffAt_const).differentiableAt (by simp)), h4,
        cderiv_comp ((hK i u hu h2).differentiableAt (by simp)) (differentiableAt_const c), h5,
        cderiv_const]
      simp
    have h6 : ∀ i j, L i j (F.proj ∘L N s z u ∘L F.dual χ (s, u)) = traceCLM V (N s z u ∘L
        F.dual χ (s, u) ∘L covForms (paramVector (conjVector (F.vec i))) F.frame (F.connBar i)
          (s, z) ∘L (F.variation j (s, z))†) := fun i j => by
      have h7 := (F.adjoint_variation_comp_proj j hs hz).1
      refine (traceCLM_comp_comm F.proj (N s z u ∘L F.dual χ (s, u) ∘L covForms (paramVector
        (conjVector (F.vec i))) F.frame (F.connBar i) (s, z) ∘L (F.variation j (s, z))†)).trans ?_
      simp only [ContinuousLinearMap.comp_assoc, h7]
    rw [hq, dzbar_sub ((htr (hNK i _ u hu h1)).differentiableAt (by simp))
      ((htr (hNK j _ u hu h1)).differentiableAt (by simp)), h3, h3, _root_.sub_apply, h6, h6,
      crossDensity]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc, map_sub]
    ring

/-- **The form of the constant term is closed along the conjugate directions.** -/
theorem cderiv_bar_integral_trace [FiniteDimensional ℝ E] (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) (hflat : ∀ z ∈ upperHalfPlaneSet,
      cderiv (paramVector (conjVector (F.vec i))) (fun p => (F.variation j p)†) (s, z) +
          (F.variation j (s, z))† ∘L F.connBar i (s, z) -
            F.connBar i (s, z) ∘L (F.variation j (s, z))† =
        cderiv (paramVector (conjVector (F.vec j))) (fun p => (F.variation i p)†) (s, z) +
          (F.variation i (s, z))† ∘L F.connBar j (s, z) -
            F.connBar j (s, z) ∘L (F.variation i (s, z))†) :
    cderiv (conjVector (F.vec i))
        (fun r => ∫ z, χ z • traceCLM V (N r z z ∘L (F.variation j (r, z))†)) s =
      cderiv (conjVector (F.vec j))
        (fun r => ∫ z, χ z • traceCLM V (N r z z ∘L (F.variation i (r, z))†)) s := by
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun p : E × ℂ => N p.1 p.2 p.2) p :=
    fun p hp => hN.contDiffAt_constTerm hp.1 hp.2
  have hv : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun p => (F.variation i p)†) p :=
    fun i p hp => contDiffAt_adjoint ((contDiffAt_cderiv ((F.contDiffOn_conn i).contDiffAt
      (F.isOpen_prod.mem_nhds hp))).congr_of_eventuallyEq (eventually_of_mem
        (F.isOpen_prod.mem_nhds hp) fun q hq => F.variation_eq i hq.1 hq.2))
  have hf : ∀ i, ContDiffOn ℝ ∞ (fun p : E × ℂ => traceCLM V (N p.1 p.2 p.2 ∘L (F.variation i p)†))
      (U ×ˢ upperHalfPlaneSet) := fun i p hp =>
    (((traceCLM V).restrictScalars ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_clm_comp (hn p hp) (hv i p hp))).contDiffWithinAt
  have hint : ∀ i j, Integrable fun z => χ z • cderiv (paramVector (conjVector (F.vec i)))
      (fun p : E × ℂ => traceCLM V (N p.1 p.2 p.2 ∘L (F.variation j p)†)) (s, z) := fun i j =>
    integrable_cutoff hχ fun z hz => (ContinuousAt.comp (f := fun z : ℂ => (s, z))
      (contDiffAt_cderiv ((hf j).contDiffAt (F.isOpen_prod.mem_nhds ⟨hs, hz⟩))).continuousAt
        (by fun_prop)).continuousWithinAt
  have hd : ∀ i j, ∀ z ∈ upperHalfPlaneSet, cderiv (paramVector (conjVector (F.vec i)))
      (fun p : E × ℂ => traceCLM V (N p.1 p.2 p.2 ∘L (F.variation j p)†)) (s, z) =
        traceCLM V (F.constDerivBar N i s z ∘L (F.variation j (s, z))†) + traceCLM V (N s z z ∘L
          (cderiv (paramVector (conjVector (F.vec i))) (fun p => (F.variation j p)†) (s, z) +
            (F.variation j (s, z))† ∘L F.connBar i (s, z) -
              F.connBar i (s, z) ∘L (F.variation j (s, z))†)) := fun i j z hz => by
    have h1 := hn _ (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)
    have h2 := hv j _ (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)
    rw [cderiv_clm (traceCLM V) ((contDiffAt_clm_comp h1 h2).differentiableAt t),
      cderiv_comp (h1.differentiableAt t) (h2.differentiableAt t), constDerivBar]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, map_add, map_sub,
      ContinuousLinearMap.comp_assoc]
    rw [traceCLM_comp_comm (F.connBar i (s, z)), ContinuousLinearMap.comp_assoc]
    ring
  rw [cderiv_integral hχ F.isOpen (hf j) hs, cderiv_integral hχ F.isOpen (hf i) hs, ← sub_eq_zero,
    ← integral_sub (hint i j) (hint j i), ← hN.integral_integral_crossDensity i j hι hχ hs]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  · beta_reduce
    rw [hd i j z hz, hd j i z hz, hflat z hz, hN.integral_crossDensity i j hι hfree hχ hs hz,
      ← smul_sub, add_sub_add_right_eq_sub]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end IsPoleKernel

end FurtherTheory.Faithful.FormFrame
