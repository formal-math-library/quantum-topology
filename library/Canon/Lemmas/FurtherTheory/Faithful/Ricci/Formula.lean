/-
The derivative of the form that the constant term of a kernel defines on the parameters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Coefficient

/-!
# The curvature formula

The integral of the trace of the constant term of a kernel with a variation of the complex structure
of the bundle is a form of type `(0, 1)` on the parameters.  Its derivative along a direction is, up
to the trace form of the variations, the derivative of the trace of the connection of the bundle of
forms, that is the Ricci curvature of the `L²` metric.

## Main definition

* `FurtherTheory.Faithful.FormFrame.variation`: the variations.

## Main result

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.cderiv_integral_trace`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful.FormFrame

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (F : FormFrame ι U κ V W)
  {s : E} {z : ℂ}

/-- The derivative of a connection form along the surface: the variation of the complex structure of
the bundle along the conjugate direction is its adjoint. -/
def variation (i : κ) (p : E × ℂ) : V →L[ℂ] V :=
  deriv (fun u => F.conn i (p.1, u)) p.2

/-- The variation is the derivative `∂` of the connection form. -/
theorem variation_eq (i : κ) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    F.variation i (s, z) = cderiv (conjVector (barVector E)) (F.conn i) (s, z) := by
  have hd := ((F.contDiffOn_conn i).contDiffAt (F.isOpen_prod.mem_nhds
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))).differentiableAt (by simp)
  have hc := (F.differentiableOn_conn i hs).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have e1 := cderiv_comp_of_hasFDerivAt (f := F.conn i) (g := fun u => (s, u)) (y := z) hd
    (hasFDerivAt_prodMk_right s z) ((2⁻¹ : ℂ), -(I / 2))
  have h := (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [cderiv, h] at e1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_smul, ← add_smul] at e1
  rw [show (2⁻¹ : ℂ) + I * -(I / 2) = 1 by linear_combination (-1 / 2 : ℂ) * I_sq, one_smul] at e1
  rw [variation, e1]
  simp [conjVector, barVector]

/-- The variation is the derivative `∂̄` of the connection form along the conjugate direction. -/
theorem dbar_connBar (i : κ) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    -cderiv (barVector E) (F.connBar i) (s, z) = (F.variation i (s, z))† := by
  have hd := ((F.contDiffOn_conn i).contDiffAt (F.isOpen_prod.mem_nhds
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))).differentiableAt (by simp)
  have e : cderiv (barVector E) (F.connBar i) (s, z) =
      -(cderiv (conjVector (barVector E)) (F.conn i) (s, z))† :=
    cderiv_neg.trans (congrArg _ (cderiv_adjoint hd))
  rw [e, neg_neg, F.variation_eq i hs hz]

/-- Traces of curvatures with the projection vanish. -/
theorem trace_proj_comp_curvature (i j : κ) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    traceCLM V (F.proj ∘L curvature (paramVector (F.vec i)) (paramVector (conjVector (F.vec j)))
      (F.conn i) (F.connBar j) (s, z)) = 0 := by
  have hn := F.isOpen_prod.mem_nhds (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)
  have h1 : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, traceCLM V (F.proj ∘L F.conn i p) = 0 :=
    fun i p hp => by
    rw [F.proj_comp_conn i p hp, F.trace_conn i p hp]
  have h2 : ∀ i, ∀ p ∈ U ×ˢ upperHalfPlaneSet, traceCLM V (F.proj ∘L F.connBar i p) = 0 :=
    fun i p hp => by
      rw [connBar, ContinuousLinearMap.comp_neg, map_neg, ← F.adjoint_proj,
        ← ContinuousLinearMap.adjoint_comp, F.conn_comp_proj i p hp, traceCLM_adjoint,
        F.trace_conn i p hp, map_zero, neg_zero]
  have key : ∀ {A : E × ℂ → V →L[ℂ] V} (ξ : (E × ℂ) × (E × ℂ)),
      ContDiffOn ℝ ∞ A (U ×ˢ upperHalfPlaneSet) →
      (∀ p ∈ U ×ˢ upperHalfPlaneSet, traceCLM V (F.proj ∘L A p) = 0) →
        traceCLM V (F.proj ∘L cderiv ξ A (s, z)) = 0 := fun {A} ξ hA h0 => by
    have e := cderiv_clm (ξ := ξ) (traceCLM V ∘L ContinuousLinearMap.compL ℂ V V V F.proj)
      ((hA.contDiffAt hn).differentiableAt (by simp))
    refine e.symm.trans ((cderiv_congr (eventually_of_mem hn h0)).trans (cderiv_const _))
  have e1 : traceCLM V (F.proj ∘L F.conn i (s, z) ∘L F.connBar j (s, z)) =
      traceCLM V (F.proj ∘L F.connBar j (s, z) ∘L F.conn i (s, z)) := by
    rw [← ContinuousLinearMap.comp_assoc, F.proj_comp_conn i _ ⟨hs, hz⟩,
      ← ContinuousLinearMap.comp_assoc, traceCLM_comp_comm (F.proj ∘L F.connBar j (s, z)),
      ← ContinuousLinearMap.comp_assoc, F.conn_comp_proj i _ ⟨hs, hz⟩]
  simp only [curvature, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, map_add,
    map_sub,
    key _ (F.contDiffOn_connBar j) (h2 j), key _ (F.contDiffOn_conn i) (h1 i), e1]
  ring

/-- Curvatures are twisted functions. -/
theorem curvature_moebius (i j : κ) (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    curvature (paramVector (F.vec i)) (paramVector (conjVector (F.vec j))) (F.conn i) (F.connBar j)
      (s, moebius (ι γ) z) ∘L repMap F.rep γ s = repMap F.rep γ s ∘L
        curvature (paramVector (F.vec i)) (paramVector (conjVector (F.vec j))) (F.conn i)
          (F.connBar j) (s, z) := by
  have hd : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ (F.conn i) (s, w) ∧
      DifferentiableAt ℝ (F.connBar j) (s, w) := fun w hw =>
    have hn := F.isOpen_prod.mem_nhds (⟨hs, hw⟩ : (s, w) ∈ U ×ˢ upperHalfPlaneSet)
    ⟨((F.contDiffOn_conn i).contDiffAt hn).differentiableAt (by simp),
      ((F.contDiffOn_connBar j).contDiffAt hn).differentiableAt (by simp)⟩
  have hs' : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ (fun t => F.conn i (t, w)) s ∧
      DifferentiableAt ℝ (fun t => F.connBar j (t, w)) s := fun w hw =>
    ⟨DifferentiableAt.comp (g := F.conn i) (f := fun t => (t, w)) s (hd w hw).1 (by fun_prop),
      DifferentiableAt.comp (g := F.connBar j) (f := fun t => (t, w)) s (hd w hw).2 (by fun_prop)⟩
  have e : ∀ w ∈ upperHalfPlaneSet, curvature (paramVector (F.vec i))
      (paramVector (conjVector (F.vec j))) (F.conn i) (F.connBar j) (s, w) =
        curvature (F.vec i) (conjVector (F.vec j)) (fun t => F.conn i (t, w))
          (fun t => F.connBar j (t, w)) s := fun w hw => by
    rw [curvature, curvature, cderiv_paramVector (hd w hw).1, cderiv_paramVector (hd w hw).2]
  have hz' := moebius_mem (ι γ) hz
  rw [e _ hz', e _ hz]
  exact curvature_comp_frame ((F.contDiffOn_rep γ).contDiffAt (F.isOpen.mem_nhds hs)) (hs' z hz).1
    (hs' z hz).2 (hs' _ hz').1 (hs' _ hz').2
    (eventually_of_mem (F.isOpen.mem_nhds hs) fun t ht => F.conn_moebius i t ht γ z hz)
    (eventually_of_mem (F.isOpen.mem_nhds hs) fun t ht => F.connBar_moebius j ht γ hz)

/-- **The curvature formula.** -/
theorem IsPoleKernel.cderiv_integral_trace [FiniteDimensional ℝ E] [FiniteDimensional ℂ W]
    {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N) (hι : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (i j : κ) (hs : s ∈ U) :
    cderiv (F.vec i) (fun r => ∫ z, χ z • traceCLM V (N r z z ∘L (F.variation j (r, z))†)) s =
      (π : ℂ)⁻¹ * (∫ z, χ z • traceCLM V (F.variation i (s, z) ∘L (F.variation j (s, z))†)) +
        traceCLM W (cderiv (conjVector (F.vec j)) (F.christoffel χ i) s) := by
  have hmem : ∀ {r : E} {z : ℂ}, r ∈ U → z ∈ upperHalfPlaneSet → (r, z) ∈ U ×ˢ upperHalfPlaneSet :=
    fun hr hz => ⟨hr, hz⟩
  have hsc : ∀ {r : E}, ContinuousOn (fun z : ℂ => (r, z)) upperHalfPlaneSet := by fun_prop
  have hn : ContDiffOn ℝ ∞ (fun p : E × ℂ => N p.1 p.2 p.2) (U ×ˢ upperHalfPlaneSet) := fun p hp =>
    (hN.contDiffAt_constTerm hp.1 hp.2).contDiffWithinAt
  have hσ : ContDiffOn ℝ ∞ (F.kernelCoeff N i) (U ×ˢ upperHalfPlaneSet) := fun p hp =>
    (hN.contDiffAt_kernelCoeff i hι hp.1 hp.2).contDiffWithinAt
  have hα : ∀ i, ∀ r ∈ U, ContinuousOn (fun z => F.variation i (r, z)) upperHalfPlaneSet :=
    fun i r hr => ((F.differentiableOn_conn i hr).analyticOnNhd
      isOpen_upperHalfPlaneSet).deriv.continuousOn
  have hmain := cderiv_integral_density hι hχ F.isOpen hs (ξ := F.vec i) (η := conjVector (F.vec j))
    (α := F.variation i) (c := (π : ℂ)⁻¹) (F.contDiffOn_conn i) (F.contDiffOn_connBar j) hn
    F.contDiffOn_frame (F.contDiffOn_dual hι hχ) hσ (F.contDiffOn_christoffel hι hχ i)
    (F.dbar_conn i) F.dbar_frame (fun p hp => by
      rw [← F.covForms_eq hι hχ i hp.1 hp.2, covForms, add_sub_cancel_right])
    (fun z hz => hN.dbar_constTerm hι hs hz) (fun z hz => hN.cderiv_constTerm i hι hs hz)
    (fun z hz => by rw [hN.dbar_kernelCoeff i hι hχ hs hz]; abel)
    (F.integral_frame_comp_dual hι hχ hs) (hα i s hs) ?_
  · have hoff : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
    have e1 : ∫ z, χ z • traceCLM V (F.variation i (s, z) ∘L
        (-cderiv (barVector E) (F.connBar j) (s, z))) =
          ∫ z, χ z • traceCLM V (F.variation i (s, z) ∘L (F.variation j (s, z))†) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        by_cases hz : z ∈ upperHalfPlaneSet
        · simp only [F.dbar_connBar j hs hz]
        · simp [hoff z hz])
    rw [e1] at hmain
    refine (cderiv_congr (eventually_of_mem (F.isOpen.mem_nhds hs) fun r hr => ?_)).trans hmain
    have hc1 : ContinuousOn (fun z => traceCLM V (N r z z ∘L (F.variation j (r, z))†))
        upperHalfPlaneSet := (traceCLM V).continuous.comp_continuousOn
      ((hn.continuousOn.comp (f := fun z => (r, z)) hsc fun z hz => hmem hr hz).clm_comp
        ((adjointReal V V).continuous.comp_continuousOn (hα j r hr)))
    have hc2 : ContinuousOn (fun z => traceCLM V (F.dual χ (r, z) ∘L covForms (paramVector
        (conjVector (F.vec j))) F.frame (F.connBar j) (r, z))) upperHalfPlaneSet :=
      (traceCLM V).continuous.comp_continuousOn (((F.contDiffOn_dual hι hχ).continuousOn.comp
        (f := fun z => (r, z)) hsc fun z hz => hmem hr hz).clm_comp ((F.contDiffOn_covForms _
          (F.contDiffOn_connBar j)).continuousOn.comp (f := fun z => (r, z)) hsc
            fun z hz => hmem hr hz))
    have e2 := integral_add (integrable_cutoff hχ hc1) (integrable_cutoff hχ hc2)
    rw [F.integral_trace_dual_comp hι hχ j hr, add_zero] at e2
    refine e2.symm.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [F.dbar_connBar j hr hz, smul_add]
    · simp [hoff z hz]
  · rintro γ z hz θ rfl
    have hcov := F.covForms_moebius (ξ := conjVector (F.vec j)) (A := F.connBar j) hs γ hz
      (F.connBar_moebius j hs γ hz)
    have h1 := hN.trace_constTerm_moebius hι hs γ hz (F.curvature_moebius i j hs γ hz)
      (F.trace_proj_comp_curvature i j hs (moebius_mem (ι γ) hz))
    beta_reduce
    rw [add_mul, mul_comm, mul_comm (traceCLM V (N s _ _ ∘L _)), h1, ← hcov,
      hN.kernelCoeff_moebius i hι hs γ hz, ContinuousLinearMap.comp_assoc,
      traceCLM_comp_comm (repMap F.rep γ s), ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul,
      ContinuousLinearMap.comp_assoc]

end FurtherTheory.Faithful.FormFrame
