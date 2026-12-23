/-
The Gram operator of a frame of twisted holomorphic one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Frame
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The Gram operator of a frame

The Gram operator of a frame of twisted holomorphic one-forms is invertible, and its inverse gives
the classes dual to the frame.  The frame also gives the connection of the bundle of forms, whose
trace is the logarithmic derivative of the Gram operator, since the derivatives of the frame along
the conjugate directions are exact.

## Main definitions

* `FurtherTheory.Faithful.FormFrame.gram`: the Gram operator.
* `FurtherTheory.Faithful.FormFrame.dual`: the dual classes.
* `FurtherTheory.Faithful.FormFrame.christoffel`: the connection of the bundle of forms.

## Main results

* `FurtherTheory.Faithful.FormFrame.covForms_eq`: the derivatives of the frame in the frame.
* `FurtherTheory.Faithful.FormFrame.trace_christoffel`: the trace of the connection.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- The trace of an adjoint is the conjugate of the trace. -/
theorem traceCLM_adjoint (f : V →L[ℂ] V) : traceCLM V (f†) = conj (traceCLM V f) := by
  rw [traceCLM_apply, traceCLM_apply, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V), map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [ContinuousLinearMap.adjoint_inner_right]

namespace FormFrame

variable (F : FormFrame ι U κ V W) {s : E} {z : ℂ} {p : E × ℂ}

variable (χ) in
/-- The Gram operator of the frame. -/
def gram (s : E) : W →L[ℂ] W :=
  ∫ z, χ z • (F.frame (s, z) ∘L (F.frame (s, z))†)

/-- **The Gram operator is invertible.** -/
theorem isUnit_gram (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (hs : s ∈ U) :
    IsUnit (F.gram χ s) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro c hc
  have hcont := F.continuousOn_frame hs
  have hconta : ContinuousOn (fun z => (F.frame (s, z))†) upperHalfPlaneSet :=
    (adjointReal V W).continuous.comp_continuousOn hcont
  have hT : ContinuousOn (fun z => F.frame (s, z) ∘L (F.frame (s, z))†) upperHalfPlaneSet :=
    hcont.clm_comp hconta
  -- the square norm of the image
  let L : (W →L[ℂ] W) →L[ℝ] ℝ := reCLM ∘L
    ((innerSL ℂ c ∘L ContinuousLinearMap.apply ℂ W c).restrictScalars ℝ)
  have hL : ∀ z, L (F.frame (s, z) ∘L (F.frame (s, z))†) = ‖((F.frame (s, z))†) c‖ ^ 2 :=
    fun z => by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, innerSL_apply_apply, reCLM_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hi := L.integral_comp_comm (integrable_cutoff hχ hT)
  rw [show L (∫ z, χ z • (F.frame (s, z) ∘L (F.frame (s, z))†)) = 0 by
    change (inner ℂ c (F.gram χ s c)).re = 0
    rw [show F.gram χ s c = 0 from hc, inner_zero_right, zero_re]] at hi
  simp only [map_smul, hL, smul_eq_mul] at hi
  have hn : Continuous fun z => χ z * ‖((F.frame (s, z))†) c‖ ^ 2 :=
    ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.mul
      ((hconta.clm_apply continuousOn_const).norm.pow 2)) isOpen_upperHalfPlaneSet
      ((tsupport_mul_subset_left).trans hχ.tsupport_subset)
  have hint : Integrable fun z => χ z * ‖((F.frame (s, z))†) c‖ ^ 2 :=
    hn.integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_right
  have hz0 : (fun z => χ z * ‖((F.frame (s, z))†) c‖ ^ 2) = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hn continuous_const).1 ((integral_eq_zero_iff_of_nonneg
      (fun z => mul_nonneg (hχ.nonneg z) (by positivity)) hint).1 hi)
  have key : ∀ z ∈ upperHalfPlaneSet, ((F.frame (s, z))†) c = 0 := fun z hz => by
    obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) z) ≠ 0 := by
      by_contra! hn
      have e := hχ.finsum_smul h hz (1 : ℂ)
      simp [hn] at e
    have h1 := congrFun hz0 (moebius (ι γ) z)
    have h2 : ((F.frame (s, moebius (ι γ) z))†) c = 0 := by simpa [hγ] using h1
    rw [← F.frame_moebius s hs γ z hz, ← ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.adjoint_comp, map_smulₛₗ, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, h2, smul_zero, map_zero]
  have hz := F.eq_zero_of_comp_frame s hs (innerSL ℂ c) fun z hz => by
    ext v
    simp [← ContinuousLinearMap.adjoint_inner_left, key z hz]
  exact inner_self_eq_zero.1 (DFunLike.congr_fun hz c)

variable (χ) in
/-- The dual classes of the frame. -/
def dual (p : E × ℂ) : W →L[ℂ] V :=
  (F.frame p)† ∘L Ring.inverse (F.gram χ p.1)

/-- The dual classes are dual to the frame. -/
theorem integral_frame_comp_dual (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (hs : s ∈ U) :
    ∫ z, χ z • (F.frame (s, z) ∘L F.dual χ (s, z)) = ContinuousLinearMap.id ℂ W := by
  have hcont := F.continuousOn_frame hs
  have hT : ContinuousOn (fun z => F.frame (s, z) ∘L (F.frame (s, z))†) upperHalfPlaneSet :=
    hcont.clm_comp ((adjointReal V W).continuous.comp_continuousOn hcont)
  have e := (((ContinuousLinearMap.compL ℂ W W W).flip (Ring.inverse
    (F.gram χ s))).restrictScalars ℝ).integral_comp_comm (integrable_cutoff hχ hT)
  simp only [map_smul] at e
  exact e.trans (Ring.mul_inverse_cancel _ (F.isUnit_gram h hχ hs))

section Smooth

variable [FiniteDimensional ℝ E]

/-- The Gram operator is smooth. -/
theorem contDiffOn_gram (hχ : IsCutoff ι χ) : ContDiffOn ℝ ∞ (F.gram χ) U :=
  contDiffOn_integral_cutoff hχ F.isOpen (f := fun p => F.frame p ∘L (F.frame p)†) fun _ hp =>
    have hf := F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hp)
    (contDiffAt_clm_comp hf (contDiffAt_adjoint hf)).contDiffWithinAt

/-- The inverse of the Gram operator is smooth. -/
theorem contDiffOn_inverse_gram (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) :
    ContDiffOn ℝ ∞ (fun s => Ring.inverse (F.gram χ s)) U := fun s hs => by
  obtain ⟨u, hu⟩ := F.isUnit_gram h hχ hs
  have h1 := contDiffAt_ringInverse (n := ∞) ℝ u
  rw [hu] at h1
  exact h1.comp_contDiffWithinAt s (F.contDiffOn_gram hχ s hs)

/-- The dual classes are smooth. -/
theorem contDiffOn_dual (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) :
    ContDiffOn ℝ ∞ (F.dual χ) (U ×ˢ upperHalfPlaneSet) := fun p hp =>
  (contDiffAt_clm_comp (contDiffAt_adjoint (F.contDiffOn_frame.contDiffAt
    (F.isOpen_prod.mem_nhds hp))) (((F.contDiffOn_inverse_gram h hχ).contDiffAt
      (F.isOpen.mem_nhds hp.1)).comp p contDiffAt_fst)).contDiffWithinAt

variable (χ) in
/-- The connection of the bundle of forms in the frame. -/
def christoffel (i : κ) (s : E) : W →L[ℂ] W :=
  ∫ z, χ z • (covForms (paramVector (F.vec i)) F.frame (F.conn i) (s, z) ∘L F.dual χ (s, z))

/-- The connection of the bundle of forms is smooth. -/
theorem contDiffOn_christoffel (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ) :
    ContDiffOn ℝ ∞ (F.christoffel χ i) U :=
  contDiffOn_integral_cutoff hχ F.isOpen (f := fun p =>
    covForms (paramVector (F.vec i)) F.frame (F.conn i) p ∘L F.dual χ p) fun _ hp =>
    (contDiffAt_clm_comp ((F.contDiffOn_covForms (F.vec i) (F.contDiffOn_conn i)).contDiffAt
      (F.isOpen_prod.mem_nhds hp))
      ((F.contDiffOn_dual h hχ).contDiffAt (F.isOpen_prod.mem_nhds hp))).contDiffWithinAt

/-- **The covariant derivative of the frame** is a combination of the frame. -/
theorem covForms_eq (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) :
    covForms (paramVector (F.vec i)) F.frame (F.conn i) (s, z) =
      F.christoffel χ i s ∘L F.frame (s, z) := by
  obtain ⟨T, hT⟩ := F.exists_eq_comp hs (F.differentiableOn_covForms i hs)
    (fun γ z hz => F.covForms_moebius hs γ hz (F.conn_moebius i s hs γ z hz))
    fun z hz => F.covForms_comp_proj i ⟨hs, hz⟩
  have hint : ContinuousOn (fun z => F.frame (s, z) ∘L F.dual χ (s, z)) upperHalfPlaneSet :=
    (F.continuousOn_frame hs).clm_comp ((F.contDiffOn_dual h hχ).continuousOn.comp
      (f := fun z => (s, z)) (by fun_prop) fun _ hz => ⟨hs, hz⟩)
  have e := ((ContinuousLinearMap.compL ℂ W W W T).restrictScalars ℝ).integral_comp_comm
    (integrable_cutoff hχ hint)
  simp only [map_smul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.compL_apply, F.integral_frame_comp_dual h hχ hs,
    ContinuousLinearMap.comp_id] at e
  have hG : F.christoffel χ i s = T := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) e
    by_cases hw : w ∈ upperHalfPlaneSet
    · beta_reduce
      rw [hT w hw, ContinuousLinearMap.comp_assoc]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hw (hχ.tsupport_subset hm)]
  rw [hG, hT z hz]

end Smooth

/-- **Products of the frame with its derivatives along the conjugate directions** are exact. -/
theorem integral_trace_frame_comp_adjoint (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ)
    (hs : s ∈ U) (M : W →L[ℂ] W) :
    ∫ z, χ z • traceCLM W (F.frame (s, z) ∘L (covForms (paramVector (conjVector (F.vec i)))
      F.frame (F.connBar i) (s, z))† ∘L M) = 0 := by
  set f : E × ℂ → ℂ := fun p => traceCLM W (F.frame p ∘L (F.potential i p)† ∘L M) with hf
  have hsm : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ F.frame p ∧
      ContDiffAt ℝ ∞ (F.potential i) p := fun p hp =>
    ⟨F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hp),
      (F.contDiffOn_potential i).contDiffAt (F.isOpen_prod.mem_nhds hp)⟩
  have hM : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun q => (F.potential i q)† ∘L M) p :=
    fun p hp => contDiffAt_clm_comp (contDiffAt_adjoint (hsm p hp).2) contDiffAt_const
  have hfs : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ f p := fun p hp =>
    ((traceCLM W).restrictScalars ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_clm_comp (hsm p hp).1 (hM p hp))
  have hd : ∀ z ∈ upperHalfPlaneSet, dzbar (fun w => f (s, w)) z =
      traceCLM W (F.frame (s, z) ∘L (covForms (paramVector (conjVector (F.vec i)))
        F.frame (F.connBar i) (s, z))† ∘L M) := fun z hz => by
    have hp : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
    obtain ⟨h1, h2⟩ := hsm _ hp
    rw [← cderiv_barVector ((hfs _ hp).differentiableAt (by simp)), hf, cderiv_clm _
      ((contDiffAt_clm_comp h1 (hM _ hp)).differentiableAt (by simp)),
      cderiv_comp (h1.differentiableAt (by simp)) ((hM _ hp).differentiableAt (by simp)),
      F.dbar_frame _ hp, ContinuousLinearMap.zero_comp, zero_add,
      cderiv_comp ((contDiffAt_adjoint h2).differentiableAt (by simp)) (differentiableAt_const M),
      cderiv_const, ContinuousLinearMap.comp_zero, add_zero,
      cderiv_adjoint (h2.differentiableAt (by simp)), F.dz_potential i _ hp]
    rfl
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      f (s, moebius (ι γ) z) * deriv (moebius (ι γ)) z = f (s, z) := fun γ z hz => by
    simp only [hf]
    rw [← F.frame_moebius s hs γ z hz, ← F.potential_moebius i s hs γ z hz,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.smul_comp, map_smul, smul_eq_mul,
      mul_comm]
    congr 2
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (repMap F.rep γ s), repMap_comp_adjoint,
      ContinuousLinearMap.id_comp]
  have hst := hχ.integral_dzbar_eq_zero h (a := fun w => f (s, w)) (fun z hz => ?_) hinv
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) hst
    by_cases hz : z ∈ upperHalfPlaneSet
    · simp only [hd z hz]
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]
  · exact (((hfs _ ⟨hs, hz⟩).comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by norm_num)).contDiffWithinAt

/-- The dual classes pair to zero with the derivatives of the frame along the conjugate
directions. -/
theorem integral_trace_dual_comp (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ)
    (hs : s ∈ U) : ∫ z, χ z • traceCLM V (F.dual χ (s, z) ∘L
      covForms (paramVector (conjVector (F.vec i))) F.frame (F.connBar i) (s, z)) = 0 := by
  have e := congrArg conj (F.integral_trace_frame_comp_adjoint h hχ i hs
    ((Ring.inverse (F.gram χ s))†))
  rw [map_zero, ← integral_conj] at e
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) e
  simp only [dual, ← Complex.coe_smul, smul_eq_mul, map_mul, conj_ofReal, ← traceCLM_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [ContinuousLinearMap.comp_assoc, traceCLM_comp_comm]

/-- **The derivatives of the Gram operator** are given by the connection of the bundle of forms. -/
theorem cderiv_gram [FiniteDimensional ℝ E] (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (i : κ) (hs : s ∈ U) :
    cderiv (F.vec i) (F.gram χ) s = F.christoffel χ i s ∘L F.gram χ s := by
  set G := F.christoffel χ i s with hG
  have hsm : ∀ p ∈ U ×ˢ upperHalfPlaneSet, ContDiffAt ℝ ∞ F.frame p := fun p hp =>
    F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hp)
  have hpt : ∀ z ∈ upperHalfPlaneSet, cderiv (paramVector (F.vec i))
      (fun p => F.frame p ∘L (F.frame p)†) (s, z) = G ∘L F.frame (s, z) ∘L (F.frame (s, z))† +
        F.frame (s, z) ∘L (covForms (paramVector (conjVector (F.vec i)))
          F.frame (F.connBar i) (s, z))† := fun z hz => by
    have hd := (hsm (s, z) ⟨hs, hz⟩).differentiableAt (by simp)
    have hda := (contDiffAt_adjoint (hsm (s, z) ⟨hs, hz⟩)).differentiableAt (by simp)
    have e := F.covForms_eq h hχ i hs hz
    rw [covForms, ← eq_sub_iff_add_eq] at e
    rw [cderiv_comp hd hda, e, cderiv_adjoint hd, conjVector_paramVector, covForms, connBar,
      map_add, ContinuousLinearMap.comp_neg, map_neg, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc]
    abel
  have hc1 : ContinuousOn (fun z => F.frame (s, z) ∘L (F.frame (s, z))†) upperHalfPlaneSet :=
    (F.continuousOn_frame hs).clm_comp
      ((adjointReal V W).continuous.comp_continuousOn (F.continuousOn_frame hs))
  have hc2 : ContinuousOn (fun z => F.frame (s, z) ∘L (covForms (paramVector
      (conjVector (F.vec i))) F.frame (F.connBar i) (s, z))†) upperHalfPlaneSet :=
    (F.continuousOn_frame hs).clm_comp ((adjointReal V W).continuous.comp_continuousOn
      ((F.contDiffOn_covForms _ (F.contDiffOn_connBar i)).continuousOn.comp
        (f := fun z => (s, z)) (by fun_prop) fun _ hz => ⟨hs, hz⟩))
  -- the second part has no traces with other operators
  have e2 : ∫ z, χ z • (F.frame (s, z) ∘L (covForms (paramVector (conjVector (F.vec i)))
      F.frame (F.connBar i) (s, z))†) = 0 := by
    ext1 w
    refine ext_inner_left ℂ fun v => ?_
    have ht : ∀ T : W →L[ℂ] W,
        traceCLM W (T ∘L (innerSL ℂ v).smulRight w) = inner ℂ v (T w) := fun T => by
      refine Eq.trans (congrArg (LinearMap.trace ℂ W) (LinearMap.ext fun x => ?_))
        (LinearMap.trace_smulRight (innerSL ℂ v).toLinearMap (T w))
      simp
    have e := ((traceCLM W ∘L (ContinuousLinearMap.compL ℂ W W W).flip
      ((innerSL ℂ v).smulRight w)).restrictScalars ℝ).integral_comp_comm (integrable_cutoff hχ hc2)
    simp only [map_smul] at e
    rw [_root_.zero_apply, inner_zero_right, ← ht]
    exact e.symm.trans (F.integral_trace_frame_comp_adjoint h hχ i hs ((innerSL ℂ v).smulRight w))
  have e1 := ((ContinuousLinearMap.compL ℂ W W W G).restrictScalars ℝ).integral_comp_comm
    (integrable_cutoff hχ hc1)
  simp only [map_smul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.compL_apply] at e1
  rw [gram, ← e1, ← add_zero (∫ _, _), ← e2, ← integral_add
    (integrable_cutoff hχ (continuousOn_const.clm_comp hc1)) (integrable_cutoff hχ hc2)]
  refine (cderiv_integral hχ F.isOpen (f := fun p => F.frame p ∘L (F.frame p)†) (fun p hp =>
    (contDiffAt_clm_comp (hsm p hp) (contDiffAt_adjoint (hsm p hp))).contDiffWithinAt) hs
    (F.vec i)).trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  by_cases hz : z ∈ upperHalfPlaneSet
  · simp only [hpt z hz, smul_add]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

/-- **The trace of the connection of the bundle of forms** is the logarithmic derivative of the Gram
operator. -/
theorem trace_christoffel [FiniteDimensional ℝ E] (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (i : κ) (hs : s ∈ U) : traceCLM W (F.christoffel χ i s) =
      traceCLM W (cderiv (F.vec i) (F.gram χ) s ∘L Ring.inverse (F.gram χ s)) := by
  rw [F.cderiv_gram h hχ i hs, ContinuousLinearMap.comp_assoc,
    show F.gram χ s ∘L Ring.inverse (F.gram χ s) = ContinuousLinearMap.id ℂ W from
      Ring.mul_inverse_cancel _ (F.isUnit_gram h hχ hs), ContinuousLinearMap.comp_id]

end FormFrame

end FurtherTheory.Faithful
