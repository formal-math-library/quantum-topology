/-
The Cauchy kernels of a frame of twisted holomorphic one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.PoleKernel

/-!
# The Cauchy kernels of a frame

The Cauchy kernels of the representations of a frame of twisted holomorphic one-forms invert `∂̄` up
to the classes dual to the frame, since the reproducing kernel of the forms is the product of the
dual classes with the frame.

## Main results

* `FurtherTheory.Faithful.FormFrame.proj_reproducing`: the reproducing kernel.
* `FurtherTheory.Faithful.FormFrame.isPoleKernel`: the Cauchy kernels.
-/

open Complex MeasureTheory Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups InnerProduct

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {E V : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {U : Set E} {κ : Type*}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

namespace FormFrame

variable (F : FormFrame ι U κ V W) {σ : V →L[ℝ] V} {K B : E → ℂ → ℂ → V →L[ℂ] V}

omit [FiniteDimensional ℂ W] in
/-- The frame is holomorphic on the surface. -/
theorem differentiableOn_frame {s : E} (hs : s ∈ U) :
    DifferentiableOn ℂ (fun z => F.frame (s, z)) upperHalfPlaneSet := fun z hz => by
  have hd := (F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))).differentiableAt (by simp)
  exact (differentiableAt_of_dzbar_eq_zero (DifferentiableAt.comp (g := F.frame)
    (f := fun u => (s, u)) z hd (by fun_prop))
    ((cderiv_barVector hd).symm.trans (F.dbar_frame _ ⟨hs, hz⟩))).differentiableWithinAt

/-- **The reproducing kernel of the twisted holomorphic one-forms** in the frame. -/
theorem proj_reproducing (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hF : IsKernelFamily (fun _ => ι) F.rep F.proj σ U)
    (hK : IsCauchyFamily (fun _ => ι) F.rep F.proj σ U K B) {s : E} (hs : s ∈ U) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    F.proj ∘L B s z w = F.dual χ (s, z) ∘L F.frame (s, w) := by
  have := FiniteDimensional.complete ℂ V
  have hpi : ∀ x y, inner ℂ (F.proj x) y = inner ℂ x (F.proj y) := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, F.adjoint_proj]
  ext Y
  -- the functionals of the kernel
  let L : V →L[ℂ] V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun v => innerSL ℂ (σ v) ∘L F.proj
      map_add' := fun v v' => by rw [map_add, map_add, ContinuousLinearMap.add_comp]
      map_smul' := fun c v => by
        rw [hF.conj_smul, map_smulₛₗ, Complex.conj_conj, RingHom.id_apply,
          ContinuousLinearMap.smul_comp] }
  have hL : ∀ v v', L v v' = inner ℂ (σ v) (F.proj v') := fun v v' => rfl
  obtain ⟨c, hc⟩ := F.exists_eq_comp_frame s hs (fun z => L (σ (B s z w Y)))
    (L.differentiable.comp_differentiableOn (hK.differentiableOn s hs w hw Y))
    (fun γ z hz => by
      ext v
      have h1 := congrArg (fun x => L x (F.rep s γ v)) (hK.isEquivariantForm s hs w hw Y γ z hz)
      simp only [map_smul] at h1
      refine h1.trans ?_
      rw [hL, hL, hF.conj_rep s hs, hF.proj_rep, LinearIsometryEquiv.inner_map_map])
    (fun z hz => by
      ext v
      rw [ContinuousLinearMap.comp_apply, hL, hL, ← ContinuousLinearMap.comp_apply F.proj F.proj,
        hF.proj_comp])
  set c' := (InnerProductSpace.toDual ℂ W).symm c with hc'
  have hcv : ∀ v, c v = inner ℂ c' v := fun v => by
    rw [hc', InnerProductSpace.toDual_symm_apply]
  have hB : ∀ z ∈ upperHalfPlaneSet, F.proj (B s z w Y) = ((F.frame (s, z))†) c' := fun z hz => by
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hcv, hpi]
    have h1 := congrArg (fun f : V →L[ℂ] ℂ => f v) (hc z hz)
    simp only [hL, hF.conj_conj] at h1
    exact h1
  have hgram : F.gram χ s c' = F.frame (s, w) Y := by
    refine ext_inner_left ℂ fun d => ?_
    let T : (V →L[ℂ] W) →L[ℂ] V := LinearMap.toContinuousLinearMap
      { toFun := fun f => σ ((f†) d)
        map_add' := fun f f' => by simp
        map_smul' := fun a f => by
          rw [map_smulₛₗ, _root_.smul_apply, hF.conj_smul, Complex.conj_conj, RingHom.id_apply] }
    have hT : ∀ f : V →L[ℂ] W, σ (T f) = (f†) d := fun f => hF.conj_conj _
    have h1 := hK.integral_inner s hs χ hχ (fun z => T (F.frame (s, z)))
      (T.differentiable.comp_differentiableOn (F.differentiableOn_frame hs)) (fun γ z hz => by
        have e : deriv (moebius (ι γ)) z • F.frame (s, moebius (ι γ) z) =
            F.frame (s, z) ∘L (repMap F.rep γ s)† := by
          rw [← F.frame_moebius s hs γ z hz, ← ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.comp_assoc, repMap_comp_adjoint, ContinuousLinearMap.comp_id]
        rw [← map_smul, e]
        refine Eq.trans ?_ (hF.conj_rep s hs γ _)
        change σ (((F.frame (s, z) ∘L (repMap F.rep γ s)†)†) d) = _
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
        rfl) w hw Y
    simp only [hT, ContinuousLinearMap.adjoint_inner_left] at h1
    rw [← ContinuousLinearMap.comp_apply (F.frame (s, w)), F.frame_comp_proj _ ⟨hs, hw⟩] at h1
    have hcont := F.continuousOn_frame hs
    have h2 := ((innerSL ℂ d ∘L ContinuousLinearMap.apply ℂ W c').restrictScalars
      ℝ).integral_comp_comm (integrable_cutoff hχ
        (hcont.clm_comp ((adjointReal V W).continuous.comp_continuousOn hcont)))
    refine h2.symm.trans (Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h1)
    by_cases hz : χ z = 0
    · simp [hz]
    · have hz' := hχ.tsupport_subset (subset_tsupport _ hz)
      have e : F.frame (s, z) (B s z w Y) = F.frame (s, z) (((F.frame (s, z))†) c') := by
        rw [← hB z hz', ← ContinuousLinearMap.comp_apply (F.frame (s, z)) F.proj,
          F.frame_comp_proj _ ⟨hs, hz'⟩]
      beta_reduce
      rw [map_smul, e]
      rfl
  rw [ContinuousLinearMap.comp_apply, hB z hz, ContinuousLinearMap.comp_apply, ← hgram, dual,
    ContinuousLinearMap.comp_apply]
  refine congrArg _ ?_
  exact (congrArg (fun L : W →L[ℂ] W => L c')
    (Ring.inverse_mul_cancel _ (F.isUnit_gram h hχ hs))).symm

/-- **The Cauchy kernels** invert `∂̄` up to the dual classes. -/
theorem isPoleKernel (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hF : IsKernelFamily (fun _ => ι) F.rep F.proj σ U)
    (hK : IsCauchyFamily (fun _ => ι) F.rep F.proj σ U K B) : F.IsPoleKernel χ K where
  contDiffAt := hK.contDiffAt
  contDiffAt_diag := hK.contDiffAt_sub
  moebius_left := fun s hs γ z hz w hw _ => (hK.isCauchyKernel s hs).moebius_left γ z hz w hw
  moebius_right := fun s hs γ z hz w hw hO => by
    rw [← ContinuousLinearMap.smul_comp, (hK.isCauchyKernel s hs).moebius_right h
      (hF.proj_eq_zero s hs) (hF.proj_rep s) γ hz hw hO]
    ext v
    have e : F.rep s γ⁻¹ (F.rep s γ v) = v := by
      rw [map_inv]
      exact (F.rep s γ).symm_apply_apply v
    exact congrArg (K s z w) e
  dzbar_right := fun s hs z hz w hw hO =>
    (hK.isCauchyKernel s hs).dzbar_right h (hF.proj_eq_zero s hs) hz hw hO
  dzbar_left := fun s hs z hz w hw hO => by
    have hk := hK.isCauchyKernel s hs
    have e : (fun u => K s u w) =ᶠ[𝓝 z] fun u =>
        ContinuousLinearMap.compL ℂ V V V F.proj (K s u w) :=
      eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun u hu =>
        (hk.comp_left u hu w hw).symm
    rw [(dz_congr e).2, (dz_clm _ ((hk.contDiffAt_left hz hw hO).differentiableAt (by simp))).2,
      hK.dzbar_left s hs z hz w hw hO, map_neg, ContinuousLinearMap.compL_apply,
      F.proj_reproducing h hχ hF hK hs hz hw]
  comp_proj := fun s hs z hz w hw _ => (hK.isCauchyKernel s hs).comp_right z hz w hw

end FormFrame

end FurtherTheory.Faithful
