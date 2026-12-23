/-
The covariant derivative of a kernel in a frame of twisted holomorphic one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Diagonal

/-!
# The covariant derivative of a kernel in a frame

The covariant derivative of a kernel with a simple pole along a direction of the parameters has no
pole, so it is a combination of the members of the frame of twisted holomorphic one-forms.  The
coefficients are smooth twisted functions, and they give the derivative of the constant term of the
kernel.

## Main definition

* `FurtherTheory.Faithful.FormFrame.kernelCoeff`: the coefficients.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.kernelDeriv_eq`
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.cderiv_constTerm`
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.dbar_kernelCoeff`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful.FormFrame

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (F : FormFrame ι U κ V W)

/-- The coefficients of the covariant derivative of the kernel in the frame. -/
def kernelCoeff (N : E → ℂ → ℂ → V →L[ℂ] V) (i : κ) (p : E × ℂ) : W →L[ℂ] V :=
  Classical.epsilon fun T : W →L[ℂ] V => ∀ w ∈ upperHalfPlaneSet, OffOrbit ι p.2 w →
    F.kernelDeriv N i p.1 p.2 w = T ∘L F.frame (p.1, w)

namespace IsPoleKernel

variable {F} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N) {s : E} {z w : ℂ} (i : κ)

include hN

/-- **The covariant derivative of the kernel** is a combination of the frame. -/
theorem kernelDeriv_eq (hι : IsProperCocompact ι) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    F.kernelDeriv N i s z w = F.kernelCoeff N i (s, z) ∘L F.frame (s, w) :=
  Classical.epsilon_spec (p := fun T : W →L[ℂ] V => ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    F.kernelDeriv N i s z w = T ∘L F.frame (s, w)) (F.exists_eq_comp_of_offOrbit hι hs hz
      (fun _ hw h => hN.differentiableAt_kernelDeriv i hι hs hz hw h)
      (fun γ _ hw h => hN.kernelDeriv_moebius_right i hs γ hz hw h)
      (fun _ hw h => hN.kernelDeriv_comp_proj i hs hz hw h)
      (hN.tendsto_kernelDeriv i hι hs hz)) w hw h

/-- **The derivative of the constant term along a direction.** -/
theorem cderiv_constTerm (hι : IsProperCocompact ι) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    cderiv (paramVector (F.vec i)) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) =
      F.kernelCoeff N i (s, z) ∘L F.frame (s, z) +
        (π : ℂ)⁻¹ • deriv (fun u => F.conn i (s, u)) z + F.conn i (s, z) ∘L N s z z -
          N s z z ∘L F.conn i (s, z) := by
  have h := tendsto_nhds_unique (hN.tendsto_kernelDeriv i hι hs hz) (Tendsto.congr' ?_
    ((((ContinuousLinearMap.compL ℂ V W V (F.kernelCoeff N i (s, z))).continuous.tendsto _).comp
        ((F.continuousOn_frame hs).continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
          hz)).tendsto).mono_left nhdsWithin_le_nhds))
  · rw [ContinuousLinearMap.compL_apply] at h
    rw [← h]
    abel
  · filter_upwards [eventually_offOrbit hι hz hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwH
    exact (hN.kernelDeriv_eq i hι hs hz hwH hw).symm

/-- The coefficients are twisted functions. -/
theorem kernelCoeff_moebius (hι : IsProperCocompact ι) (hs : s ∈ U) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) :
    F.kernelCoeff N i (s, moebius (ι γ) z) = repMap F.rep γ s ∘L F.kernelCoeff N i (s, z) := by
  refine F.eq_of_comp_frame_offOrbit hι hs hz fun w hw h => ?_
  rw [← hN.kernelDeriv_eq i hι hs (moebius_mem (ι γ) hz) hw (h.moebius_left hz γ),
    hN.kernelDeriv_moebius_left i hs γ hz hw h, hN.kernelDeriv_eq i hι hs hz hw h,
    ContinuousLinearMap.comp_assoc]

/-- The coefficients are smooth. -/
theorem contDiffAt_kernelCoeff (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (F.kernelCoeff N i) (s, z) := by
  -- the endomorphisms that extend to families with a smooth product
  let J : Submodule ℂ (W →L[ℂ] W) :=
    { carrier := {T | ∃ (A : E → W →L[ℂ] W) (S : E × ℂ → W →L[ℂ] V), ContDiffAt ℝ ∞ A s ∧
        ContDiffAt ℝ ∞ S (s, z) ∧ A s = T ∧ ∀ᶠ p in 𝓝 (s, z), S p = F.kernelCoeff N i p ∘L A p.1}
      zero_mem' := ⟨0, 0, contDiffAt_const, contDiffAt_const, rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, S, hA, hS, rfl, h⟩ ⟨A', S', hA', hS', rfl, h'⟩
        refine ⟨A + A', S + S', hA.add hA', hS.add hS', rfl, ?_⟩
        filter_upwards [h, h'] with p h h'
        rw [Pi.add_apply, Pi.add_apply, h, h', ContinuousLinearMap.comp_add]
      smul_mem' := by
        rintro c _ ⟨A, S, hA, hS, rfl, h⟩
        refine ⟨c • A, c • S, hA.const_smul c, hS.const_smul c, rfl, ?_⟩
        filter_upwards [h] with p h
        rw [Pi.smul_apply, Pi.smul_apply, h, ContinuousLinearMap.comp_smul] }
  have hJ : ∀ (l : W →L[ℂ] ℂ) (x : W), l.smulRight x ∈ J := fun l => by
    have htop : J.comap (ContinuousLinearMap.smulRightL ℂ W W l).toLinearMap = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro c hc
      have h0 : innerSL ℂ c = 0 := F.eq_of_comp_frame_offOrbit hι hs hz fun w hw h => by
        rw [ContinuousLinearMap.zero_comp]
        ext v
        refine (Submodule.mem_orthogonal' _ _).1 hc (F.frame (s, w) v) ?_
        refine ⟨fun r => l.smulRight (F.frame (r, w) v),
          fun p => l.smulRight (F.kernelDeriv N i p.1 p.2 w v), ?_, ?_, rfl, ?_⟩
        · exact ((ContinuousLinearMap.smulRightL ℂ W W l ∘L
            ContinuousLinearMap.apply ℂ W v).restrictScalars ℝ).contDiff.contDiffAt.comp s
            (ContDiffAt.comp (g := F.frame) (f := fun r => (r, w)) s (F.contDiffOn_frame.contDiffAt
              (F.isOpen_prod.mem_nhds ⟨hs, hw⟩)) (by fun_prop))
        · exact ((ContinuousLinearMap.smulRightL ℂ W V l ∘L
            ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ).contDiff.contDiffAt.comp (s, z)
            (hN.contDiffAt_kernelDeriv i hι hs hz hw h)
        · filter_upwards [continuousAt_fst.eventually (F.isOpen.mem_nhds hs),
            continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz),
            continuousAt_snd.eventually ((h.symm hw).eventually_right hι hw hz)] with p h1 h2 h3
          ext x
          simp [hN.kernelDeriv_eq i hι h1 h2 hw (h3.symm h2)]
      exact inner_self_eq_zero.1 (DFunLike.congr_fun h0 c)
    exact fun x => Submodule.mem_comap.1 (htop ▸ Submodule.mem_top)
  have hid : ContinuousLinearMap.id ℂ W ∈ J := by
    have e : ContinuousLinearMap.id ℂ W = ∑ j, (innerSL ℂ (stdOrthonormalBasis ℂ W j)).smulRight
        (stdOrthonormalBasis ℂ W j) := by
      ext x
      simpa using ((stdOrthonormalBasis ℂ W).sum_repr' x).symm
    rw [e]
    exact Submodule.sum_mem _ fun j _ => hJ _ _
  obtain ⟨A, S, hA, hS, h1, h⟩ := hid
  have hinv : ContDiffAt ℝ ∞ (fun p : E × ℂ => Ring.inverse (A p.1)) (s, z) := by
    have h2 := contDiffAt_ringInverse (n := ∞) ℝ (1 : (W →L[ℂ] W)ˣ)
    rw [Units.val_one, ContinuousLinearMap.one_def, ← h1] at h2
    exact h2.comp (s, z) (hA.comp (s, z) contDiffAt_fst)
  refine (contDiffAt_clm_comp hS hinv).congr_of_eventuallyEq ?_
  have hu : ∀ᶠ p in 𝓝 (s, z), IsUnit (A p.1) := by
    have h3 : ContinuousAt (fun p : E × ℂ => A p.1) (s, z) :=
      hA.continuousAt.comp (f := fun p : E × ℂ => p.1) continuousAt_fst
    refine h3.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (A s)
    rw [h1]
    exact isUnit_one
  filter_upwards [h, hu] with p hp hpu
  rw [hp, ContinuousLinearMap.comp_assoc]
  exact (ContinuousLinearMap.comp_id _).symm.trans
    (congrArg _ (Ring.mul_inverse_cancel _ hpu).symm)

/-- **The derivative `∂̄` of the coefficients.** -/
theorem dbar_kernelCoeff [FiniteDimensional ℝ E] (hι : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    cderiv (barVector E) (F.kernelCoeff N i) (s, z) = F.conn i (s, z) ∘L F.dual χ (s, z) -
      cderiv (paramVector (F.vec i)) (F.dual χ) (s, z) -
        F.dual χ (s, z) ∘L F.christoffel χ i s := by
  refine F.eq_of_comp_frame_offOrbit hι hs hz fun w hw h => ?_
  have hσ := (hN.contDiffAt_kernelCoeff i hι hs hz).differentiableAt (by simp)
  rw [← hN.dzbar_kernelDeriv i hι hχ hs hz hw h, cderiv_barVector hσ]
  have e : (fun u => F.kernelDeriv N i s u w) =ᶠ[𝓝 z] fun u =>
      F.kernelCoeff N i (s, u) ∘L F.frame (s, w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz, (h.symm hw).eventually_right hι hw hz]
      with u h1 h2 using hN.kernelDeriv_eq i hι hs h1 hw (h2.symm h1)
  rw [(dz_congr e).2]
  exact (dz_clm ((ContinuousLinearMap.compL ℂ V W V).flip (F.frame (s, w)))
    (DifferentiableAt.comp (g := F.kernelCoeff N i) (f := fun u => (s, u)) z hσ
      (by fun_prop))).2.symm

end IsPoleKernel

end FurtherTheory.Faithful.FormFrame
