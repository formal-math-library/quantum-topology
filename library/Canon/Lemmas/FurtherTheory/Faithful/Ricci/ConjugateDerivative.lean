/-
The covariant derivative of a kernel with a simple pole along conjugate directions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelDual
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.DualClasses

/-!
# The covariant derivative of the kernel along conjugate directions

The classes dual to the frame of twisted holomorphic one-forms are parallel along the conjugate
directions.  So the derivative `∂̄` of the covariant derivative of the kernel along a conjugate
direction is the product of the kernel with the variation of the complex structure, up to a term
that factors through the dual classes.

## Main definition

* `FurtherTheory.Faithful.FormFrame.kernelDerivBar`: the covariant derivative.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.dzbar_kernelDerivBar`: the derivative `∂̄`.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.exists_kernelDerivBar_eq`: the behaviour near the
  diagonal.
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
  (F : FormFrame ι U κ V W) {s : E} {z w : ℂ} (i : κ)

/-- The covariant derivative of a kernel along the conjugate of a direction. -/
def kernelDerivBar (N : E → ℂ → ℂ → V →L[ℂ] V) (i : κ) (s : E) (z w : ℂ) : V →L[ℂ] V :=
  cderiv (conjVector (F.vec i)) (fun r => N r z w) s - F.connBar i (s, z) ∘L N s z w +
    N s z w ∘L F.connBar i (s, w)

namespace IsPoleKernel

variable {F} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N)

include hN

/-- The covariant derivative of the kernel is a twisted function of the first variable. -/
theorem kernelDerivBar_moebius_left (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    F.kernelDerivBar N i s (moebius (ι γ) z) w =
      repMap F.rep γ s ∘L F.kernelDerivBar N i s z w := by
  have hr := ((F.contDiffOn_rep γ).contDiffAt (F.isOpen.mem_nhds hs)).differentiableAt (by simp)
  have hNd := (hN.contDiffAt_param hs hz hw h).differentiableAt (by simp)
  have e : (fun r => N r (moebius (ι γ) z) w) =ᶠ[𝓝 s] fun r => repMap F.rep γ r ∘L N r z w :=
    eventually_of_mem (F.isOpen.mem_nhds hs) fun r hr => hN.moebius_left r hr γ z hz w hw h
  rw [kernelDerivBar, kernelDerivBar, cderiv_congr e, cderiv_comp hr hNd,
    hN.moebius_left s hs γ z hz w hw h,
    ← ContinuousLinearMap.comp_assoc, F.connBar_moebius i hs γ hz]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc]
  abel

/-- Near a point off the orbit the covariant derivative of the kernel is given by derivatives on the
product of the parameters and the half-plane. -/
theorem kernelDerivBar_eventuallyEq (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    (fun p : E × ℂ => F.kernelDerivBar N i p.1 p.2 w) =ᶠ[𝓝 (s, z)] fun p =>
      cderiv (paramVector (conjVector (F.vec i))) (fun p : E × ℂ => N p.1 p.2 w) p -
        F.connBar i p ∘L N p.1 p.2 w + N p.1 p.2 w ∘L F.connBar i (p.1, w) := by
  filter_upwards [continuousAt_fst.eventually (F.isOpen.mem_nhds hs), continuousAt_snd.eventually
    (isOpen_upperHalfPlaneSet.mem_nhds hz), continuousAt_snd.eventually
      ((h.symm hw).eventually_right hι hw hz)] with p h1 h2 h3
  rw [kernelDerivBar, cderiv_paramVector
    ((hN.contDiffAt_left h1 h2 hw (h3.symm h2)).differentiableAt (by simp))]

/-- The covariant derivative of the kernel is smooth in the parameter and the first variable. -/
theorem contDiffAt_kernelDerivBar (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => F.kernelDerivBar N i p.1 p.2 w) (s, z) := by
  have hNs := hN.contDiffAt_left hs hz hw h
  have hAs := (F.contDiffOn_connBar i).contDiffAt
    (F.isOpen_prod.mem_nhds (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))
  have hCs : ContDiffAt ℝ ∞ (fun p : E × ℂ => F.connBar i (p.1, w)) (s, z) := ContDiffAt.comp
    (g := F.connBar i) (f := fun p : E × ℂ => (p.1, w)) (s, z) ((F.contDiffOn_connBar i).contDiffAt
      (F.isOpen_prod.mem_nhds ⟨hs, hw⟩)) (by fun_prop)
  exact (((contDiffAt_cderiv hNs).sub (contDiffAt_clm_comp hAs hNs)).add
    (contDiffAt_clm_comp hNs hCs)).congr_of_eventuallyEq
      (hN.kernelDerivBar_eventuallyEq i hι hs hz hw h)

/-- **The derivative `∂̄` of the covariant derivative of the kernel** along a conjugate
direction. -/
theorem dzbar_kernelDerivBar [FiniteDimensional ℝ E] (hι : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (h : OffOrbit ι z w) : dzbar (fun u => F.kernelDerivBar N i s u w) z =
      (F.variation i (s, z))† ∘L N s z w - F.dual χ (s, z) ∘L
        covForms (paramVector (conjVector (F.vec i))) F.frame (F.connBar i) (s, w) := by
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
  have hq : (s, w) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hw⟩
  have hNs := hN.contDiffAt_left hs hz hw h
  have hAs := (F.contDiffOn_connBar i).contDiffAt (F.isOpen_prod.mem_nhds hp)
  have hDs := (F.contDiffOn_dual hι hχ).contDiffAt (F.isOpen_prod.mem_nhds hp)
  have hCs : ContDiffAt ℝ ∞ (fun p : E × ℂ => F.connBar i (p.1, w)) (s, z) := ContDiffAt.comp
    (g := F.connBar i) (f := fun p : E × ℂ => (p.1, w)) (s, z) ((F.contDiffOn_connBar i).contDiffAt
      (F.isOpen_prod.mem_nhds hq)) (by fun_prop)
  have hFs : ContDiffAt ℝ ∞ (fun p : E × ℂ => F.frame (p.1, w)) (s, z) := ContDiffAt.comp
    (g := F.frame) (f := fun p : E × ℂ => (p.1, w)) (s, z) (F.contDiffOn_frame.contDiffAt
      (F.isOpen_prod.mem_nhds hq)) (by fun_prop)
  have e1 : cderiv (barVector E) (fun p : E × ℂ => N p.1 p.2 w) =ᶠ[𝓝 (s, z)] fun p =>
      -(F.dual χ p ∘L F.frame (p.1, w)) := by
    filter_upwards [continuousAt_fst.eventually (F.isOpen.mem_nhds hs), continuousAt_snd.eventually
      (isOpen_upperHalfPlaneSet.mem_nhds hz), continuousAt_snd.eventually
        ((h.symm hw).eventually_right hι hw hz)] with p h1 h2 h3
    exact (cderiv_barVector ((hN.contDiffAt_left h1 h2 hw (h3.symm h2)).differentiableAt t)).trans
      (hN.dzbar_left p.1 h1 p.2 h2 w hw (h3.symm h2))
  have e2 : cderiv (barVector E) (fun p : E × ℂ => F.connBar i (p.1, w)) (s, z) = 0 := by
    rw [cderiv_barVector (hCs.differentiableAt t)]
    simp [dzbar]
  have e3 : cderiv (paramVector (conjVector (F.vec i))) (fun p : E × ℂ => F.frame (p.1, w)) (s, z) =
      covForms (paramVector (conjVector (F.vec i))) F.frame (F.connBar i) (s, w) -
        F.frame (s, w) ∘L F.connBar i (s, w) := by
    rw [covForms, add_sub_cancel_right, cderiv_paramVector (hFs.differentiableAt t),
      cderiv_paramVector ((F.contDiffOn_frame.contDiffAt
        (F.isOpen_prod.mem_nhds hq)).differentiableAt t)]
  have hd := (hN.contDiffAt_kernelDerivBar i hι hs hz hw h).differentiableAt t
  refine (cderiv_barVector hd).symm.trans ?_
  rw [cderiv_congr (hN.kernelDerivBar_eventuallyEq i hι hs hz hw h), cderiv_add
      (((contDiffAt_cderiv hNs).sub (contDiffAt_clm_comp hAs hNs)).differentiableAt t)
      ((contDiffAt_clm_comp hNs hCs).differentiableAt t),
    cderiv_sub ((contDiffAt_cderiv hNs).differentiableAt t)
      ((contDiffAt_clm_comp hAs hNs).differentiableAt t), cderiv_comm hNs, cderiv_congr e1,
    cderiv_neg, cderiv_comp (hDs.differentiableAt t) (hFs.differentiableAt t), e3,
    F.cderiv_dual hι hχ i ⟨hs, hz⟩,
    cderiv_comp (hAs.differentiableAt t) (hNs.differentiableAt t),
    cderiv_comp (hNs.differentiableAt t) (hCs.differentiableAt t), e2, e1.self_of_nhds,
    ← F.dbar_connBar i hs hz]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_assoc]
  abel

/-- **The covariant derivative of the kernel near the diagonal** along a conjugate direction. -/
theorem exists_kernelDerivBar_eq (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) : ∃ κ σ : ℂ → V →L[ℂ] V,
      Tendsto κ (𝓝[≠] z) (𝓝 (cderiv (paramVector (conjVector (F.vec i)))
        (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) - F.connBar i (s, z) ∘L N s z z +
          N s z z ∘L F.connBar i (s, z))) ∧
      Tendsto σ (𝓝[≠] z) (𝓝 ((F.variation i (s, z))†)) ∧ ∀ᶠ u in 𝓝[≠] z,
        F.kernelDerivBar N i s u z = κ u + (conj (u - z) * ((π : ℂ) * (u - z))⁻¹) • σ u := by
  set Nr : E × ℂ × ℂ → V →L[ℂ] V := fun q =>
    N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj with hNr
  set ξ := conjVector (F.vec i) with hξ
  have hsm : ContDiffAt ℝ ∞ Nr (s, z, z) := hN.contDiffAt_diag s hs z hz
  have hcd := (F.differentiableOn_conn i hs).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hcd.hasDerivAt
  have hA : Tendsto (fun u => F.connBar i (s, u)) (𝓝[≠] z) (𝓝 (F.connBar i (s, z))) :=
    ((adjointReal V V).continuous.continuousAt.comp hcd.continuousAt).neg.tendsto.mono_left
      nhdsWithin_le_nhds
  have hn : Tendsto (fun u => Nr (s, u, z)) (𝓝[≠] z) (𝓝 (N s z z)) := by
    have h := hsm.continuousAt.tendsto.comp (Continuous.tendsto (f := fun u : ℂ => (s, u, z))
      (by fun_prop) z)
    rw [show Nr (s, z, z) = N s z z by simp [hNr]] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun u => cderiv ((ξ.1, 0), (ξ.2, 0)) Nr (s, u, z)) (𝓝[≠] z)
      (𝓝 (cderiv (paramVector ξ) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z))) := by
    have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun p : E × ℂ => (p.1, p.2, p.2))
      (y := (s, z)) (hsm.differentiableAt (by simp))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hasFDerivAt_snd)) (paramVector ξ)
    have e0 : (fun p : E × ℂ => N p.1 p.2 p.2) = fun p => Nr (p.1, p.2, p.2) :=
      funext fun p => by simp [hNr]
    rw [e0, e]
    exact ((contDiffAt_cderiv hsm).continuousAt.tendsto.comp (Continuous.tendsto
      (f := fun u : ℂ => (s, u, z)) (by fun_prop) z)).mono_left nhdsWithin_le_nhds
  have hb : Continuous fun p : (V →L[ℂ] V) × (V →L[ℂ] V) => p.1 ∘L p.2 :=
    (isBoundedBilinearMap_comp (𝕜 := ℂ)).continuous
  refine ⟨fun u => cderiv ((ξ.1, 0), (ξ.2, 0)) Nr (s, u, z) - F.connBar i (s, u) ∘L Nr (s, u, z) +
    Nr (s, u, z) ∘L F.connBar i (s, z), fun u => (slope (fun u => F.conn i (s, u)) z u)†,
    (hd.sub ((hb.tendsto _).comp (hA.prodMk_nhds hn))).add
      ((hb.tendsto _).comp (hn.prodMk_nhds tendsto_const_nhds)),
    ((adjointReal V V).continuous.tendsto _).comp hsl, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_offOrbit hι hz hz,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with u huz hu huH
  have hw := hu.symm huH
  have hne : conj (u - z) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 huz)
  have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun r => (r, u, z)) (y := s)
    (hN.differentiableAt_regular hs huH hz hw) ((hasFDerivAt_id s).prodMk ((hasFDerivAt_const u
      s).prodMk (hasFDerivAt_const z s))) ξ
  have e1 : cderiv ξ (fun r => N r u z) s = cderiv ((ξ.1, 0), (ξ.2, 0)) Nr (s, u, z) := by
    have e0 := cderiv_sub (ξ := ξ) ((hN.contDiffAt_param hs huH hz hw).differentiableAt
      (by simp)) (differentiableAt_const (((π : ℂ) * (u - z))⁻¹ • F.proj))
    rw [cderiv_const, sub_zero] at e0
    exact e0.symm.trans e
  have e2 : N s u z = Nr (s, u, z) + ((π : ℂ) * (u - z))⁻¹ • F.proj := by simp [hNr]
  have e3 : F.connBar i (s, u) ∘L F.proj = F.connBar i (s, u) := by
    rw [connBar, ContinuousLinearMap.neg_comp, ← F.adjoint_proj, ← ContinuousLinearMap.adjoint_comp,
      F.proj_comp_conn i (s, u) ⟨hs, huH⟩]
  have e4 : F.proj ∘L F.connBar i (s, z) = F.connBar i (s, z) := by
    rw [connBar, ContinuousLinearMap.comp_neg, ← F.adjoint_proj, ← ContinuousLinearMap.adjoint_comp,
      F.conn_comp_proj i (s, z) ⟨hs, hz⟩]
  have e5 : (conj (u - z) * ((π : ℂ) * (u - z))⁻¹) • (slope (fun u => F.conn i (s, u)) z u)† =
      ((π : ℂ) * (u - z))⁻¹ • (F.connBar i (s, z) - F.connBar i (s, u)) := by
    rw [slope_def_module, map_smulₛₗ, smul_smul, map_inv₀, mul_right_comm, mul_inv_cancel₀ hne,
      one_mul, map_sub, connBar, connBar, neg_sub_neg]
  rw [kernelDerivBar, e1, e5, e2]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, e3, e4]
  module

end IsPoleKernel

end FurtherTheory.Faithful.FormFrame
