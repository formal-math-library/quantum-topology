/-
Kernels that invert `∂̄` on twisted functions, in families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Gram
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Kernels with a simple pole

For a family of unitary representations with a frame of the twisted holomorphic one-forms we
consider kernels on the half-plane that are twisted functions of the first and twisted one-forms of
the second variable, with a simple pole along the orbit, and invert `∂̄` up to the classes dual to
the frame. Their covariant derivatives along the parameters have no pole.

## Main definitions

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel`: the kernels.
* `FurtherTheory.Faithful.FormFrame.kernelDeriv`: their covariant derivatives.

## Main result

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.dzbar_kernelDeriv`: `∂̄` of the covariant
  derivative.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

namespace FormFrame

variable (F : FormFrame ι U κ V W)

variable (χ) in
/-- A kernel on the half-plane, a function of the first and a one-form of the second variable, with
a simple pole on the diagonal, that inverts `∂̄` up to the classes dual to the frame. -/
structure IsPoleKernel (N : E → ℂ → ℂ → V →L[ℂ] V) : Prop where
  contDiffAt : ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    ContDiffAt ℝ ∞ (fun q : E × ℂ × ℂ => N q.1 q.2.1 q.2.2) (s, z, w)
  contDiffAt_diag : ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun q : E × ℂ × ℂ =>
    N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj) (s, z, z)
  moebius_left : ∀ s ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    N s (moebius (ι γ) z) w = repMap F.rep γ s ∘L N s z w
  moebius_right : ∀ s ∈ U, ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    deriv (moebius (ι γ)) w • N s z (moebius (ι γ) w) ∘L repMap F.rep γ s = N s z w
  dzbar_right : ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    dzbar (N s z) w = 0
  dzbar_left : ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    dzbar (fun u => N s u w) z = -(F.dual χ (s, z) ∘L F.frame (s, w))
  comp_proj : ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w →
    N s z w ∘L F.proj = N s z w

variable (N : E → ℂ → ℂ → V →L[ℂ] V)

/-- The covariant derivative of a kernel along a direction. -/
def kernelDeriv (i : κ) (s : E) (z w : ℂ) : V →L[ℂ] V :=
  cderiv (F.vec i) (fun r => N r z w) s - F.conn i (s, z) ∘L N s z w +
    N s z w ∘L F.conn i (s, w)

namespace IsPoleKernel

variable {F N} (hN : F.IsPoleKernel χ N) {s : E} {z w : ℂ} (i : κ)

include hN

/-- The kernel is smooth in the parameter and the first variable. -/
theorem contDiffAt_left (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (h : OffOrbit ι z w) : ContDiffAt ℝ ∞ (fun p : E × ℂ => N p.1 p.2 w) (s, z) :=
  ContDiffAt.comp (g := fun q : E × ℂ × ℂ => N q.1 q.2.1 q.2.2)
    (f := fun p : E × ℂ => (p.1, p.2, w))
    (s, z) (hN.contDiffAt s hs z hz w hw h) (by fun_prop)

/-- The kernel is smooth in the parameter and the second variable. -/
theorem contDiffAt_right (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (h : OffOrbit ι z w) : ContDiffAt ℝ ∞ (fun p : E × ℂ => N p.1 z p.2) (s, w) :=
  ContDiffAt.comp (g := fun q : E × ℂ × ℂ => N q.1 q.2.1 q.2.2)
    (f := fun p : E × ℂ => (p.1, z, p.2))
    (s, w) (hN.contDiffAt s hs z hz w hw h) (by fun_prop)

/-- The kernel is smooth in the parameter. -/
theorem contDiffAt_param (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (h : OffOrbit ι z w) : ContDiffAt ℝ ∞ (fun r => N r z w) s :=
  ContDiffAt.comp (g := fun q : E × ℂ × ℂ => N q.1 q.2.1 q.2.2) (f := fun r : E => (r, z, w))
    s (hN.contDiffAt s hs z hz w hw h) (by fun_prop)

/-- The covariant derivative of the kernel is a twisted function of the first variable. -/
theorem kernelDeriv_moebius_left (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    F.kernelDeriv N i s (moebius (ι γ) z) w = repMap F.rep γ s ∘L F.kernelDeriv N i s z w := by
  have hr := ((F.contDiffOn_rep γ).contDiffAt (F.isOpen.mem_nhds hs)).differentiableAt (by simp)
  have hNd := (hN.contDiffAt_param hs hz hw h).differentiableAt (by simp)
  have e : (fun r => N r (moebius (ι γ) z) w) =ᶠ[𝓝 s] fun r => repMap F.rep γ r ∘L N r z w :=
    eventually_of_mem (F.isOpen.mem_nhds hs) fun r hr => hN.moebius_left r hr γ z hz w hw h
  rw [kernelDeriv, kernelDeriv, cderiv_congr e, cderiv_comp hr hNd,
    hN.moebius_left s hs γ z hz w hw h,
    ← ContinuousLinearMap.comp_assoc, F.conn_moebius i s hs γ z hz]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_assoc]
  abel

/-- The covariant derivative of the kernel is a twisted one-form of the second variable. -/
theorem kernelDeriv_moebius_right (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    deriv (moebius (ι γ)) w • F.kernelDeriv N i s z (moebius (ι γ) w) ∘L repMap F.rep γ s =
      F.kernelDeriv N i s z w := by
  have hr := ((F.contDiffOn_rep γ).contDiffAt (F.isOpen.mem_nhds hs)).differentiableAt (by simp)
  have hNd := (hN.contDiffAt_param hs hz (moebius_mem (ι γ) hw)
    (h.moebius_right hz hw γ)).differentiableAt (by simp)
  have e := cderiv_add_comp_frame (ξ := F.vec i) (r := repMap F.rep γ)
    (θ' := fun r => deriv (moebius (ι γ)) w • N r z (moebius (ι γ) w)) (θ := fun r => N r z w) hr
    (hNd.fun_const_smul _) (eventually_of_mem (F.isOpen.mem_nhds hs) fun r hr => by
      rw [ContinuousLinearMap.smul_comp, hN.moebius_right r hr γ z hz w hw h])
    (F.conn_moebius i s hs γ w hw)
  rw [cderiv_const_smul _ hNd] at e
  have e2 := hN.moebius_right s hs γ z hz w hw h
  rw [kernelDeriv, kernelDeriv, sub_add_eq_add_sub (cderiv (F.vec i) (fun r => N r z w) s), ← e,
    ← e2]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, smul_add, smul_sub,
    ContinuousLinearMap.comp_smul]
  abel

/-- The covariant derivative of the kernel factors through the projection. -/
theorem kernelDeriv_comp_proj (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    F.kernelDeriv N i s z w ∘L F.proj = F.kernelDeriv N i s z w := by
  have hNd := (hN.contDiffAt_param hs hz hw h).differentiableAt (by simp)
  have e := cderiv_comp (ξ := F.vec i) hNd (differentiableAt_const F.proj)
  rw [cderiv_const, ContinuousLinearMap.comp_zero, add_zero, cderiv_congr (eventually_of_mem
    (F.isOpen.mem_nhds hs) fun r hr => hN.comp_proj r hr z hz w hw h)] at e
  simp only [kernelDeriv, ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc, hN.comp_proj s hs z hz w hw h, ← e,
    F.conn_comp_proj i _ (⟨hs, hw⟩ : (s, w) ∈ U ×ˢ upperHalfPlaneSet)]

/-- The covariant derivative of the kernel is holomorphic in the second variable. -/
theorem differentiableAt_kernelDeriv (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    DifferentiableAt ℂ (F.kernelDeriv N i s z) w := by
  have hev : ∀ᶠ p : E × ℂ in 𝓝 (s, w), p.1 ∈ U ∧ p.2 ∈ upperHalfPlaneSet ∧ OffOrbit ι z p.2 :=
    (continuousAt_fst.eventually (F.isOpen.mem_nhds hs)).and ((continuousAt_snd.eventually
      (isOpen_upperHalfPlaneSet.mem_nhds hw)).and
        (continuousAt_snd.eventually (h.eventually_right hι hz hw)))
  set Nz : E × ℂ → V →L[ℂ] V := fun p => N p.1 z p.2 with hNz
  set B : E × ℂ → V →L[ℂ] V := fun p => F.conn i (p.1, z) with hB
  have hNs : ContDiffAt ℝ ∞ Nz (s, w) := hN.contDiffAt_right hs hz hw h
  have hBs : ContDiffAt ℝ ∞ B (s, w) := ContDiffAt.comp (g := F.conn i)
    (f := fun p : E × ℂ => (p.1, z)) (s, w) ((F.contDiffOn_conn i).contDiffAt
      (F.isOpen_prod.mem_nhds ⟨hs, hz⟩)) (by fun_prop)
  have hAs := (F.contDiffOn_conn i).contDiffAt
    (F.isOpen_prod.mem_nhds (⟨hs, hw⟩ : (s, w) ∈ U ×ˢ upperHalfPlaneSet))
  set Kz : E × ℂ → V →L[ℂ] V := fun p =>
    cderiv (paramVector (F.vec i)) Nz p - B p ∘L Nz p + Nz p ∘L F.conn i p with hKz
  have hK : ContDiffAt ℝ ∞ Kz (s, w) := ((contDiffAt_cderiv hNs).sub
    (contDiffAt_clm_comp hBs hNs)).add (contDiffAt_clm_comp hNs hAs)
  have hsl : ContinuousAt (fun u : ℂ => (s, u)) w := by fun_prop
  have e : F.kernelDeriv N i s z =ᶠ[𝓝 w] fun u => Kz (s, u) := by
    filter_upwards [hsl.eventually hev] with u hu
    rw [hKz, kernelDeriv]
    beta_reduce
    rw [cderiv_paramVector ((hN.contDiffAt_right hu.1 hz hu.2.1 hu.2.2).differentiableAt (by simp))]
  have hd := hK.differentiableAt (by simp)
  refine (differentiableAt_of_dzbar_eq_zero (DifferentiableAt.comp (g := Kz)
    (f := fun u => (s, u)) w
    hd (by fun_prop)) ((cderiv_barVector hd).symm.trans ?_)).congr_of_eventuallyEq e
  have e1 : cderiv (barVector E) Nz =ᶠ[𝓝 (s, w)] fun _ => 0 := by
    filter_upwards [hev] with p hp
    exact (cderiv_barVector ((hN.contDiffAt_right hp.1 hz hp.2.1 hp.2.2).differentiableAt
      (by simp))).trans (hN.dzbar_right p.1 hp.1 z hz p.2 hp.2.1 hp.2.2)
  have e2 : cderiv (barVector E) B (s, w) = 0 := by
    rw [cderiv_barVector (hBs.differentiableAt (by simp))]
    simp [hB, dzbar]
  rw [hKz, cderiv_add (((contDiffAt_cderiv hNs).sub (contDiffAt_clm_comp hBs hNs)).differentiableAt
      (by simp)) ((contDiffAt_clm_comp hNs hAs).differentiableAt (by simp)),
    cderiv_sub ((contDiffAt_cderiv hNs).differentiableAt (by simp))
      ((contDiffAt_clm_comp hBs hNs).differentiableAt (by simp)), cderiv_comm hNs, cderiv_congr e1,
    cderiv_const, cderiv_comp (hBs.differentiableAt (by simp)) (hNs.differentiableAt (by simp)), e2,
    cderiv_comp (hNs.differentiableAt (by simp)) (hAs.differentiableAt (by simp)),
    F.dbar_conn i _ ⟨hs, hw⟩, e1.self_of_nhds]
  simp

/-- Near a point off the orbit the covariant derivative of the kernel is given by derivatives on the
product of the parameters and the half-plane. -/
theorem kernelDeriv_eventuallyEq (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    (fun p : E × ℂ => F.kernelDeriv N i p.1 p.2 w) =ᶠ[𝓝 (s, z)] fun p =>
      cderiv (paramVector (F.vec i)) (fun p : E × ℂ => N p.1 p.2 w) p -
        F.conn i p ∘L N p.1 p.2 w + N p.1 p.2 w ∘L F.conn i (p.1, w) := by
  filter_upwards [continuousAt_fst.eventually (F.isOpen.mem_nhds hs), continuousAt_snd.eventually
    (isOpen_upperHalfPlaneSet.mem_nhds hz), continuousAt_snd.eventually
      ((h.symm hw).eventually_right hι hw hz)] with p h1 h2 h3
  rw [kernelDeriv, cderiv_paramVector
    ((hN.contDiffAt_left h1 h2 hw (h3.symm h2)).differentiableAt (by simp))]

/-- The covariant derivative of the kernel is smooth in the parameter and the first variable. -/
theorem contDiffAt_kernelDeriv (hι : IsProperCocompact ι) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => F.kernelDeriv N i p.1 p.2 w) (s, z) := by
  have hNs := hN.contDiffAt_left hs hz hw h
  have hAs := (F.contDiffOn_conn i).contDiffAt
    (F.isOpen_prod.mem_nhds (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet))
  have hCs : ContDiffAt ℝ ∞ (fun p : E × ℂ => F.conn i (p.1, w)) (s, z) := ContDiffAt.comp
    (g := F.conn i) (f := fun p : E × ℂ => (p.1, w)) (s, z) ((F.contDiffOn_conn i).contDiffAt
      (F.isOpen_prod.mem_nhds ⟨hs, hw⟩)) (by fun_prop)
  exact (((contDiffAt_cderiv hNs).sub (contDiffAt_clm_comp hAs hNs)).add
    (contDiffAt_clm_comp hNs hCs)).congr_of_eventuallyEq
      (hN.kernelDeriv_eventuallyEq i hι hs hz hw h)

/-- The derivative `∂̄` of the covariant derivative of the kernel in the first variable. -/
theorem dzbar_kernelDeriv [FiniteDimensional ℝ E] (hι : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    dzbar (fun u => F.kernelDeriv N i s u w) z =
      (F.conn i (s, z) ∘L F.dual χ (s, z) - cderiv (paramVector (F.vec i)) (F.dual χ) (s, z) -
        F.dual χ (s, z) ∘L F.christoffel χ i s) ∘L F.frame (s, w) := by
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
  have hq : (s, w) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hw⟩
  have hNs := hN.contDiffAt_left hs hz hw h
  have hAs := (F.contDiffOn_conn i).contDiffAt (F.isOpen_prod.mem_nhds hp)
  have hDs := (F.contDiffOn_dual hι hχ).contDiffAt (F.isOpen_prod.mem_nhds hp)
  have hCs : ContDiffAt ℝ ∞ (fun p : E × ℂ => F.conn i (p.1, w)) (s, z) := ContDiffAt.comp
    (g := F.conn i) (f := fun p : E × ℂ => (p.1, w)) (s, z) ((F.contDiffOn_conn i).contDiffAt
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
  have e2 : cderiv (barVector E) (fun p : E × ℂ => F.conn i (p.1, w)) (s, z) = 0 := by
    rw [cderiv_barVector (hCs.differentiableAt t)]
    simp [dzbar]
  have e3 : cderiv (paramVector (F.vec i)) (fun p : E × ℂ => F.frame (p.1, w)) (s, z) =
      F.christoffel χ i s ∘L F.frame (s, w) - F.frame (s, w) ∘L F.conn i (s, w) := by
    rw [eq_sub_iff_add_eq, ← F.covForms_eq hι hχ i hs hw, covForms,
      cderiv_paramVector (hFs.differentiableAt t), cderiv_paramVector
        ((F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hq)).differentiableAt t)]
  have hd := (hN.contDiffAt_kernelDeriv i hι hs hz hw h).differentiableAt t
  refine (cderiv_barVector hd).symm.trans ?_
  rw [cderiv_congr (hN.kernelDeriv_eventuallyEq i hι hs hz hw h), cderiv_add
      (((contDiffAt_cderiv hNs).sub (contDiffAt_clm_comp hAs hNs)).differentiableAt t)
      ((contDiffAt_clm_comp hNs hCs).differentiableAt t),
    cderiv_sub ((contDiffAt_cderiv hNs).differentiableAt t)
      ((contDiffAt_clm_comp hAs hNs).differentiableAt t), cderiv_comm hNs, cderiv_congr e1,
    cderiv_neg, cderiv_comp (hDs.differentiableAt t) (hFs.differentiableAt t), e3,
    cderiv_comp (hAs.differentiableAt t) (hNs.differentiableAt t), F.dbar_conn i _ hp,
    cderiv_comp (hNs.differentiableAt t) (hCs.differentiableAt t), e2, e1.self_of_nhds]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.comp_assoc]
  abel

end IsPoleKernel

end FormFrame

end FurtherTheory.Faithful
