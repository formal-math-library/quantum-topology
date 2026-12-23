/-
The constant term of a kernel with a simple pole on the diagonal.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConstantTerm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.PoleKernel

/-!
# The constant term of a kernel

The value on the diagonal of a kernel with a simple pole is, by the convention `0⁻¹ = 0`, the
constant term of its expansion.  It is smooth, and its derivatives are those of the kernel without
the pole.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.dbar_constTerm`: the derivative `∂̄`.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.tendsto_kernelDeriv`: the covariant derivative of
  the kernel on the diagonal.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.trace_constTerm_moebius`: the change under the
  group.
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

/-- The derivative `∂̄` as a derivative along a complexified vector. -/
theorem dzbar_eq_cderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ℂ → X) (z : ℂ) :
    dzbar f z = cderiv ((2⁻¹ : ℂ), I / 2) f z := by
  have e1 : (2⁻¹ : ℂ) = (2⁻¹ : ℝ) • (1 : ℂ) := by simp [Complex.real_smul]
  have e2 : I / 2 = (2⁻¹ : ℝ) • I := by simp [Complex.real_smul, div_eq_inv_mul]
  rw [dzbar, cderiv, e2]
  conv_rhs => rw [e1]
  rw [map_smul, map_smul, smul_add, smul_comm I, ← Complex.coe_smul (2⁻¹ : ℝ),
    ← Complex.coe_smul (2⁻¹ : ℝ)]
  simp

/-- A simple pole is holomorphic elsewhere. -/
theorem differentiableAt_inv_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {z w : ℂ}
    (h : z ≠ w) (P : X) :
    DifferentiableAt ℂ (fun u => ((π : ℂ) * (u - w))⁻¹ • P) z ∧
      DifferentiableAt ℂ (fun u => ((π : ℂ) * (z - u))⁻¹ • P) w := by
  have hπ : (π : ℂ) * (z - w) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    (sub_ne_zero.2 h)
  have h1 : DifferentiableAt ℂ (fun u => (π : ℂ) * (u - w)) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun u => (π : ℂ) * (z - u)) w := by fun_prop
  exact ⟨(h1.inv hπ).smul_const P, (h2.inv hπ).smul_const P⟩

namespace FormFrame.IsPoleKernel

variable {F : FormFrame ι U κ V W} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N)
  {s : E} {z w : ℂ} (i : κ)

include hN

/-- The constant term is smooth. -/
theorem contDiffAt_constTerm (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) := by
  have h := ContDiffAt.comp (f := fun p : E × ℂ => (p.1, p.2, p.2)) (s, z)
    (hN.contDiffAt_diag s hs z hz) (by fun_prop)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp

/-- The kernel without its pole is differentiable off the diagonal. -/
theorem differentiableAt_regular (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    DifferentiableAt ℝ (fun q : E × ℂ × ℂ =>
      N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj) (s, z, w) := by
  have hne : (π : ℂ) * (z - w) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    (sub_ne_zero.2 fun e => h 1 (by rw [map_one, moebius_one hz, e]))
  have hd : DifferentiableAt ℝ (fun q : E × ℂ × ℂ => (π : ℂ) * (q.2.1 - q.2.2)) (s, z, w) := by
    fun_prop
  exact ((hN.contDiffAt s hs z hz w hw h).differentiableAt (by simp)).sub
    ((hd.inv hne).smul_const F.proj)

/-- Derivatives of the kernel without its pole are continuous along the diagonal. -/
theorem tendsto_cderiv_regular (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet)
    (ζ : (E × ℂ × ℂ) × (E × ℂ × ℂ)) :
    Tendsto (fun w => cderiv ζ (fun q : E × ℂ × ℂ =>
        N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj) (s, z, w)) (𝓝[≠] z)
      (𝓝 (cderiv ζ (fun q : E × ℂ × ℂ =>
        N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj) (s, z, z))) :=
  ((contDiffAt_cderiv (hN.contDiffAt_diag s hs z hz)).continuousAt.tendsto.comp
    (Continuous.tendsto (f := fun w : ℂ => (s, z, w)) (by fun_prop) z)).mono_left nhdsWithin_le_nhds

/-- **The derivative `∂̄` of the constant term.** -/
theorem dbar_constTerm (hι : IsProperCocompact ι) (hs : s ∈ U)
    (hz : z ∈ upperHalfPlaneSet) : cderiv (barVector E) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) =
      -(F.dual χ (s, z) ∘L F.frame (s, z)) := by
  set Nr : E × ℂ × ℂ → V →L[ℂ] V := fun q =>
    N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj with hNr
  have hsm : ContDiffAt ℝ ∞ Nr (s, z, z) := hN.contDiffAt_diag s hs z hz
  have hev : ∀ᶠ w in 𝓝[≠] z, w ≠ z ∧ OffOrbit ι z w ∧ w ∈ upperHalfPlaneSet := by
    filter_upwards [self_mem_nhdsWithin, eventually_offOrbit hι hz hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w h1 h2 h3 using ⟨h1, h2, h3⟩
  have hNl : ∀ w ∈ upperHalfPlaneSet, OffOrbit ι z w → DifferentiableAt ℝ (fun u => N s u w) z ∧
      DifferentiableAt ℝ (N s z) w := fun w hw h =>
    ⟨DifferentiableAt.comp (g := fun p : E × ℂ => N p.1 p.2 w) (f := fun u => (s, u)) z
      ((hN.contDiffAt_left hs hz hw h).differentiableAt (by simp)) (by fun_prop),
      DifferentiableAt.comp (g := fun p : E × ℂ => N p.1 z p.2) (f := fun u => (s, u)) w
      ((hN.contDiffAt_right hs hz hw h).differentiableAt (by simp)) (by fun_prop)⟩
  have hl : cderiv ((0, 2⁻¹, 0), (0, I / 2, 0)) Nr (s, z, z) =
      -(F.dual χ (s, z) ∘L F.frame (s, z)) := by
    refine tendsto_nhds_unique (hN.tendsto_cderiv_regular hs hz _) (Tendsto.congr' ?_
      (((((ContinuousLinearMap.compL ℂ V W V (F.dual χ (s, z))).continuous.tendsto _).comp
        ((F.continuousOn_frame hs).continuousAt (isOpen_upperHalfPlaneSet.mem_nhds
          hz)).tendsto).mono_left nhdsWithin_le_nhds).neg))
    filter_upwards [hev] with w ⟨hwz, hw, hwH⟩
    have hp := (differentiableAt_inv_smul (Ne.symm hwz) F.proj).1
    have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun u => (s, u, w)) (y := z)
      (hN.differentiableAt_regular hs hz hwH hw)
      ((hasFDerivAt_const s z).prodMk ((hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)))
      ((2⁻¹ : ℂ), I / 2)
    refine Eq.trans ?_ e
    rw [cderiv_sub (hNl w hwH hw).1 (hp.restrictScalars ℝ), ← dzbar_eq_cderiv, ← dzbar_eq_cderiv,
      hN.dzbar_left s hs z hz w hwH hw, dzbar_eq_zero_of_differentiableAt hp, sub_zero]
    rfl
  have hr : cderiv ((0, 0, 2⁻¹), (0, 0, I / 2)) Nr (s, z, z) = 0 := by
    refine tendsto_nhds_unique (hN.tendsto_cderiv_regular hs hz _) (Tendsto.congr' ?_
      tendsto_const_nhds)
    filter_upwards [hev] with w ⟨hwz, hw, hwH⟩
    have hp := (differentiableAt_inv_smul (Ne.symm hwz) F.proj).2
    have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun u => (s, z, u)) (y := w)
      (hN.differentiableAt_regular hs hz hwH hw)
      ((hasFDerivAt_const s w).prodMk ((hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)))
      ((2⁻¹ : ℂ), I / 2)
    refine Eq.trans ?_ e
    rw [cderiv_sub (hNl w hwH hw).2 (hp.restrictScalars ℝ), ← dzbar_eq_cderiv, ← dzbar_eq_cderiv,
      hN.dzbar_right s hs z hz w hwH hw, dzbar_eq_zero_of_differentiableAt hp, sub_zero]
  have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun p : E × ℂ => (p.1, p.2, p.2))
    (y := (s, z)) (hsm.differentiableAt (by simp))
    (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hasFDerivAt_snd)) (barVector E)
  have e0 : (fun p : E × ℂ => N p.1 p.2 p.2) = fun p => Nr (p.1, p.2, p.2) :=
    funext fun p => by simp [hNr]
  rw [e0, e, ← add_zero (-(F.dual χ (s, z) ∘L F.frame (s, z))), ← hl, ← hr, ← cderiv_add_vector]
  simp [barVector]

/-- **The covariant derivative of the kernel has a limit on the diagonal.** -/
theorem tendsto_kernelDeriv (hι : IsProperCocompact ι) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (F.kernelDeriv N i s z) (𝓝[≠] z)
      (𝓝 (cderiv (paramVector (F.vec i)) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z) -
        F.conn i (s, z) ∘L N s z z + N s z z ∘L F.conn i (s, z) -
          (π : ℂ)⁻¹ • deriv (fun u => F.conn i (s, u)) z)) := by
  set Nr : E × ℂ × ℂ → V →L[ℂ] V := fun q =>
    N q.1 q.2.1 q.2.2 - ((π : ℂ) * (q.2.1 - q.2.2))⁻¹ • F.proj with hNr
  have hsm : ContDiffAt ℝ ∞ Nr (s, z, z) := hN.contDiffAt_diag s hs z hz
  have hcd := (F.differentiableOn_conn i hs).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hcd.hasDerivAt
  have hc : Tendsto (fun w => F.conn i (s, w)) (𝓝[≠] z) (𝓝 (F.conn i (s, z))) :=
    hcd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun w => Nr (s, z, w)) (𝓝[≠] z) (𝓝 (N s z z)) := by
    have h := hsm.continuousAt.tendsto.comp (Continuous.tendsto (f := fun w : ℂ => (s, z, w))
      (by fun_prop) z)
    rw [show Nr (s, z, z) = N s z z by simp [hNr]] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun w => cderiv (((F.vec i).1, 0), ((F.vec i).2, 0)) Nr (s, z, w)) (𝓝[≠] z)
      (𝓝 (cderiv (paramVector (F.vec i)) (fun p : E × ℂ => N p.1 p.2 p.2) (s, z))) := by
    have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun p : E × ℂ => (p.1, p.2, p.2))
      (y := (s, z)) (hsm.differentiableAt (by simp))
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hasFDerivAt_snd)) (paramVector (F.vec i))
    have e0 : (fun p : E × ℂ => N p.1 p.2 p.2) = fun p => Nr (p.1, p.2, p.2) :=
      funext fun p => by simp [hNr]
    rw [e0, e]
    exact hN.tendsto_cderiv_regular hs hz _
  refine (((hd.sub ((((ContinuousLinearMap.compL ℂ V V V (F.conn i (s, z))).continuous.tendsto
    _).comp hn))).add (((isBoundedBilinearMap_comp (𝕜 := ℂ)).continuous.tendsto (N s z z, F.conn i
      (s, z))).comp (hn.prodMk_nhds hc))).sub (hsl.const_smul (π : ℂ)⁻¹)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_offOrbit hι hz hz,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hwz hw hwH
  have e := cderiv_comp_of_hasFDerivAt (f := Nr) (g := fun r => (r, z, w)) (y := s)
    (hN.differentiableAt_regular hs hz hwH hw) ((hasFDerivAt_id s).prodMk ((hasFDerivAt_const z
      s).prodMk (hasFDerivAt_const w s))) (F.vec i)
  have e1 : cderiv (F.vec i) (fun r => N r z w) s =
      cderiv (((F.vec i).1, 0), ((F.vec i).2, 0)) Nr (s, z, w) := by
    have e0 := cderiv_sub (ξ := F.vec i) ((hN.contDiffAt_param hs hz hwH hw).differentiableAt
      (by simp)) (differentiableAt_const (((π : ℂ) * (z - w))⁻¹ • F.proj))
    rw [cderiv_const, sub_zero] at e0
    exact e0.symm.trans e
  have e2 : N s z w = Nr (s, z, w) + ((π : ℂ) * (z - w))⁻¹ • F.proj := by simp [hNr]
  rw [kernelDeriv, e1, e2, slope_def_module]
  simp only [Function.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    F.proj_comp_conn i _ (⟨hs, hwH⟩ : (s, w) ∈ U ×ˢ upperHalfPlaneSet),
    F.conn_comp_proj i _ (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet), smul_smul]
  rw [show (π : ℂ)⁻¹ * (w - z)⁻¹ = -((π : ℂ) * (z - w))⁻¹ by
    rw [mul_inv, ← neg_sub w z, inv_neg, mul_neg, neg_neg]]
  module

/-- **The constant term changes under the group** like an endomorphism with values in one-forms, as
far as traces without pole are concerned. -/
theorem trace_constTerm_moebius (hι : IsProperCocompact ι) (hs : s ∈ U) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) {X Y : V →L[ℂ] V}
    (h : X ∘L repMap F.rep γ s = repMap F.rep γ s ∘L Y) (hX : traceCLM V (F.proj ∘L X) = 0) :
    deriv (moebius (ι γ)) z * traceCLM V (N s (moebius (ι γ) z) (moebius (ι γ) z) ∘L X) =
      traceCLM V (N s z z ∘L Y) := by
  set r := repMap F.rep γ s with hr
  have hrr : ∀ A : V →L[ℂ] V, A = (A ∘L r) ∘L r† := fun A => by
    rw [ContinuousLinearMap.comp_assoc, hr, repMap_comp_adjoint, ContinuousLinearMap.comp_id]
  refine trace_diag_moebius (r := r) (r' := r†) hz (fun z hz => ?_) ?_ (adjoint_repMap_comp _ _ _)
    ?_ ?_ hX
  · exact ((hN.contDiffAt_diag s hs z hz).comp z (f := fun w : ℂ => (s, z, w))
      (by fun_prop)).continuousAt
  · filter_upwards [eventually_offOrbit hι hz hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwH
    have e := hN.moebius_right s hs γ _ (moebius_mem (ι γ) hz) w hwH (hw.moebius_left hz γ)
    rw [hN.moebius_left s hs γ z hz w hwH hw, ← hr, ← ContinuousLinearMap.smul_comp] at e
    rw [← ContinuousLinearMap.comp_assoc, ← e, ← hrr]
  · rw [← F.adjoint_proj, ← ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.adjoint_comp,
      F.proj_comp_rep s hs γ]
  · rw [← ContinuousLinearMap.comp_assoc, ← h, ← hrr]

end FormFrame.IsPoleKernel

end FurtherTheory.Faithful
