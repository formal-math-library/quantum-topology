/-
The residues of a kernel with a simple pole, and its products with the dual classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Formula
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.PoleBound
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SingularResidue

/-!
# The kernel and the dual classes

A kernel that inverts `∂̄` up to the classes dual to the frame of twisted holomorphic one-forms is
orthogonal to these classes in its second variable.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.isPoleBounded`: the kernel has simple poles.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.integral_proj_comp_dual`: the orthogonality.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful.FormFrame.IsPoleKernel

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : FormFrame ι U κ V W} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N)
  {s : E} {z w : ℂ}

include hN

/-- The residue of the kernel in the first variable. -/
theorem tendsto_smul_left (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun u => (u - z) • N s u z) (𝓝[≠] z) (𝓝 ((π : ℂ)⁻¹ • F.proj)) := by
  have hc : ContinuousAt (fun u => N s u z - ((π : ℂ) * (u - z))⁻¹ • F.proj) z :=
    ((hN.contDiffAt_diag s hs z hz).continuousAt.comp (f := fun u : ℂ => (s, u, z)) (by fun_prop))
  have h1 : Tendsto (fun u : ℂ => u - z) (𝓝[≠] z) (𝓝 0) := by
    have : ContinuousAt (fun u : ℂ => u - z) z := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := (h1.smul (hc.tendsto.mono_left nhdsWithin_le_nhds)).add_const ((π : ℂ)⁻¹ • F.proj)
  rw [zero_smul, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [smul_sub, smul_smul, mul_inv, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.2 hu), mul_one,
    sub_add_cancel]

/-- The residue of the kernel in the second variable. -/
theorem tendsto_smul_right (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun u => (u - z) • N s z u) (𝓝[≠] z) (𝓝 (-((π : ℂ)⁻¹ • F.proj))) := by
  have hc : ContinuousAt (fun u => N s z u - ((π : ℂ) * (z - u))⁻¹ • F.proj) z :=
    ((hN.contDiffAt_diag s hs z hz).continuousAt.comp (f := fun u : ℂ => (s, z, u)) (by fun_prop))
  have h1 : Tendsto (fun u : ℂ => u - z) (𝓝[≠] z) (𝓝 0) := by
    have : ContinuousAt (fun u : ℂ => u - z) z := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := (h1.smul (hc.tendsto.mono_left nhdsWithin_le_nhds)).sub_const ((π : ℂ)⁻¹ • F.proj)
  rw [zero_smul, zero_sub] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have e : (u - z) * ((π : ℂ) * (z - u))⁻¹ = -(π : ℂ)⁻¹ := by
    rw [← neg_sub u z, mul_neg, inv_neg, mul_neg, mul_inv, mul_left_comm,
      mul_inv_cancel₀ (sub_ne_zero.2 hu), mul_one]
  rw [smul_sub, smul_smul, e, neg_smul, sub_neg_eq_add, add_sub_cancel_right]

/-- The residue of the kernel is a projection. -/
theorem proj_comp_proj (hι : IsProperCocompact ι) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    F.proj ∘L F.proj = F.proj := by
  have h1 := hN.tendsto_smul_left hs hz
  have h2 := ((((ContinuousLinearMap.compL ℂ V V V).flip F.proj).continuous.tendsto _).comp h1)
  have h3 := tendsto_nhds_unique h1 (h2.congr' ?_)
  · have h4 := congrArg ((π : ℂ) • ·) h3
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simpa [smul_smul, hπ] using h4.symm
  filter_upwards [eventually_offOrbit hι hz hz,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with u hu huH
  simp [hN.comp_proj s hs u huH z hz (hu.symm huH)]

/-- The kernel has simple poles along the orbits. -/
theorem isPoleBounded (hs : s ∈ U) : IsPoleBounded ι (N s) := by
  refine .of_diag (fun z hz w hw h => ?_) (fun z hz => ?_) fun γ z hz => ⟨1, ?_⟩
  · exact (hN.contDiffAt s hs z hz w hw h).continuousAt.comp (x := (z, w))
      (f := fun p : ℂ × ℂ => (s, p.1, p.2)) (by fun_prop)
  · have hc : ContinuousAt (fun p : ℂ × ℂ => N s p.1 p.2 - ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj)
        (z, z) := (hN.contDiffAt_diag s hs z hz).continuousAt.comp (x := (z, z))
      (f := fun p : ℂ × ℂ => (s, p.1, p.2)) (by fun_prop)
    obtain ⟨M, hM, hM0⟩ : ∃ M, (∀ᶠ p : ℂ × ℂ in 𝓝 (z, z),
        ‖N s p.1 p.2 - ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj‖ ≤ M) ∧ 0 ≤ M :=
      ⟨_, hc.norm.eventually_le_const (lt_add_one _), by positivity⟩
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, z), ‖p.2 - p.1‖ ≤ 1 := by
      have : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 - p.1‖) (z, z) := by fun_prop
      exact this.eventually_le_const (by simp)
    refine ⟨M + ‖(π : ℂ)⁻¹‖ * ‖F.proj‖, ?_⟩
    filter_upwards [hM, h1, continuousAt_fst.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz)]
      with p h2 h3 h4 h5
    have hne : p.2 - p.1 ≠ 0 := sub_ne_zero.2 fun e => h5 1 (by rw [map_one, moebius_one h4, e])
    have h6 : 1 ≤ ‖p.2 - p.1‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 hne)).2 h3
    calc ‖N s p.1 p.2‖ = ‖(N s p.1 p.2 - ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj) +
          ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj‖ := by rw [sub_add_cancel]
      _ ≤ M + ‖((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj‖ := (norm_add_le _ _).trans (by gcongr)
      _ = M + ‖(π : ℂ)⁻¹‖ * ‖F.proj‖ * ‖p.2 - p.1‖⁻¹ := by
        rw [norm_smul, mul_inv, norm_mul, norm_inv (p.1 - p.2), norm_sub_rev]
        ring
      _ ≤ M * ‖p.2 - p.1‖⁻¹ + ‖(π : ℂ)⁻¹‖ * ‖F.proj‖ * ‖p.2 - p.1‖⁻¹ := by
        gcongr
        exact le_mul_of_one_le_right hM0 h6
      _ = _ := by ring
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu w hw h
    rw [one_mul, hN.moebius_left s hs γ u hu w hw h]
    exact (LinearIsometry.norm_toContinuousLinearMap_comp
      (F.rep s γ).toLinearIsometry (g := N s u w)).ge

/-- The products of the kernel with the dual classes have simple poles along the orbits. -/
theorem isPoleBounded_dual [FiniteDimensional ℝ E] (hι : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) : IsPoleBounded ι fun z u => F.proj ∘L N s z u ∘L F.dual χ (s, u) := by
  have hd : ContinuousOn (fun u => F.dual χ (s, u)) upperHalfPlaneSet :=
    (F.contDiffOn_dual hι hχ).continuousOn.comp (f := fun u => (s, u)) (by fun_prop)
      fun u hu => ⟨hs, hu⟩
  refine (hN.isPoleBounded hs).of_le (fun z hz w hw h => ?_)
    (M := fun u => ‖F.proj‖ * ‖F.dual χ (s, u)‖) (continuousOn_const.mul hd.norm)
    fun z _ w _ _ => ?_
  · exact ContinuousAt.clm_comp continuousAt_const (((hN.isPoleBounded hs).continuousAt z hz w hw
      h).clm_comp (ContinuousAt.comp (g := fun u => F.dual χ (s, u)) (f := Prod.snd) (x := (z, w))
        (hd.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds hw)) continuousAt_snd))
  · calc _ ≤ ‖F.proj‖ * (‖N s z w‖ * ‖F.dual χ (s, w)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = _ := by ring

/-- **The kernel is orthogonal to the dual classes** in its second variable. -/
theorem integral_proj_comp_dual [FiniteDimensional ℝ E] (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    ∫ u, χ u • (F.proj ∘L N s z u ∘L F.dual χ (s, u)) = 0 := by
  classical
  have hloc := (hN.isPoleBounded_dual hι hχ hs).locallyIntegrableOn hι hz
  have hint := integrable_smul_of_locallyIntegrableOn hloc hχ.contDiff.continuous
    hχ.hasCompactSupport hχ.tsupport_subset
  refine F.eq_of_comp_frame_offOrbit hι hs hz fun w hw hzw => ContinuousLinearMap.ext fun v =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun l => ?_
  have hwz := hzw.symm hw
  have hPP := hN.proj_comp_proj hι hs hz
  let L : (W →L[ℂ] V) →L[ℂ] ℂ := l ∘L ContinuousLinearMap.apply ℂ V (F.frame (s, w) v)
  have e1 := (L.restrictScalars ℝ).integral_comp_comm hint
  refine e1.symm.trans ?_
  let M : (V →L[ℂ] V) →L[ℂ] ℂ := l ∘L F.proj ∘L ContinuousLinearMap.apply ℂ V v
  set q : ℂ → ℂ := fun u => M (N s z u ∘L N s u w) with hq
  have hne : w ≠ z := fun e => hzw 1 (by rw [map_one, moebius_one hz, e])
  have hoff : ∀ u ∈ upperHalfPlaneSet, (∀ x ∈ ({z, w} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ u) →
      OffOrbit ι z u ∧ OffOrbit ι u w := fun u hu h =>
    ⟨h z (by simp), OffOrbit.symm (h w (by simp)) hu⟩
  have hNl : ∀ u ∈ upperHalfPlaneSet, OffOrbit ι u w → ContDiffAt ℝ ∞ (fun u => N s u w) u :=
    fun u hu h => (hN.contDiffAt s hs u hu w hw h).comp u (f := fun u : ℂ => (s, u, w))
      (by fun_prop)
  have hNr : ∀ u ∈ upperHalfPlaneSet, OffOrbit ι z u → ContDiffAt ℝ ∞ (fun u => N s z u) u :=
    fun u hu h => (hN.contDiffAt s hs z hz u hu h).comp u (f := fun u : ℂ => (s, z, u))
      (by fun_prop)
  have key : ∫ u, χ u • -L (F.proj ∘L N s z u ∘L F.dual χ (s, u)) = 0 := by
    refine (hχ.integral_eq_neg_sum_of_tendsto hι (F := {z, w}) (q := q)
      (r := fun x => if x = z then -((π : ℂ)⁻¹ * M (N s z w)) else
        (π : ℂ)⁻¹ * M (N s z w)) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl)
      exacts [hz, hw]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) y (rfl | rfl) γ h
      exacts [hfree γ _ hz h, (hzw γ h).elim, (hwz γ h).elim, hfree γ _ hw h]
    · intro u hu h
      obtain ⟨h1, h2⟩ := hoff u hu h
      exact ((M.restrictScalars ℝ).contDiff.contDiffAt.comp u
        (contDiffAt_clm_comp (hNr u hu h1) (hNl u hu h2))).of_le (by norm_num)
    · intro γ u hu h
      obtain ⟨h1, h2⟩ := hoff u hu h
      simp only [hq]
      rw [hN.moebius_left s hs γ u hu w hw h2, ← hN.moebius_right s hs γ z hz u hu h1,
        ContinuousLinearMap.smul_comp, map_smul, smul_eq_mul, mul_comm,
        ContinuousLinearMap.comp_assoc]
    · have hcomp : Continuous fun p : (V →L[ℂ] V) × (V →L[ℂ] V) => M (p.1 ∘L p.2) :=
        M.continuous.comp (isBoundedBilinearMap_comp (𝕜 := ℂ)).continuous
      have hMP : M (F.proj ∘L N s z w) = M (N s z w) :=
        congrArg l (DFunLike.congr_fun hPP (N s z w v))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl)
      · have h1 := (hcomp.tendsto _).comp ((hN.tendsto_smul_right hs hz).prodMk_nhds
          ((hNl _ hz hzw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
        rw [if_pos rfl, ← hMP, ← smul_eq_mul, ← map_smul, ← map_neg,
          ← ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.neg_comp]
        refine h1.congr fun u => ?_
        simp only [Function.comp_apply, ContinuousLinearMap.smul_comp, map_smul, smul_eq_mul, hq]
      · have h1 := (hcomp.tendsto _).comp (((hNr _ hw hzw).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).prodMk_nhds (hN.tendsto_smul_left hs hw))
        rw [if_neg hne, ← hN.comp_proj s hs z hz _ hw hzw, ← smul_eq_mul, ← map_smul,
          ← ContinuousLinearMap.comp_smul]
        refine h1.congr fun u => ?_
        simp only [Function.comp_apply, ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul, hq]
    · intro x hx
      obtain ⟨t, ht, hi⟩ := hloc x hx
      exact ⟨t, ht, (L.integrable_comp hi).neg⟩
    · intro u hu h
      obtain ⟨h1, h2⟩ := hoff u hu h
      have h3 := (hNr u hu h1).differentiableAt (by simp)
      have h4 := (hNl u hu h2).differentiableAt (by simp)
      have h5 := hN.dzbar_right s hs z hz u hu h1
      have h6 := hN.dzbar_left s hs u hu w hw h2
      rw [dzbar_eq_cderiv] at h5 h6 ⊢
      rw [hq, cderiv_clm M ((contDiffAt_clm_comp (hNr u hu h1) (hNl u hu h2)).differentiableAt
        (by simp)), cderiv_comp h3 h4, h5, h6]
      simp [L, M]
    · rw [Finset.sum_pair hne.symm, if_pos rfl, if_neg hne, neg_add_cancel, mul_zero]
  simp only [smul_neg, integral_neg, neg_eq_zero] at key
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) key
  simp [L]

end FurtherTheory.Faithful.FormFrame.IsPoleKernel
