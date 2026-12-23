/-
A maximum principle with a drift, and holomorphic discs outside a ball.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting

/-!
# The maximum principle for holomorphic discs

A function with `Δ h + dh (v) ≥ 0` for a bounded field `v` has no maximum inside its domain.  For a
curve that is holomorphic for the standard cylindrical structure, the square of the distance of its
points from the origin of three-space is such a function.  So discs stay in a ball that contains the
boundary and outside which the structure is the standard one.

## Main results

* `KnotContact.Compactness.le_of_laplacian_add_nonneg`: the maximum principle.
* `KnotContact.Compactness.norm_le_of_standard`: discs stay in a ball.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace KnotContact.Compactness

/-- **Maximum principle** with a drift. -/
theorem le_of_laplacian_add_nonneg {h : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : IsBounded Ω)
    (hc : ContinuousOn h (closure Ω)) (hd : ContDiffOn ℝ 2 h Ω) {v : ℂ → ℂ} {B M : ℝ}
    (hv : ∀ z ∈ Ω, ‖v z‖ ≤ B) (hsub : ∀ z ∈ Ω, 0 ≤ (Δ h) z + fderiv ℝ h z (v z))
    (hM : ∀ z ∈ frontier Ω, h z ≤ M) : ∀ z ∈ Ω, h z ≤ M := by
  intro z hz
  have hB : 0 ≤ B := (norm_nonneg _).trans (hv z hz)
  set k := B + 1 with hk
  set g : ℂ → ℝ := fun z => Real.exp (k * z.re) with hg
  have hg0 (z : ℂ) : 0 < g z := Real.exp_pos _
  have hg1 (z : ℂ) : HasFDerivAt g ((g z * k) • Complex.reCLM) z := by
    simpa [smul_smul] using (Complex.reCLM.hasFDerivAt (x := z)).const_mul k |>.exp
  have hgd : ContDiff ℝ 2 g := (contDiff_const.mul Complex.reCLM.contDiff).exp
  have hg2 (z : ℂ) : Δ g z = k ^ 2 * g z := by
    have h1 : fderiv ℝ g = fun z => (g z * k) • Complex.reCLM := funext fun z => (hg1 z).fderiv
    have h2 := ((hg1 z).mul_const k).smul_const Complex.reCLM
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, h1, h2.fderiv]
    simp
    ring
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hgd.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z (subset_closure hz))
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (C + 1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨w, hw, hmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨z, subset_closure hz⟩
    (hc.add (hgd.continuous.continuousOn.const_mul ε))
  have hzw : h z + ε * g z ≤ h w + ε * g w := hmax (subset_closure hz)
  have hwΩ : w ∉ Ω := fun hw' => by
    have hn := hΩ.mem_nhds hw'
    have hhd := hd.contDiffAt hn
    have hgd' : ContDiffAt ℝ 2 (fun z => ε * g z) w := (contDiff_const.mul hgd).contDiffAt
    have hloc : IsLocalMax (fun z => h z + ε * g z) w :=
      hmax.isLocalMax (mem_of_superset hn subset_closure)
    have h1 := hloc.laplacian_nonpos (hhd.add hgd')
    have h2 := hloc.hasFDerivAt_eq_zero
      ((hhd.differentiableAt (by simp)).hasFDerivAt.add ((hg1 w).const_mul ε))
    have h3 : Δ (fun z => ε * g z) w = ε * (k ^ 2 * g w) := by
      rw [← hg2]
      exact InnerProductSpace.laplacian_smul ε hgd.contDiffAt
    have h4 := hhd.laplacian_add hgd'
    have h5 := hsub w hw'
    have h6 := DFunLike.congr_fun h2 (v w)
    have h7 := (abs_le.1 ((Complex.abs_re_le_norm (v w)).trans (hv w hw'))).1
    have h8 : 0 < ε * (g w * k) := mul_pos hε0 (mul_pos (hg0 w) (by linarith))
    have h9 : fderiv ℝ h w (v w) = -(ε * (g w * k) * (v w).re) :=
      eq_neg_of_add_eq_zero_left (by simpa [mul_assoc] using h6)
    have h10 : Δ h w + ε * (k ^ 2 * g w) ≤ 0 := h3 ▸ h4 ▸ h1
    nlinarith [mul_le_mul_of_nonneg_left h7 h8.le]
  have hwM := hM w ⟨hw, fun h0 => hwΩ (interior_subset h0)⟩
  have hwC : g w ≤ C := (le_abs_self _).trans (hC w hw)
  have h1 : ε * (C + 1) = δ := div_mul_cancel₀ δ (by positivity)
  nlinarith [hg0 z, hg0 w, mul_pos hε0 (hg0 z), mul_le_mul_of_nonneg_left hwC hε0.le]

section Drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f q p : ℂ → E} {z : ℂ}

omit [InnerProductSpace ℝ E] in
private theorem hasFDerivAt_fderiv_apply [NormedSpace ℝ E] (hf : ContDiffAt ℝ 2 f z) (a : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ f w a) ((fderiv ℝ (fderiv ℝ f) z).flip a) z := by
  simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    |>.clm_apply (hasFDerivAt_const a z)

private theorem laplacian_norm_sq (hq : ContDiffAt ℝ 2 q z) : Δ (fun w => ‖q w‖ ^ 2) z =
    2 * (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2 + ⟪q z, fderiv ℝ (fderiv ℝ q) z 1 1 +
      fderiv ℝ (fderiv ℝ q) z Complex.I Complex.I⟫) := by
  have h1 (a : ℂ) : fderiv ℝ (fderiv ℝ fun w => ‖q w‖ ^ 2) z a a =
      2 * (‖fderiv ℝ q z a‖ ^ 2 + ⟪q z, fderiv ℝ (fderiv ℝ q) z a a⟫) := by
    have h2 : (fun w => fderiv ℝ (fun w => ‖q w‖ ^ 2) w a) =ᶠ[𝓝 z]
        fun w => 2 * ⟪q w, fderiv ℝ q w a⟫ := by
      filter_upwards [hq.eventually (by simp)] with w hw
      rw [(hw.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv]
      simp
    have h3 := (((hq.differentiableAt (by simp)).hasFDerivAt.inner ℝ
      (hasFDerivAt_fderiv_apply hq a)).const_mul 2).congr_of_eventuallyEq h2
    have h4 := DFunLike.congr_fun ((hasFDerivAt_fderiv_apply (hq.norm_sq ℝ) a).unique h3) a
    rw [← real_inner_self_eq_norm_sq]
    refine h4.trans ?_
    simp
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  refine (congrArg₂ (· + ·) (h1 1) (h1 Complex.I)).trans ?_
  rw [inner_add_right]
  ring

/-- The drift of a curve with coordinates `q` and covectors `p`. -/
private def drift (q p : ℂ → E) (z : ℂ) : ℂ :=
  (‖p z‖⁻¹ * ⟪p z, fderiv ℝ q z Complex.I⟫) • 1 - (‖p z‖⁻¹ * ⟪p z, fderiv ℝ q z 1⟫) • Complex.I

private theorem laplacian_eq_neg_drift (hq : ContDiffAt ℝ 2 q z) (hp : ContDiffAt ℝ 2 p z)
    (h0 : p z ≠ 0) (h1 : ∀ᶠ w in 𝓝 z, fderiv ℝ p w 1 = ‖p w‖ • fderiv ℝ q w Complex.I)
    (h2 : ∀ᶠ w in 𝓝 z, fderiv ℝ p w Complex.I = -(‖p w‖ • fderiv ℝ q w 1)) :
    fderiv ℝ (fderiv ℝ q) z 1 1 + fderiv ℝ (fderiv ℝ q) z Complex.I Complex.I =
      -fderiv ℝ q z (drift q p z) := by
  have hn : ‖p z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hN := ((hp.differentiableAt (by simp)).norm ℝ h0).hasFDerivAt
  have h3 (a : ℂ) : ‖p z‖ * fderiv ℝ (fun w => ‖p w‖) z a = ⟪p z, fderiv ℝ p z a⟫ := by
    have h4 := (hN.pow 2).unique (hp.differentiableAt (by simp)).hasFDerivAt.norm_sq
    simpa [mul_assoc] using DFunLike.congr_fun h4 a
  have h4 := DFunLike.congr_fun ((hasFDerivAt_fderiv_apply hp 1).unique
    ((hN.smul (hasFDerivAt_fderiv_apply hq Complex.I)).congr_of_eventuallyEq h1)) Complex.I
  have h5 := DFunLike.congr_fun ((hasFDerivAt_fderiv_apply hp Complex.I).unique
    ((hN.smul (hasFDerivAt_fderiv_apply hq 1)).neg.congr_of_eventuallyEq h2)) 1
  have h6 := (hp.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply] at h4 h5
  rw [h4, h5] at h6
  have h7 := h3 1
  have h8 := h3 Complex.I
  rw [h1.self_of_nhds, inner_smul_right] at h7
  rw [h2.self_of_nhds, inner_neg_right, inner_smul_right] at h8
  rw [mul_left_cancel₀ hn h7, mul_left_cancel₀ hn (h8.trans (mul_neg _ _).symm)] at h6
  refine smul_right_injective E hn ?_
  beta_reduce
  rw [drift, map_sub, map_smul, map_smul, smul_neg, smul_add, smul_sub, smul_smul, smul_smul,
    mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn]
  linear_combination (norm := module) (-1 : ℝ) • h6

private theorem laplacian_add_nonneg (hq : ContDiffAt ℝ 2 q z) (hp : ContDiffAt ℝ 2 p z)
    (h0 : p z ≠ 0) (h1 : ∀ᶠ w in 𝓝 z, fderiv ℝ p w 1 = ‖p w‖ • fderiv ℝ q w Complex.I)
    (h2 : ∀ᶠ w in 𝓝 z, fderiv ℝ p w Complex.I = -(‖p w‖ • fderiv ℝ q w 1)) :
    0 ≤ Δ (fun w => ‖q w‖ ^ 2) z + fderiv ℝ (fun w => ‖q w‖ ^ 2) z (drift q p z) := by
  rw [laplacian_norm_sq hq, laplacian_eq_neg_drift hq hp h0 h1 h2,
    (hq.differentiableAt (by simp)).hasFDerivAt.norm_sq.fderiv, inner_neg_right]
  refine (by positivity : 0 ≤ 2 * (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2)).trans_eq ?_
  simp
  ring

end Drift

variable {L : Set Phase} {R : ℝ}

/-- **Discs stay in a ball** that contains the boundary and outside which the structure is the
standard one. -/
theorem norm_le_of_standard {T : Target} (hR : 0 ≤ R) (hL : ∀ x ∈ L, ‖x.1‖ ≤ R)
    (hT : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      T.acs x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    {Z : Finset ℝ} {u : ℂ → Phase} (hu : IsCurve T.acs L upperHalf {z | ∀ a ∈ Z, z ≠ (a : ℂ)} u)
    (h₁ : ∀ ε > 0, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, ‖(u z).1‖ ≤ R + ε)
    (h₂ : ∀ a ∈ Z, ∀ ε > 0, ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ), ‖(u z).1‖ ≤ R + ε) :
    ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) → ‖(u z).1‖ ≤ R := by
  intro z₁ hz₁ hz₁Z
  by_contra! hz₁R
  obtain ⟨M, hM, hMz⟩ := exists_between hz₁R
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUS (z : ℂ) (hz : z ∈ U) : z ∈ {z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf :=
    ⟨fun a _ h => by simp [h, hU] at hz, (show 0 < z.im from hz).le⟩
  have hn (z : ℂ) (hz : z ∈ U) : upperHalf ∈ 𝓝 z := mem_of_superset (hUo.mem_nhds hz) fun w hw =>
    (hUS w hw).2
  have hud : ContDiffOn ℝ 2 u U := (hu.contDiffOn.mono hUS).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  set q : ℂ → Space := fun z => (u z).1 with hq
  set p : ℂ → Space := fun z => (u z).2 with hp
  have hqd : ContDiffOn ℝ 2 q U := hud.fst
  have hpd : ContDiffOn ℝ 2 p U := hud.snd
  set Ω : Set ℂ := U ∩ {z | M < ‖q z‖} with hΩ
  have hΩo : IsOpen Ω := hqd.continuousOn.norm.isOpen_inter_preimage hUo isOpen_Ioi
  have hΩS : Ω ⊆ upperHalf := fun z hz => (hUS z hz.1).2
  have hε : 0 < (M - R) / 2 := by linarith
  have hbd : IsBounded Ω := by
    refine isBounded_def.2 ((eventually_inf_principal.1 (h₁ _ hε)).mono fun z h3 h4 => ?_)
    exact absurd h4.2 (not_lt.2 ((h3 (hΩS h4)).trans (by linarith)))
  have hcl : closure Ω ⊆ U := fun z hz => by
    have hz0 : 0 ≤ z.im :=
      closure_minimal hΩS (isClosed_le continuous_const Complex.continuous_im) hz
    refine hz0.lt_of_ne' fun hz1 => ?_
    have := mem_closure_iff_nhdsWithin_neBot.1 hz
    by_cases hzZ : ∀ a ∈ Z, z ≠ (a : ℂ)
    · have h3 : u z ∈ L := hu.boundary ⟨hzZ, by
        rw [upperHalf, Complex.frontier_setOfPred_le_im]
        exact hz1⟩
      have h4 : Tendsto (fun w => ‖q w‖) (𝓝[Ω] z) (𝓝 ‖q z‖) :=
        ((hu.contDiffOn.continuousOn.fst.norm z ⟨hzZ, hz0⟩).mono fun w hw => hUS w hw.1)
      have h5 : M ≤ ‖q z‖ := ge_of_tendsto h4 (eventually_nhdsWithin_of_forall fun w hw => hw.2.le)
      linarith [hL _ h3]
    · push Not at hzZ
      obtain ⟨a, ha, rfl⟩ := hzZ
      have h3 : Ω ⊆ upperHalf \ {(a : ℂ)} := fun w hw => ⟨hΩS hw, (hUS w hw.1).1 a ha⟩
      obtain ⟨w, hw, hw'⟩ := (((h₂ a ha _ hε).filter_mono (nhdsWithin_mono _ h3)).and
        self_mem_nhdsWithin).exists
      exact absurd hw'.2 (not_lt.2 (hw.trans (by linarith)))
  have hp0 (z : ℂ) (hz : z ∈ U) : p z ≠ 0 := hu.mapsTo (hUS z hz)
  have hdc : ContinuousOn (drift q p) (closure Ω) := by
    have h3 (a : ℂ) : ContinuousOn (fun z => fderiv ℝ q z a) U :=
      (hqd.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const
    have h4 : ContinuousOn (fun z => ‖p z‖⁻¹) U :=
      hpd.continuousOn.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hp0 z hz)
    exact (((h4.mul (hpd.continuousOn.inner (h3 Complex.I))).smul continuousOn_const).sub
      ((h4.mul (hpd.continuousOn.inner (h3 1))).smul continuousOn_const)).mono hcl
  obtain ⟨B, hB⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn hdc
  have heq (z : ℂ) (hz : z ∈ Ω) : fderiv ℝ p z 1 = ‖p z‖ • fderiv ℝ q z Complex.I ∧
      fderiv ℝ p z Complex.I = -(‖p z‖ • fderiv ℝ q z 1) := by
    have h3 := hu.holomorphic z (hUS z hz.1)
    have h4 := (hud.contDiffAt (hUo.mem_nhds hz.1)).differentiableAt (by simp)
    rw [fderivWithin_of_mem_nhds (hn z hz.1), hT _ (hp0 z hz.1) (hM.trans hz.2)] at h3
    have h5 (a : ℂ) : fderiv ℝ u z a = (fderiv ℝ q z a, fderiv ℝ p z a) := by
      rw [hq, hp, h4.hasFDerivAt.fst.fderiv, h4.hasFDerivAt.snd.fderiv]
      rfl
    rw [h5, h5, Prod.mk_add_mk, Prod.mk_eq_zero] at h3
    refine ⟨eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h3.2), ?_⟩
    rw [eq_neg_of_add_eq_zero_left h3.1, smul_neg, neg_neg,
      smul_inv_smul₀ (norm_ne_zero_iff.2 (hp0 z hz.1))]
  have h3 := le_of_laplacian_add_nonneg hΩo hbd ((hqd.continuousOn.mono hcl).norm.pow 2)
    ((hqd.norm_sq ℝ).mono inter_subset_left) (v := drift q p)
    (fun z hz => hB z (subset_closure hz)) (M := M ^ 2) (fun z hz => ?_) (fun z hz => ?_) z₁ ?_
  · exact (pow_lt_pow_left₀ hMz (hR.trans hM.le) two_ne_zero).not_ge h3
  · have h4 := hΩo.mem_nhds hz
    exact laplacian_add_nonneg (hqd.contDiffAt (hUo.mem_nhds hz.1))
      (hpd.contDiffAt (hUo.mem_nhds hz.1)) (hp0 z hz.1)
      (by filter_upwards [h4] with w hw using (heq w hw).1)
      (by filter_upwards [h4] with w hw using (heq w hw).2)
  · have h4 : ‖q z‖ ≤ M := not_lt.1 fun h4 =>
      hz.2 (hΩo.interior_eq.symm ▸ ⟨hcl hz.1, h4⟩)
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  · refine ⟨(show 0 ≤ z₁.im from hz₁).lt_of_ne' fun h4 => ?_, hMz⟩
    refine hz₁R.not_ge (hL _ (hu.boundary ⟨hz₁Z, ?_⟩))
    rw [upperHalf, Complex.frontier_setOfPred_le_im]
    exact h4

end KnotContact.Compactness
