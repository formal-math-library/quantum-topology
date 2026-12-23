/-
The change of coordinates between two boxes at one zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two boxes at one centre differ on the axes by linear maps

Near the common centre the second box read in the first commutes with the flow of boxes.  So it
carries the first axis linearly into itself, and along the first axis its differential carries the
second coordinate by one linear map.

## Main results

* `HandleCalculus.Cerf.exists_axis_linear`: the change of coordinates along the first axis.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {φ : ℝ → M → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near a point carried into the image of a second box, a box read in the second is a smooth
immersion. -/
theorem exists_box_transition {c c' : ℂ × ℂ → M} (hc : IsFlowBox φ c) (hc' : IsFlowBox φ c')
    (h0 : c 0 = c' 0) :
    ∃ g : ℂ × ℂ → ℂ × ℂ, ∃ ρ > 0, ρ ≤ 1 ∧ g 0 = 0 ∧ ∀ z, ‖z‖ < ρ →
      ‖g z‖ < 1 ∧ g z ∈ boxDomain ∧ c' (g z) = c z ∧ ContDiffAt ℝ ∞ g z ∧
        Injective (fderiv ℝ g z) := by
  have hd : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  set Φ := (hc'.isLocalDiffeomorphAt 0 hd).choose
  obtain ⟨hΦ0, hΦeq⟩ := (hc'.isLocalDiffeomorphAt 0 hd).choose_spec
  set g : ℂ × ℂ → ℂ × ℂ := fun z => Φ.symm (c z)
  have hΦ0' : Φ 0 = c 0 := (hΦeq hΦ0).symm.trans h0.symm
  have hg0 : g 0 = 0 := by
    show Φ.symm (c 0) = 0
    rw [← hΦ0']
    exact Φ.toPartialEquiv.left_inv hΦ0
  have hct : c 0 ∈ Φ.target := hΦ0' ▸ Φ.map_source hΦ0
  have hcc : ContinuousAt c 0 := (hc.isLocalDiffeomorphAt 0 hd).contMDiffAt.continuousAt
  have hgc : ContinuousAt g 0 :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hct)).continuousAt).comp hcc
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ∈ boxDomain ∧ c z ∈ Φ.target ∧ ‖g z‖ < 1 :=
    (Eventually.and (isOpen_boxDomain.mem_nhds hd) (Eventually.and
      (hcc.eventually (Φ.open_target.mem_nhds hct))
      (hgc.norm.eventually (eventually_lt_nhds (show ‖g 0‖ < 1 by
        rw [hg0, norm_zero]; exact one_pos)))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨g, min r 1, lt_min hr one_pos, min_le_right _ _, hg0, fun z hz => ?_⟩
  obtain ⟨hzd, hzt, hzn⟩ := hball (show dist z 0 < r by
    rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
  have hgm : g z ∈ boxDomain := ⟨((norm_fst_le _).trans_lt hzn).trans one_lt_two,
    ((norm_snd_le _).trans_lt hzn).trans one_lt_two⟩
  have hsymm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ Φ.symm (c z) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hzt)
  have hcz := (hc.isLocalDiffeomorphAt z hzd)
  have hgd : ContDiffAt ℝ ∞ g z :=
    contMDiffAt_iff_contDiffAt.1 (hsymm.comp z hcz.contMDiffAt)
  have hev : (fun y => Φ (g y)) =ᶠ[𝓝 z] c :=
    (hcz.contMDiffAt.continuousAt.eventually (Φ.open_target.mem_nhds hzt)).mono fun y hy =>
      Φ.toPartialEquiv.right_inv hy
  refine ⟨hzn, hgm, (hΦeq (Φ.map_target hzt)).trans (Φ.toPartialEquiv.right_inv hzt), hgd, ?_⟩
  have e : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) c z =
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) Φ (g z)).comp (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) g z) := by
    rw [← hev.mfderiv_eq]
    exact mfderiv_comp z
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hzt))).mdifferentiableAt
        (by simp)) (hgd.contMDiffAt.mdifferentiableAt (by simp))
  have hi : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) c z) :=
    (hcz.mfderivToContinuousLinearEquiv (by simp)).injective
  intro u v huv
  rw [← mfderiv_eq_fderiv] at huv
  refine hi ?_
  rw [e]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) Φ (g z)) huv

variable {X : M → EuclideanSpace ℝ (Fin 4)}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two boxes with one centre differ near it by a map which is linear on the first axis and whose
differential there acts on the second coordinate by one linear map. -/
theorem exists_axis_linear {c c' : ℂ × ℂ → M} (hc : IsFlowBox φ c) (hc' : IsFlowBox φ c')
    (h0 : c 0 = c' 0) :
    ∃ (g : ℂ × ℂ → ℂ × ℂ) (A B : ℂ →L[ℝ] ℂ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧
      Injective A ∧ Injective B ∧
      (∀ z, ‖z‖ < ρ → ‖g z‖ < 1 ∧ g z ∈ boxDomain ∧ c' (g z) = c z ∧ ContDiffAt ℝ ∞ g z) ∧
      (∀ x, ‖x‖ < ρ → g (x, 0) = (A x, 0)) ∧
      ∀ x v w, ‖x‖ < ρ → (fderiv ℝ g (x, 0) (v, w)).2 = B w := by
  obtain ⟨g, ρ, hρ, hρ1, hg0, hg⟩ := exists_box_transition hc hc' h0
  have hn : ∀ x : ℂ, ‖x‖ < ρ → ‖((x, 0) : ℂ × ℂ)‖ < ρ := fun x hx => by
    simpa [Prod.norm_def] using hx
  have hdom : ∀ z : ℂ × ℂ, ‖z‖ < ρ → z ∈ boxDomain := fun z hz =>
    ⟨((norm_fst_le z).trans_lt hz).trans_le (by linarith),
      ((norm_snd_le z).trans_lt hz).trans_le (by linarith)⟩
  have hflow : ∀ z t, ‖z‖ < ρ → ‖boxFlow t z‖ < ρ → boxFlow t (g z) ∈ boxDomain →
      g (boxFlow t z) = boxFlow t (g z) := fun z t hz hzt hgt => by
    refine hc'.injOn (hg _ hzt).2.1 hgt ?_
    rw [(hg _ hzt).2.2.1, ← hc'.flow_eq _ (hg _ hz).2.1 t hgt, (hg _ hz).2.2.1,
      hc.flow_eq _ (hdom z hz) t (hdom _ hzt)]
  have hcontr : ∀ (x : ℂ) t, ‖x‖ < ρ → 0 ≤ t → ‖boxFlow t ((x, 0) : ℂ × ℂ)‖ < ρ := fun x t hx ht => by
    simp only [boxFlow_apply, smul_zero]
    refine hn _ ?_
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.2 (by linarith))).trans_lt hx
  -- the axis is carried into the axis
  have hsnd : ∀ x, ‖x‖ < ρ → (g (x, 0)).2 = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨hlt, hd, -⟩ := hg _ (hn x hx)
    set q := ‖(g (x, 0)).2‖
    have hq : 0 < q := norm_pos_iff.2 hne
    have hq1 : q < 1 := (norm_snd_le _).trans_lt hlt
    set t := Real.log (3 / 2 / q)
    have ht : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
    have hnorm : ‖(boxFlow t (g (x, 0))).2‖ = 3 / 2 := by
      rw [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.exp_log (by positivity)]
      exact div_mul_cancel₀ _ hq.ne'
    have hm : boxFlow t (g (x, 0)) ∈ boxDomain := by
      refine ⟨?_, by rw [hnorm]; norm_num⟩
      rw [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans_lt
        hd.1
    have h2 := (norm_snd_le (g (boxFlow t ((x, 0) : ℂ × ℂ)))).trans_lt (hg _ (hcontr x t hx ht)).1
    rw [hflow _ t (hn x hx) (hcontr x t hx ht) hm, hnorm] at h2
    norm_num at h2
  have hmem : ∀ x t, ‖x‖ < ρ → 0 ≤ t → boxFlow t (g (x, 0)) ∈ boxDomain := fun x t hx ht => by
    refine ⟨?_, by simp [boxFlow_apply, hsnd x hx]⟩
    rw [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans_lt
      (hg _ (hn x hx)).2.1.1
  set D := fderiv ℝ g 0
  have hρ0 : ‖(0 : ℂ × ℂ)‖ < ρ := by simpa using hρ
  have hD : HasFDerivAt g D 0 := ((hg 0 hρ0).2.2.2.1.differentiableAt (by simp)).hasFDerivAt
  set A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (D.comp (.inl ℝ ℂ ℂ))
  set B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (.inr ℝ ℂ ℂ))
  -- homogeneity makes the map linear on the axis
  have hlin : ∀ x, ‖x‖ < ρ → g (x, 0) = (A x, 0) := by
    intro x hx
    refine Prod.ext ?_ (hsnd x hx)
    have hline : HasDerivWithinAt (fun r : ℝ => (g (r • (x, 0))).1) (A x) (Ioi 0) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => r • ((x, 0) : ℂ × ℂ)) (x, 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((x, 0) : ℂ × ℂ)
      have h2 := (hD.fst.congr_fderiv rfl)
      have h3 := HasFDerivAt.comp_hasDerivAt (l := fun z => (g z).1) (0 : ℝ)
        (by rw [zero_smul]; exact h2) h1
      exact h3.hasDerivWithinAt
    have hscale : ∀ r ∈ Ioc (0 : ℝ) 1, (g (r • ((x, 0) : ℂ × ℂ))).1 = r • (g (x, 0)).1 := by
      intro r hr
      have ht : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr.1.le hr.2)
      have h := hflow _ _ (hn x hx) (hcontr x _ hx ht) (hmem x _ hx ht)
      simp only [boxFlow_apply, neg_neg, Real.exp_log hr.1, smul_zero] at h
      rw [Prod.smul_mk, smul_zero, h]
    have hslope : Tendsto (slope (fun r : ℝ => (g (r • ((x, 0) : ℂ × ℂ))).1) 0) (𝓝[>] 0)
        (𝓝 (g (x, 0)).1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
      rw [slope, vsub_eq_sub, hscale r hr, zero_smul, hg0, Prod.fst_zero, sub_zero, sub_zero,
        smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
    exact tendsto_nhds_unique hslope
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hline)
  have hA0 : ∀ v, D (v, 0) = (A v, 0) := fun v => by
    refine Prod.ext rfl ?_
    have h1 : HasFDerivAt (fun x : ℂ => (g (x, 0)).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (D.comp (.inl ℝ ℂ ℂ))) 0 :=
      (hD.comp (f := fun x : ℂ => ((x, 0) : ℂ × ℂ)) (0 : ℂ)
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).prodMk (hasFDerivAt_const 0 0))).snd
    have h2 : (fun x : ℂ => (g (x, 0)).2) =ᶠ[𝓝 0] fun _ => 0 :=
      eventually_of_mem (ball_mem_nhds 0 hρ) fun x hx => hsnd x (mem_ball_zero_iff.1 hx)
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq h2)) v
  have hDinj : Injective D := (hg 0 hρ0).2.2.2.2
  have hAinj : Injective A := fun v v' e => congrArg Prod.fst
    (hDinj (show D (v, 0) = D (v', 0) by rw [hA0, hA0, e]))
  have hBinj : Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun w hw => ?_
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hAinj
      (D (0, w)).1
    have e : D (0, w) = D (v, 0) := by rw [hA0]; exact Prod.ext hv.symm hw
    exact congrArg Prod.snd (hDinj e)
  refine ⟨g, A, B, ρ, hρ, hρ1, hAinj, hBinj,
    fun z hz => ⟨(hg z hz).1, (hg z hz).2.1, (hg z hz).2.2.1, (hg z hz).2.2.2.1⟩, hlin,
    fun x v w hx => ?_⟩
  -- the differential of the second coordinate
  have hz := hn x hx
  set L := fderiv ℝ g (x, 0)
  have hL : HasFDerivAt g L (x, 0) :=
    ((hg _ hz).2.2.2.1.differentiableAt (by simp)).hasFDerivAt
  have hv0 : (L (v, 0)).2 = 0 := by
    have h1 : HasFDerivAt (fun y : ℂ => (g (y, 0)).2)
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (L.comp (.inl ℝ ℂ ℂ))) x :=
      (hL.comp (f := fun y : ℂ => ((y, 0) : ℂ × ℂ)) x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const 0 x))).snd
    have h2 : (fun y : ℂ => (g (y, 0)).2) =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)) fun y hy =>
        hsnd y (mem_ball_zero_iff.1 hy)
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq h2)) v
  have hcomm : ∀ t, 0 ≤ t → (fderiv ℝ g (boxFlow t (x, 0)) (0, w)).2 = (L (0, w)).2 := by
    intro t ht
    have hev : (fun z => g (boxFlow t z)) =ᶠ[𝓝 ((x, 0) : ℂ × ℂ)] fun z => boxFlow t (g z) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz,
        (boxFlow t).continuous.continuousAt.preimage_mem_nhds
          ((isOpen_lt continuous_norm continuous_const).mem_nhds (hcontr x t hx ht)),
        ((boxFlow t).continuous.continuousAt.comp (hg _ hz).2.2.2.1.continuousAt).preimage_mem_nhds
          (isOpen_boxDomain.mem_nhds (hmem x t hx ht))] with z h1 h2 h3 using hflow z t h1 h2 h3
    have h1 := ((hg _ (hcontr x t hx ht)).2.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp
      ((x, 0) : ℂ × ℂ) ((boxFlow t).hasFDerivAt (x := ((x, 0) : ℂ × ℂ)))
    have h2 := ((boxFlow t).hasFDerivAt (x := g (x, 0))).comp ((x, 0) : ℂ × ℂ) hL
    have h := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq hev)) ((0 : ℂ), w)
    change fderiv ℝ g (boxFlow t (x, 0)) (boxFlow t ((0 : ℂ), w)) = boxFlow t (L (0, w)) at h
    have e := congrArg Prod.snd h
    rw [show boxFlow t ((0 : ℂ), w) = Real.exp t • ((0 : ℂ), w) by simp,
      map_smul, boxFlow_apply] at e
    exact smul_right_injective ℂ (Real.exp_pos t).ne' e
  have hlim : Tendsto (fun t : ℝ => (fderiv ℝ g (boxFlow t (x, 0)) (0, w)).2) atTop (𝓝 (B w)) := by
    have h1 : Tendsto (fun t : ℝ => boxFlow t ((x, 0) : ℂ × ℂ)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => Real.exp (-t) • x) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x
      have h4 := h3.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))
      simp only [boxFlow_apply, smul_zero]
      exact h4
    have hc0 : ContinuousAt (fun z => (fderiv ℝ g z (0, w)).2) 0 :=
      (((hg 0 hρ0).2.2.2.1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).snd
    exact hc0.tendsto.comp h1
  have hB : (L (0, w)).2 = B w := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (hcomm t ht).symm)) hlim
  rw [show ((v, w) : ℂ × ℂ) = (v, 0) + (0, w) by simp, map_add, Prod.snd_add, hv0, zero_add, hB]

end HandleCalculus.Cerf

end
