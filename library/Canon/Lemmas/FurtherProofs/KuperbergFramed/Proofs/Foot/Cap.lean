/-
Plane pieces of a surface are closed by caps.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# Plane pieces closed by caps

A handlebody is cut along a disc.  A plane piece of its surface around the rim of the disc is closed
by the cap on one side of the disc.

## Main results

* `FurtherProofs.KuperbergFramed.exists_cappedPlane`
-/

open Set Filter Metric Function Canon.Chartwise
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The height of the cap over a point of the plane, in terms of the squared distance from the
centre. -/
private theorem exists_height {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ S : ℝ → ℝ,
    (∀ r ∈ Icc (0 : ℝ) 4, ContDiffAt ℝ ∞ S r ∧ 0 ≤ S r ∧ capHeight ε (S r) * (1 + S r) ^ 2 = r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ capHeight ε s → S (capHeight ε s * (1 + s) ^ 2) = s := by
  have hd : ContDiff ℝ ∞ (capHeight ε) := contDiff_capHeight hε
  have h1 : capHeight ε (ε / 2) = -1 :=
    capHeight_of_le hε (abs_of_pos (half_pos hε)).le
  have h2 (s : ℝ) (hs : ε ≤ s) : capHeight ε s = 1 := capHeight_of_ge hε (hs.trans (le_abs_self s))
  have hmono : StrictMonoOn (capHeight ε) (Icc (ε / 2) ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hd.continuous.continuousOn fun s hs => by
      rw [interior_Icc] at hs
      exact deriv_capHeight_pos hs.1 hs.2
  obtain ⟨s₀, hs₀, h0⟩ := intermediate_value_Icc (half_le_self hε.le)
    hd.continuous.continuousOn (show (0 : ℝ) ∈ Icc (capHeight ε (ε / 2)) (capHeight ε ε) by
      rw [h1, h2 ε le_rfl]
      norm_num)
  have hs₀' : ε / 2 < s₀ := hs₀.1.lt_of_ne fun h => by
    rw [← h, h1] at h0
    norm_num at h0
  have hs₀0 : 0 < s₀ := (half_pos hε).trans hs₀'
  have hpos (s : ℝ) (hs : s₀ ≤ s) : 0 ≤ capHeight ε s := by
    rcases le_total s ε with h | h
    · exact h0.ge.trans (hmono.monotoneOn hs₀ ⟨hs₀.1.trans hs, h⟩ hs)
    · rw [h2 s h]
      exact zero_le_one
  have hle (s : ℝ) (hs : 0 ≤ s) (h : 0 ≤ capHeight ε s) : s₀ ≤ s := by
    by_contra! hlt
    rcases le_total s (ε / 2) with h' | h'
    · rw [capHeight_of_le hε ((abs_of_nonneg hs).trans_le h')] at h
      norm_num at h
    · exact (hmono ⟨h', hlt.le.trans hs₀.2⟩ hs₀ hlt).not_ge (h0.trans_le h)
  set Q : ℝ → ℝ := fun s => capHeight ε s * (1 + s) ^ 2 with hQ
  have hQd : ContDiff ℝ ∞ Q := hd.mul ((contDiff_const.add contDiff_id).pow 2)
  have hQ' (s : ℝ) (hs : s₀ ≤ s) : 0 < deriv Q s := by
    have h3 : HasDerivAt Q (deriv (capHeight ε) s * (1 + s) ^ 2 +
        capHeight ε s * (2 * (1 + s))) s :=
      ((hd.differentiable (by simp) s).hasDerivAt.mul
        (((hasDerivAt_id s).const_add 1).pow 2)).congr_deriv (by simp)
    rw [h3.deriv]
    rcases lt_or_ge s ε with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (deriv_capHeight_pos (hs₀'.trans_le hs) h)
        (pow_pos (by linarith) 2)) (mul_nonneg (hpos s hs) (by linarith))
    · have h4 : deriv (capHeight ε) s = 0 := IsLocalMax.deriv_eq_zero
        (Eventually.of_forall fun t => (capHeight_le_one ε t).trans_eq (h2 s h).symm)
      rw [h4, h2 s h]
      linarith
  have hQmono : StrictMonoOn Q (Icc s₀ 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hQd.continuous.continuousOn fun s hs =>
      hQ' s (interior_subset hs).1
  obtain ⟨e, hKe, -, he, -, he'⟩ := exists_openPartialHomeomorph_of_isCompact (𝕜 := ℝ)
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (n := ∞) isCompact_Icc isOpen_univ (subset_univ _) hQmono.injOn
    fun s hs => isLocalDiffeomorphAt_of_injective_fderiv univ_mem hQd.contDiffOn
      fun a b hab => by
        rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hab
        exact (mul_left_injective₀ (hQ' s hs.1).ne') hab
  have hinv (s : ℝ) (hs : s ∈ Icc s₀ 1) : e.symm (Q s) = s := by
    rw [← he, e.left_inv (hKe hs)]
  refine ⟨e.symm, fun r hr => ?_, fun s hs h => hinv s ⟨hle s hs.1 h, hs.2⟩⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hs₀.2.trans hε1.le) hQd.continuous.continuousOn
    (show r ∈ Icc (Q s₀) (Q 1) by
      simp only [hQ, h0, h2 1 hε1.le]
      norm_num
      exact hr)
  rw [hinv s hs]
  refine ⟨?_, hs₀0.le.trans hs.1, rfl⟩
  have h5 : Q s ∈ e.target := he ▸ e.map_source (hKe hs)
  exact ((contMDiffOn_iff_contDiffOn.1 he').contDiffAt (e.open_target.mem_nhds h5))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {κ : M → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M} {U : Set ℂ} {c : ℂ → M}

/-- **A plane piece is closed by a cap.** After the cut along a disc the plane piece of the surface
outside its rim is continued over the cap on this side of the disc. -/
theorem exists_cappedPlane (hc : IsLevelPlane κ U c) (hU : sphere 0 1 ⊆ U)
    (he : IsMeridianChart κ e) (hrim : ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (sphere 0 1 ×ˢ {0}),
      ‖q.1‖ = 1 → e q = c ((1 + q.2) • q.1)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : M → ℝ,
      (∀ p ∉ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε), SignType.sign (k p) = SignType.sign (κ p)) →
      (∀ w s, ‖w‖ ≤ 1 → |s| ≤ ε → k (e (w, s)) = capHeight ε s - ‖w‖ ^ 2) →
      ∃ c' : ℂ → M, IsLevelPlane k (U ∪ ball 0 1) c' ∧ (∀ z ∈ U, 1 + ε ≤ ‖z‖ → c' z = c z) ∧
        c' '' closedBall 0 (1 + ε) = {p | k p = 0} ∩ e '' (closedBall 0 1 ×ˢ Icc 0 ε) := by
  obtain ⟨τ₁, hτ₁, h₁⟩ := exists_prod_Icc_subset (isCompact_closedBall (0 : ℂ) 1) e.open_source
    he.disc_subset
  have h0U : ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (sphere 0 1 ×ˢ {0}), (1 + q.2) • q.1 ∈ U := by
    have h : Continuous fun q : ℂ × ℝ => (1 + q.2) • q.1 := by fun_prop
    refine mem_nhdsSet_iff_forall.2 fun q hq => h.continuousAt.preimage_mem_nhds
      (hc.isOpen.mem_nhds ?_)
    rw [show q.2 = 0 from hq.2, add_zero, one_smul]
    exact hU hq.1
  obtain ⟨W, hW, hSW, hWh⟩ := mem_nhdsSet_iff_exists.1 (hrim.and h0U)
  obtain ⟨τ₂, hτ₂, h₂⟩ := exists_prod_Icc_subset (isCompact_sphere (0 : ℂ) 1) hW hSW
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min (lt_min hτ₁ hτ₂) one_pos))]
  rintro ε ⟨hε, hετ⟩ k hsign hcap
  obtain ⟨hε₁, hε₂, hε1⟩ : 2 * ε ≤ τ₁ ∧ 2 * ε ≤ τ₂ ∧ 2 * ε < 1 := by
    have := lt_min_iff.1 ((lt_div_iff₀' two_pos).1 hετ)
    exact ⟨(this.1.trans_le (min_le_left _ _)).le, (this.1.trans_le (min_le_right _ _)).le, this.2⟩
  replace h₁ := h₁ _ hε₁
  replace h₂ := (h₂ _ hε₂).trans hWh
  obtain ⟨S, hS, hS'⟩ := exists_height hε (by linarith)
  -- points of the surface in the chart
  have hκ (z : ℂ) (hz : z ∈ U) (w : ℂ) (t : ℝ) (hw : ‖w‖ ≤ 1) (ht : |t| ≤ 2 * ε)
      (h : e (w, t) = c z) : (1 + t) • w = z := by
    have hw1 : ‖w‖ = 1 := (he.eq_zero_iff (w, t) (h₁ ⟨mem_closedBall_zero_iff.2 hw,
      abs_le.1 ht⟩)).1 (by rw [h, hc.apply_eq_zero z hz])
    have h3 := h₂ (show (w, t) ∈ _ from ⟨mem_sphere_zero_iff_norm.2 hw1, abs_le.1 ht⟩)
    exact hc.injOn h3.2 hz ((h3.1 hw1).symm.trans h)
  -- the cap
  set s : ℂ → ℝ := fun z => S (‖z‖ ^ 2) with hs
  let g : ℂ → ℂ × ℝ := fun z => ((1 + s z)⁻¹ • z, s z)
  have hr (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : ‖z‖ ^ 2 ∈ Icc (0 : ℝ) 4 :=
    ⟨by positivity, by nlinarith [norm_nonneg z]⟩
  have hs0 (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : 0 ≤ s z := (hS _ (hr z hz)).2.1
  have hsq (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : capHeight ε (s z) * (1 + s z) ^ 2 = ‖z‖ ^ 2 :=
    (hS _ (hr z hz)).2.2
  have hg (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : (1 + (g z).2) • (g z).1 = z :=
    smul_inv_smul₀ (by linarith [hs0 z hz]) z
  have hw (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : ‖(g z).1‖ ^ 2 = capHeight ε (s z) := by
    have h3 := hs0 z hz
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), mul_pow, ← hsq z hz]
    field_simp
  have hw1 (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : ‖(g z).1‖ ≤ 1 := by
    have h3 := hw z hz ▸ capHeight_le_one ε (s z)
    nlinarith [norm_nonneg (g z).1]
  have hge (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) (h : ε ≤ s z) : 1 + s z = ‖z‖ := by
    have h3 := hsq z hz
    rw [capHeight_of_ge hε (h.trans (le_abs_self _)), one_mul] at h3
    exact (pow_left_inj₀ (by linarith) (norm_nonneg z) two_ne_zero).1 h3
  have hs2 (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : |s z| ≤ 2 * ε := by
    rw [abs_of_nonneg (hs0 z hz)]
    by_contra! h
    linarith [hge z hz (by linarith)]
  have hsε (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) : s z ≤ ε := by
    by_contra! h
    linarith [hge z (by linarith) h.le]
  have hgs (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : g z ∈ e.source :=
    h₁ ⟨mem_closedBall_zero_iff.2 (hw1 z hz), abs_le.1 (hs2 z hz)⟩
  have hout (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) (h : 1 + ε ≤ ‖z‖) : e (g z) = c z := by
    have h3 : ε ≤ s z := by
      by_contra! h3
      nlinarith [hsq z hz, hs0 z hz, capHeight_le_one ε (s z), sq_nonneg (1 + s z)]
    have h4 : ‖(g z).1‖ = 1 := by
      have h5 := hw z hz
      rw [capHeight_of_ge hε (h3.trans (le_abs_self _))] at h5
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
    rw [(h₂ (show g z ∈ _ from ⟨mem_sphere_zero_iff_norm.2 h4, abs_le.1 (hs2 z hz)⟩)).1 h4, hg z hz]
  let c' : ℂ → M := fun z => if ‖z‖ ≤ 1 + ε then e (g z) else c z
  have hc₁ (z : ℂ) (hz : ‖z‖ < 1 + 2 * ε) : c' z = e (g z) := by
    by_cases h : ‖z‖ ≤ 1 + ε
    · exact if_pos h
    · exact (if_neg h).trans (hout z hz (not_le.1 h).le).symm
  have hc₂ (z : ℂ) (hz : 1 + ε ≤ ‖z‖) : c' z = c z := by
    rcases hz.eq_or_lt with h | h
    · exact (if_pos h.ge).trans (hout z (by linarith) hz)
    · exact if_neg h.not_ge
  have hcases (z : ℂ) (hz : z ∈ U ∪ ball 0 1) : ‖z‖ ≤ 1 + ε ∨ 1 + ε < ‖z‖ ∧ z ∈ U := by
    refine (le_or_gt ‖z‖ (1 + ε)).imp_right fun h => ⟨h, hz.resolve_right fun h' => ?_⟩
    linarith [mem_ball_zero_iff.1 h']
  have hlt (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) : ‖z‖ < 1 + 2 * ε := by linarith
  -- the plane piece is smooth
  have hc₁' (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) : c' =ᶠ[𝓝 z] fun z => e (g z) :=
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (hlt z hz)).mono hc₁
  have hc₂' (z : ℂ) (hz : 1 + ε < ‖z‖) : c' =ᶠ[𝓝 z] c :=
    (continuousAt_const.eventually_lt continuous_norm.continuousAt hz).mono fun z hz => hc₂ z hz.le
  have hsm (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => e (g z)) z := by
    have h3 : ContDiffAt ℝ ∞ s z :=
      (hS _ (hr z (hlt z hz))).1.comp z (contDiff_norm_sq ℝ).contDiffAt
    have h4 : ContDiffAt ℝ ∞ g z := (((contDiffAt_const.add h3).inv
      (by linarith [hs0 z (hlt z hz)])).smul contDiffAt_id).prodMk h3
    exact (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hgs z (hlt z hz)))).comp z
      h4.contMDiffAt
  have hinj (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) :
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => e (g z)) z) := by
    let L : ℂ × ℝ → ℂ := fun q => (1 + q.2) • q.1
    have h3 : ContDiff ℝ ∞ L := by fun_prop
    have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun p => L (e.symm p)) (e (g z)) :=
      h3.contDiffAt.contMDiffAt.comp _ (he.contMDiffOn_symm.contMDiffAt
        (e.open_target.mem_nhds (e.map_source (hgs z (hlt z hz)))))
    have h5 := mfderiv_comp z (h4.mdifferentiableAt (by simp))
      ((hsm z hz).mdifferentiableAt (by simp))
    have h6 : (fun p => L (e.symm p)) ∘ (fun z => e (g z)) =ᶠ[𝓝 z] id :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const (hlt z hz)).mono fun y hy => by
        rw [comp_apply, e.left_inv (hgs y hy)]
        exact hg y hy
    rw [h6.mfderiv_eq, mfderiv_id] at h5
    exact LeftInverse.injective fun v => (DFunLike.congr_fun h5 v).symm
  have hzero (z : ℂ) (hz : ‖z‖ ≤ 1 + ε) : k (c' z) = 0 := by
    have h3 := hlt z hz
    refine (congrArg k (hc₁ z h3)).trans ((hcap _ _ (hw1 z h3) ?_).trans ?_)
    · rw [abs_of_nonneg (hs0 z h3)]
      exact hsε z hz
    · rw [hw z h3, sub_self]
  refine ⟨c', ⟨hc.isOpen.union isOpen_ball, fun z hz => ?_, fun z hz z' hz' h => ?_,
    fun z hz => ?_, fun z hz => ?_⟩, fun z _ => hc₂ z, Subset.antisymm ?_ ?_⟩
  · rcases hcases z hz with h | ⟨h, hzU⟩
    · exact ((hsm z h).congr_of_eventuallyEq (hc₁' z h)).contMDiffWithinAt
    · exact ((hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hzU)).congr_of_eventuallyEq
        (hc₂' z h)).contMDiffWithinAt
  · have h3 (z z' : ℂ) (h1 : ‖z‖ ≤ 1 + ε) (h2 : 1 + ε < ‖z'‖ ∧ z' ∈ U) (h : c' z = c' z') :
        z = z' := by
      rw [hc₁ z (hlt z h1), hc₂ z' h2.1.le] at h
      rw [← hg z (hlt z h1)]
      exact hκ z' h2.2 _ _ (hw1 z (hlt z h1)) (hs2 z (hlt z h1)) h
    rcases hcases z hz with h1 | h1 <;> rcases hcases z' hz' with h2 | h2
    · rw [hc₁ z (hlt z h1), hc₁ z' (hlt z' h2)] at h
      rw [← hg z (hlt z h1), e.injOn (hgs z (hlt z h1)) (hgs z' (hlt z' h2)) h, hg z' (hlt z' h2)]
    · exact h3 z z' h1 h2 h
    · exact (h3 z' z h2 h1 h.symm).symm
    · rw [hc₂ z h1.1.le, hc₂ z' h2.1.le] at h
      exact hc.injOn h1.2 h2.2 h
  · rcases hcases z hz with h | ⟨h, hzU⟩
    · rw [(hc₁' z h).mfderiv_eq]
      exact hinj z h
    · rw [(hc₂' z h).mfderiv_eq]
      exact hc.injective_mfderiv z hzU
  · rcases hcases z hz with h | ⟨h, hzU⟩
    · exact hzero z h
    · rw [hc₂ z h.le, ← sign_eq_zero_iff, hsign, hc.apply_eq_zero z hzU, sign_zero]
      rintro ⟨⟨w, t⟩, ⟨h1, h2⟩, h3⟩
      have h4 := congrArg norm (hκ z hzU w t (mem_closedBall_zero_iff.1 h1)
        ((abs_le.2 h2).trans (by linarith)) h3)
      rw [norm_smul, Real.norm_of_nonneg (by linarith [h2.1])] at h4
      nlinarith [mem_closedBall_zero_iff.1 h1, norm_nonneg w, h2.1, h2.2]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨hzero z hz, hc₁ z (hlt z hz) ▸ mem_image_of_mem e
      ⟨mem_closedBall_zero_iff.2 (hw1 z (hlt z hz)), hs0 z (hlt z hz), hsε z hz⟩⟩
  · rintro _ ⟨h, ⟨w, t⟩, ⟨h1, h2⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at h1
    have h3 : capHeight ε t = ‖w‖ ^ 2 := by
      rw [← sub_eq_zero, ← hcap w t h1 (abs_le.2 ⟨by linarith [h2.1], h2.2⟩)]
      exact h
    have h4 : ‖(1 + t) • w‖ = (1 + t) * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [h2.1])]
    have h5 : ‖(1 + t) • w‖ ≤ 1 + ε := by
      rw [h4]
      nlinarith [norm_nonneg w, h2.1, h2.2]
    have h6 : s ((1 + t) • w) = t := by
      rw [hs]
      beta_reduce
      rw [h4, mul_pow, ← h3, mul_comm]
      exact hS' t ⟨h2.1, by linarith [h2.2]⟩ (h3 ▸ sq_nonneg _)
    refine ⟨(1 + t) • w, mem_closedBall_zero_iff.2 h5, ?_⟩
    rw [hc₁ _ (hlt _ h5)]
    simp only [g, h6]
    rw [inv_smul_smul₀ (by linarith [h2.1])]

end FurtherProofs.KuperbergFramed
