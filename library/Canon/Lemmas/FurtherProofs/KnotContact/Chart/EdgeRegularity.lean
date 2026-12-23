/-
Continuous maps of the half plane that are holomorphic inside and have their edge on a conical
Lagrangian are smooth up to the edge.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EllipticBounds

/-!
# Regularity at the edge

A map of a part of the closed half plane that is continuous, sends the real line into a conical
Lagrangian and is smooth and holomorphic inside is a holomorphic curve: it is smooth up to the edge.

## Main results

* `KnotContact.Compactness.IsFamily.isCurve_of_continuousOn`: such maps are holomorphic curves.
-/

open Set Filter Topology Metric
open scoped ContDiff
open FloerAnalysis

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {T : Target} {D : Set ℂ} {u : ℂ → Phase}

/-- A smooth structure is smooth in a chart. -/
theorem contDiffOn_chartStructure {φ : OpenPartialHomeomorph Phase Phase}
    (hs : φ.source ⊆ punctured) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) {J : Phase → Phase →L[ℝ] Phase}
    (hJ : ContDiffOn ℝ ∞ J punctured) : ContDiffOn ℝ ∞ (chartStructure φ J) φ.target :=
  ((hφ.fderiv_of_isOpen φ.open_source (by simp)).comp hφ' φ.mapsTo_symm).clm_comp
    ((hJ.comp hφ' (φ.mapsTo_symm.mono_right hs)).clm_comp
      (hφ'.fderiv_of_isOpen φ.open_target (by simp)))

/-- A continuous map that is holomorphic inside the half plane and sends the edge into a conical
Lagrangian is smooth at the edge. -/
theorem IsFamily.contDiffWithinAt_edge (h : IsFamily 𝒯) (hT : T ∈ 𝒯) (hL : IsLagrangianCone L)
    (hD : IsOpen D) (hu : ContinuousOn u (D ∩ upperHalf)) (hb : ∀ s : ℝ, (s : ℂ) ∈ D → u s ∈ L)
    (hin : ∀ z ∈ D, 0 < z.im → ContDiffAt ℝ ∞ u z ∧
      fderiv ℝ u z 1 + T.acs (u z) (fderiv ℝ u z Complex.I) = 0)
    {s : ℝ} (hs : (s : ℂ) ∈ D) : ContDiffWithinAt ℝ ∞ u upperHalf s := by
  obtain ⟨φ, V, hxs, hφs, hφ, hφ', -, hV⟩ := hL.straight (u s) (hb s hs)
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  set P : Phase →L[ℝ] Phase := ContinuousLinearMap.id ℝ Phase - V.subtypeL.comp f with hPdef
  have hP (v : Phase) (hv : P v = 0) : v ∈ V := by
    rw [show v = f v from sub_eq_zero.1 hv]
    exact (f v).2
  have hP' (v : Phase) (hv : v ∈ V) : P v = 0 :=
    sub_eq_zero.2 (congrArg Subtype.val (hf ⟨v, hv⟩)).symm
  obtain ⟨c, r, hr, hrt, hinj⟩ := h.exists_injective_bound hL hφs hφ hφ' hV hP hxs (hb s hs)
  have hs0 : (s : ℂ) ∈ upperHalf := show (0 : ℝ) ≤ (s : ℂ).im by simp
  -- a rectangle in the chart
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ z ∈ upperHalf, dist z s < ε → z ∈ D ∧ u z ∈ φ.source := by
    have h1 : ∀ᶠ z in 𝓝[upperHalf] (s : ℂ), z ∈ D ∧ u z ∈ φ.source := by
      have h2 := (hu s ⟨hs, hs0⟩).eventually (φ.open_source.mem_nhds hxs)
      rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hs))] at h2
      filter_upwards [h2, mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hs)] with z h2 hz using ⟨hz, h2⟩
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨ε, hε, fun z hz hzs => h2 ⟨hzs, hz⟩⟩
  have ha : 0 < ε / 3 := by positivity
  set e : ℝ × ℝ → ℂ := fun p => s + planeEquiv p with he
  have hes : ContDiff ℝ ∞ e := contDiff_const.add planeEquiv.contDiff
  have him : ∀ p, (e p).im = p.1 := fun p => by simp [he, planeEquiv_apply]
  have hmem : ∀ p ∈ closedRect (ε / 3) (ε / 3), e p ∈ upperHalf ∧ e p ∈ D ∧ u (e p) ∈ φ.source :=
    fun p hp => by
      have h1 : e p ∈ upperHalf := show 0 ≤ (e p).im by rw [him]; exact hp.1.1
      refine ⟨h1, hεs _ h1 ?_⟩
      rw [dist_eq_norm, he, add_sub_cancel_left]
      refine (norm_planeEquiv_le p).trans_lt ?_
      have h2 : ‖p‖ ≤ ε / 3 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1.1]
        exact max_le hp.1.2 (abs_le.2 hp.2)
      linarith
  have hopen : ∀ p ∈ openRect (ε / 3) (ε / 3), 0 < (e p).im := fun p hp => by
    rw [him]
    exact hp.1.1
  have hder : ∀ p ∈ openRect (ε / 3) (ε / 3), HasFDerivAt (fun p => φ (u (e p)))
      ((fderiv ℝ φ (u (e p))).comp ((fderiv ℝ u (e p)).comp (planeEquiv : ℝ × ℝ →L[ℝ] ℂ))) p :=
    fun p hp => by
      obtain ⟨-, hD', hs'⟩ := hmem p (openRect_subset_closedRect hp)
      exact ((hφ.contDiffAt (φ.open_source.mem_nhds hs')).differentiableAt
        (by simp)).hasFDerivAt.comp p
          ((((hin _ hD' (hopen p hp)).1.differentiableAt (by simp)).hasFDerivAt).comp p
            (planeEquiv.hasFDerivAt.const_add (s : ℂ)))
  have h0 : e (0, 0) = s := by simp [he, planeEquiv_apply]
  obtain ⟨r', hr', hsm⟩ := exists_contDiffOn_closedRect (P := P) (O := φ.target)
    (A := fun q => -chartStructure φ T.acs q.2) (B := fun _ => 0) (u := fun p => φ (u (e p)))
    φ.open_target ha ha
    ((contDiffOn_chartStructure hφs hφ hφ' (h.contDiffOn_acs T hT)).comp contDiffOn_snd
      fun q hq => hq.2).neg contDiffOn_const
    (fun q hq v => by
      simpa using chartStructure_apply_apply hφ hφ' hq.2
        (h.apply_apply _ hT _ (hφs (φ.map_target hq.2))) v)
    (fun v hv hv' => by
      rw [h0] at hv'
      have h2 := hinj T hT (φ (u s)) (mem_closedBall_self hr.le) v
      rw [neg_apply, map_neg, neg_eq_zero] at hv'
      rw [hv, hv', norm_zero, add_zero, mul_zero] at h2
      exact norm_le_zero_iff.1 h2)
    (hφ.continuousOn.comp (hu.comp hes.continuous.continuousOn fun p hp =>
      ⟨(hmem p hp).2.1, (hmem p hp).1⟩) fun p hp => (hmem p hp).2.2)
    (fun p hp => φ.map_source (hmem p hp).2.2)
    (fun p hp => by
      obtain ⟨-, hD', hs'⟩ := hmem p (openRect_subset_closedRect hp)
      exact ((hφ.contDiffAt (φ.open_source.mem_nhds hs')).comp p
        ((hin _ hD' (hopen p hp)).1.comp p hes.contDiffAt)).contDiffWithinAt)
    (fun p hp => by
      obtain ⟨-, hD', hs'⟩ := hmem p (openRect_subset_closedRect hp)
      have h1 := (hin _ hD' (hopen p hp)).2
      have h2 : planeEquiv (1, 0) = Complex.I := by simp [planeEquiv_apply]
      have h3 : planeEquiv (0, 1) = 1 := by simp [planeEquiv_apply]
      simp only [dirDeriv, (hder p hp).fderiv, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearEquiv.coe_coe, chartStructure_fderiv hφ hφ' _ hs', h2, h3]
      rw [eq_neg_of_add_eq_zero_left h1, map_neg, h.apply_apply T hT _ (hφs hs')]
      simp)
    (fun t ht => by
      have h1 := (hmem (0, t) ⟨⟨le_rfl, ha.le⟩, ht⟩).2
      have h2 : e (0, t) = ((s + t : ℝ) : ℂ) := by simp [he, planeEquiv_apply]
      rw [h2] at h1
      rw [h2]
      exact hP' _ ((hV _ h1.2).1 (hb _ h1.1)))
  -- back to the half plane
  set e' : ℂ → ℝ × ℝ := fun z => planeEquiv.symm (z - s) with he'
  have hes' : ContDiff ℝ ∞ e' := planeEquiv.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hee : ∀ z, e (e' z) = z := fun z => by simp [he, he']
  set a' := min r' (ε / 3)
  have ha' : 0 < a' := by positivity
  have hnhds : e' ⁻¹' (Ioo (-a') a' ×ˢ Ioo (-a') a') ∈ 𝓝 (s : ℂ) :=
    hes'.continuous.continuousAt.preimage_mem_nhds (by
      rw [show e' s = (0, 0) by simp [he', Prod.zero_eq_mk]]
      exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos ha') ha')
        (Ioo_mem_nhds (neg_neg_of_pos ha') ha'))
  have hrect : ∀ z ∈ e' ⁻¹' (Ioo (-a') a' ×ˢ Ioo (-a') a') ∩ upperHalf, e' z ∈ closedRect a' a' :=
    fun z hz => ⟨⟨by rw [← him, hee]; exact hz.2, hz.1.1.2.le⟩, hz.1.2.1.le, hz.1.2.2.le⟩
  have hfin : ContDiffWithinAt ℝ ∞ (fun z => φ.symm (φ (u (e (e' z)))))
      (e' ⁻¹' (Ioo (-a') a' ×ˢ Ioo (-a') a') ∩ upperHalf) s := by
    have h1 : φ.symm (φ (u (e (e' s)))) ∈ φ.source := by rwa [hee, φ.left_inv hxs]
    have h2 : e' s ∈ closedRect a' a' := hrect s ⟨mem_of_mem_nhds hnhds, hs0⟩
    refine (hφ'.contDiffAt (φ.open_target.mem_nhds ?_)).comp_contDiffWithinAt (s : ℂ)
      (((hsm (e' s) (closedRect_mono (min_le_left _ _) (min_le_left _ _) h2)).comp (s : ℂ)
        hes'.contDiffAt.contDiffWithinAt fun z hz =>
          closedRect_mono (min_le_left _ _) (min_le_left _ _) (hrect z hz)))
    rw [hee]
    exact φ.map_source hxs
  have hval : ∀ z ∈ e' ⁻¹' (Ioo (-a') a' ×ˢ Ioo (-a') a') ∩ upperHalf,
      u z = φ.symm (φ (u (e (e' z)))) := fun z hz => by
    have h1 := hmem (e' z) (closedRect_mono (min_le_right _ _) (min_le_right _ _) (hrect z hz))
    rw [φ.left_inv h1.2.2, hee]
  exact (hfin.congr hval (hval s ⟨mem_of_mem_nhds hnhds, hs0⟩)).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds) self_mem_nhdsWithin)

/-- **Regularity at the edge.**  A continuous map of a part of the closed half plane that is smooth
and holomorphic inside and sends the edge into a conical Lagrangian is a holomorphic curve. -/
theorem IsFamily.isCurve_of_continuousOn (h : IsFamily 𝒯) (hT : T ∈ 𝒯) (hL : IsLagrangianCone L)
    (hD : IsOpen D) (hu : ContinuousOn u (D ∩ upperHalf)) (hp : MapsTo u (D ∩ upperHalf) punctured)
    (hb : ∀ s : ℝ, (s : ℂ) ∈ D → u s ∈ L)
    (hin : ∀ z ∈ D, 0 < z.im → ContDiffAt ℝ ∞ u z ∧
      fderiv ℝ u z 1 + T.acs (u z) (fderiv ℝ u z Complex.I) = 0) :
    IsCurve T.acs L upperHalf D u := by
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z hz =>
    Complex.ext rfl (by simp [hz])
  have hsm : ContDiffOn ℝ ∞ u (D ∩ upperHalf) := fun z hz => by
    rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h0 | h0
    · have h1 := h.contDiffWithinAt_edge hT hL hD hu hb hin (s := z.re)
        (by rw [hreal z h0.symm]; exact hz.1)
      rw [hreal z h0.symm] at h1
      exact h1.mono inter_subset_right
    · exact (hin z hz.1 h0).1.contDiffWithinAt
  refine ⟨hD, hsm, hp, ?_, ?_⟩
  · have hu' : UniqueDiffOn ℝ (upperHalf ∩ D) :=
      UniqueDiffOn.inter (fun z hz => uniqueDiffWithinAt_upper hz) hD
    have hd : ContinuousOn (fderivWithin ℝ u upperHalf) (D ∩ upperHalf) := by
      rw [inter_comm] at hsm ⊢
      exact (hsm.continuousOn_fderivWithin hu' (by simp)).congr fun z hz =>
        (fderivWithin_inter (hD.mem_nhds hz.2)).symm
    have hJ : ContinuousOn (fun z => T.acs (u z)) (D ∩ upperHalf) :=
      (h.contDiffOn_acs T hT).continuousOn.comp hu hp
    refine EqOn.of_subset_closure (s := D ∩ {z | 0 < z.im}) (g := fun _ => 0) (fun z hz => ?_)
      ((hd.clm_apply continuousOn_const).add (hJ.clm_apply (hd.clm_apply continuousOn_const)))
      continuousOn_const (inter_subset_inter_right _ fun z hz => le_of_lt (α := ℝ) hz)
      fun z hz => hD.inter_closure ⟨hz.1, ?_⟩
    · have hn : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz.2) fun _ h => le_of_lt (α := ℝ) h
      simpa only [fderivWithin_of_mem_nhds hn] using (hin z hz.1 hz.2).2
    · rw [Complex.closure_setOfPred_lt_im]
      exact hz.2
  · rintro z ⟨hz, hz'⟩
    rw [upperHalf, Complex.frontier_setOfPred_le_im] at hz'
    rw [← hreal z hz']
    exact hb _ (by rwa [hreal z hz'])

end KnotContact.Compactness
