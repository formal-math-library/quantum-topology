/-
A low height of a cut side is one of the side.
-/
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Glue
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SiteCoordinates
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Normal

/-!
# Low heights and cuts along meridian discs

A side is the side cut along a meridian disc with a handle of index one: a low height between a tube
and the cut side, continued over the slab by the model of the cut, has one critical point more, the
centre of the disc, and it is low.

## Main results

* `FurtherProofs.ContactClass.isNondegenerate_isLow_of_eq_neg_handleModel`: the critical point;
* `FurtherProofs.ContactClass.IsLowHeight.exists_of_isHandleCut`: the low height of the side.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon Canon.Chartwise HandleCalculus HandleCalculus.Site FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The slope of the model of a cut, upside down, is the height times this function. -/
private def modelSlope (τ t : ℝ) : ℝ :=
  -(4 * Real.exp 1 / τ ^ 2 * ((1 - (t / τ) ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - (t / τ) ^ 2)))

/-- The model of a cut, upside down in the coordinates of space, has this derivative. -/
private theorem hasFDerivAt_model (τ : ℝ) (y : E3) :
    HasFDerivAt (fun z : E3 => -handleModel τ (siteCoords z))
      (∑ l, ![y 0 * modelSlope τ (y 0), 2 * y 1, 2 * y 2] l •
        (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y := by
  have hp : ∀ l, HasFDerivAt (fun z : E3 => z l) (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y :=
    fun l => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  have hg : ∀ x, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := fun x => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hs : HasDerivAt (fun t : ℝ => 1 - (t / τ) ^ 2) (-(2 * (y 0 / τ) * (1 / τ))) (y 0) := by
    simpa using (((hasDerivAt_id' (y 0)).div_const τ).pow 2).const_sub 1
  have h1 := (((hg _).comp (y 0) hs).const_mul (2 * Real.exp 1)).comp_hasFDerivAt y (hp 0)
  have h2 := ((((hp 1).pow 2).add ((hp 2).pow 2)).sub_const 1).add h1
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z => ?_)
  · ext v
    simp [Fin.sum_univ_three, modelSlope]
    ring
  · simp [handleModel, siteCoords_apply, Complex.sq_norm, Complex.normSq_apply]
    ring

/-- The second derivative of the model at the centre of the disc. -/
private theorem fderiv_fderiv_model {τ : ℝ} (hτ : 0 < τ) (u v : E3) :
    fderiv ℝ (fderiv ℝ fun z : E3 => -handleModel τ (siteCoords z)) 0 u v =
      ∑ l, ![-(4 / τ ^ 2), 2, 2] l * u l * v l := by
  have h0 : HasDerivAt (fun t : ℝ => t * modelSlope τ t) (-(4 / τ ^ 2)) 0 := by
    have h1 : DifferentiableAt ℝ (modelSlope τ) 0 := by
      have h2 : DifferentiableAt ℝ (fun t : ℝ => 1 - (t / τ) ^ 2) 0 := by fun_prop
      have h3 : (1 : ℝ) - (0 / τ) ^ 2 ≠ 0 := by simp
      exact (((h2.inv h3).pow 2).mul ((expNegInvGlue.contDiff.differentiable
        (n := ∞) (by simp) _).comp (0 : ℝ) h2)).const_mul _ |>.neg
    refine ((hasDerivAt_id' (0 : ℝ)).mul h1.hasDerivAt).congr_deriv ?_
    have h2 : expNegInvGlue 1 = (Real.exp 1)⁻¹ := by simp [expNegInvGlue, Real.exp_neg]
    simp [modelSlope, h2]
    field_simp
  rw [fderiv_fderiv_eq_of_coordinates (G := fun l y => ![y 0 * modelSlope τ (y 0), 2 * y 1,
    2 * y 2] l) (G' := fun l => ![-(4 / τ ^ 2), 2, 2] l • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ))
    (.of_forall (hasFDerivAt_model τ))]
  · simp
  · intro l
    fin_cases l
    · exact (h0.comp_hasFDerivAt_of_eq (0 : E3) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt
        (by simp))
    · exact (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    · exact (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul 2

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {k h h₁ f : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M} {τ : ℝ}

omit [T2Space M] in
/-- Where a function is the model of a cut upside down, its only critical point below the cut is the
centre of the disc, and that one is non-degenerate and low. -/
theorem isNondegenerate_isLow_of_eq_neg_handleModel (he : IsMeridianChart h e) (hτ : 0 < τ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {p : ℂ × ℝ} (hp : p ∈ e.source)
    (hfp : ∀ᶠ q in 𝓝 p, f (e q) = -handleModel τ q) (hp1 : ‖p.1‖ < 1) (hp0 : handleModel τ p < 0)
    (hc : IsCriticalPoint (𝓡 3) f (e p)) :
    IsNondegenerateCriticalPoint (𝓡 3) f (e p) ∧ IsLowCritical f (e p) := by
  set ψ := siteCoords.toHomeomorph.transOpenPartialHomeomorph e
  have hψ1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ ψ.source :=
    he.contMDiffOn.comp siteCoords.contDiff.contMDiff.contMDiffOn fun y hy => hy
  have hψ2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ.symm ψ.target :=
    siteCoords.symm.contDiff.contMDiff.comp_contMDiffOn he.contMDiffOn_symm
  have hψ : ψ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hψ1.mdifferentiableOn (by simp), hψ2.mdifferentiableOn (by simp)⟩
  obtain ⟨y, rfl⟩ := siteCoords.surjective p
  have hy : y ∈ ψ.source := hp
  have hev : f ∘ ψ =ᶠ[𝓝 y] fun z => -handleModel τ (siteCoords z) :=
    siteCoords.continuous.continuousAt.eventually hfp
  have hbij : ∀ z ∈ ψ.source, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ z) :=
    fun z hz => hψ.mfderiv_bijective hz
  have h0 := (isCriticalPoint_iff_of_param ψ.open_source hψ1 ψ.injOn hbij hf hy).1 hc
  rw [hev.fderiv_eq, (hasFDerivAt_model τ y).fderiv] at h0
  have h0' : ∀ l, ![y 0 * modelSlope τ (y 0), 2 * y 1, 2 * y 2] l = 0 := fun l => by
    simpa using DFunLike.congr_fun h0 (EuclideanSpace.single l 1)
  have hτy : |y 0| < τ := not_le.1 fun hle => by
    rw [handleModel_of_le hτ hle] at hp0
    nlinarith [norm_nonneg (siteCoords y).1]
  have hs : 0 < 1 - (y 0 / τ) ^ 2 := by
    rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hτ]
    exact (div_lt_one hτ).2 hτy
  have hm : modelSlope τ (y 0) ≠ 0 := by
    have := expNegInvGlue.pos_of_pos hs
    exact neg_ne_zero.2 (by positivity)
  obtain rfl : y = 0 := by
    ext l
    fin_cases l
    · simpa [hm] using h0' 0
    · simpa using h0' 1
    · simpa using h0' 2
  refine isNondegenerate_isLow_of_param ψ.open_source hψ1 ψ.injOn hbij hf hy hev ?_ ?_
    (fderiv_fderiv_model hτ) ⟨1, 2, by decide, two_pos, two_pos⟩
  · rw [(hasFDerivAt_model τ 0).fderiv, h0]
  · intro l
    fin_cases l <;> simp [hτ.ne']

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- In the radial direction of a meridian chart a function falls as it does along the ray. -/
private theorem differential_radial (he : IsMeridianChart h e) {p : ℂ × ℝ} (hp : p ∈ e.source)
    {a : M → ℝ} (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a (e p)) (hp1 : ‖p.1‖ = 1) {c : ℝ → ℝ}
    (hac : ∀ᶠ q in 𝓝 p, a (e q) = 1 - ‖q.1‖ ^ 2 - c q.2) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) a (e p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e p (p.1, (0 : ℝ))) = -2 := by
  have h1 := ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1 (ha.hasMFDerivAt.comp p h1)
  have h3 : HasDerivAt (fun s : ℝ => ((s • p.1, p.2) : ℂ × ℝ)) ((1 : ℝ) • p.1, 0) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).smul_const p.1).prodMk (hasDerivAt_const (1 : ℝ) p.2)
  have h4 := h2.comp_hasDerivAt_of_eq (1 : ℝ) h3 (by simp)
  have h5 : HasDerivAt (fun s : ℝ => 1 - ‖s • p.1‖ ^ 2 - c p.2) (-2) 1 := by
    have := ((((hasDerivAt_id' (1 : ℝ)).smul_const p.1).norm_sq).const_sub 1).sub_const (c p.2)
    simpa [hp1] using this
  have h6 := h4.unique (h5.congr_of_eventuallyEq ?_)
  · rwa [one_smul] at h6
  · have : Tendsto (fun s : ℝ => ((s • p.1, p.2) : ℂ × ℝ)) (𝓝 1) (𝓝 p) := by
      simpa using h3.continuousAt.tendsto
    exact this.eventually hac

/-- **A low height of a side cut along a meridian disc is one of the side.** -/
theorem IsLowHeight.exists_of_isHandleCut [CompactSpace M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (he : IsMeridianChart h e) (hcut : IsHandleCut h e τ h₁)
    (hex : ∀ᶠ p in 𝓝ˢ (slab τ), h₁ (e p) = handleModel τ p)
    (hk₁ : ∀ x, k x ≤ 0 → 0 < h₁ x) (hf : IsLowHeight k h₁ f) : ∃ f', IsLowHeight k h f' := by
  obtain ⟨F, hF, -, ε, hε, hFh⟩ := hf.exists_eq_neg hk hcut.contMDiff hk₁
  have hS : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hcut.slab_subset)).isClosed
  have hneg : ∀ x, h₁ x < ε → F =ᶠ[𝓝 x] -h₁ := fun x hx =>
    (hcut.contMDiff.continuous.continuousAt.eventually_lt_const hx).mono fun y hy => hFh y hy.le
  have hd : ∀ x, h₁ x < ε → ∀ v,
      differential (𝓡 3) 𝓘(ℝ, ℝ) F x v = -differential (𝓡 3) 𝓘(ℝ, ℝ) h₁ x v := fun x hx v => by
    rw [differential, (hneg x hx).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)), mfderiv_neg]
    rfl
  refine ⟨F, hF.contMDiff, hF.exists_inner, fun x hx => ?_, fun x hkx hhx hc => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, differential (𝓡 3) 𝓘(ℝ, ℝ) h x u ≠ 0 := by
      by_contra! hall
      exact hreg x hx (ContinuousLinearMap.ext hall)
    have hdh : ∀ {a : M → ℝ} {v}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) a x → a x = 0 →
        (∀ᶠ y in 𝓝 x, 0 < h y → 0 ≤ a y) → differential (𝓡 3) 𝓘(ℝ, ℝ) a x v < 0 →
          differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 := fun {a v} ha h0 hs hv => by
      have := differential_pos_of_neg (v := -v) ha (hh.mdifferentiable (by simp) x) h0 hx
        (hs.mono fun y hy h1 => not_lt.1 fun h2 => h1.not_ge (hy h2)) hu
        (by rw [map_neg]; exact neg_pos.2 hv)
      rw [map_neg] at this
      exact neg_pos.1 this
    by_cases hxS : x ∈ e '' slab τ
    · obtain ⟨p, hp, rfl⟩ := hxS
      have hps := hcut.slab_subset hp
      have hp1 : ‖p.1‖ = 1 := (he.eq_zero_iff p hps).1 hx
      have hexp : ∀ᶠ q in 𝓝 p, h₁ (e q) = handleModel τ q := hex.filter_mono (nhds_le_nhdsSet hp)
      have h1 := differential_radial he hps (hcut.contMDiff.mdifferentiable (by simp) (e p)) hp1
        (c := fun t => 2 * Real.exp 1 * expNegInvGlue (1 - (t / τ) ^ 2)) hexp
      have h2 : h₁ (e p) < ε := by
        rw [hexp.self_of_nhds]
        exact (handleModel_le τ p).trans_lt (by simpa [hp1])
      have hm := e.map_source hps
      have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 1 - ‖(e.symm y).1‖ ^ 2) (e p) :=
        ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)).contMDiff.contMDiffAt.comp
          (e p) (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hm))).mdifferentiableAt
            (n := ∞) (by simp)
      have h4 := differential_radial he hps h3 hp1 (c := 0) <| by
        filter_upwards [e.open_source.mem_nhds hps] with q hq
        simp [e.left_inv hq]
      refine ⟨_, hdh h3 (by simp [e.left_inv hps, hp1]) ?_ (h4.trans_lt (by norm_num)), ?_⟩
      · filter_upwards [e.open_target.mem_nhds hm] with y hy h5
        have := (he.pos_iff _ (e.map_target hy)).1 (by rwa [e.right_inv hy])
        nlinarith [norm_nonneg (e.symm y).1]
      · exact lt_of_lt_of_eq (by norm_num) ((hd _ h2 _).trans (congrArg Neg.neg h1)).symm
    · obtain ⟨v, hv, hFv⟩ := hF.exists_outer x ((hcut.eq_zero_iff x hxS).2 hx)
      refine ⟨v, hdh (hcut.contMDiff.mdifferentiable (by simp) x)
        ((hcut.eq_zero_iff x hxS).2 hx) ?_ hv, hFv⟩
      filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy h1
      exact ((hcut.pos_iff y hy).2 h1).le
  · rcases lt_trichotomy (h₁ x) 0 with h1 | h1 | h1
    · have hxS : x ∈ e '' slab τ := by
        by_contra hxS
        exact h1.not_gt ((hcut.pos_iff x hxS).2 hhx)
      obtain ⟨p, hp, rfl⟩ := hxS
      have hps := hcut.slab_subset hp
      have hexp : ∀ᶠ q in 𝓝 p, h₁ (e q) = handleModel τ q := hex.filter_mono (nhds_le_nhdsSet hp)
      refine isNondegenerate_isLow_of_eq_neg_handleModel he hcut.pos hF.contMDiff hps ?_
        ((he.pos_iff p hps).1 hhx) (hexp.self_of_nhds ▸ h1) hc
      filter_upwards [hexp, (e.continuousAt hps).eventually (hneg _ (h1.trans hε))] with q h2 h3
      rw [h3, Pi.neg_apply, h2]
    · refine (hcut.regular x h1 (ContinuousLinearMap.ext fun v => ?_)).elim
      have h2 : differential (𝓡 3) 𝓘(ℝ, ℝ) F x v = 0 := DFunLike.congr_fun hc.2 v
      exact neg_eq_zero.1 ((hd x (h1.trans_lt hε) v).symm.trans h2)
    · exact hF.isLow x hkx h1 hc

end FurtherProofs.ContactClass

end
