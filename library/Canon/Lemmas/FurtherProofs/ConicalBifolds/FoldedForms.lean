/-
Fields and forms of a seam on a bifold in normal coordinates.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldSymmetry
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LiftedField

/-!
# Fields and forms in coordinates of a bifold along a seam

A bifold is a quotient by sign changes in different coordinates along a seam.  These differ by maps
which lift, so they are conformal to first order on the normal spaces of the seam.

## Main results

* `FoamBifolds.IsFoldedAt.isFoldMap_id`: changes of coordinates lift.
* `FoamBifolds.IsFoldedAt.eventually_exists_inner`: forms which are standard in some coordinates are
  multiples of the standard form in all of them.
* `FoamBifolds.IsNormalFrame.isLiftedAt`: the radial field lifts.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} {z : SpaceTime}
  {E : SpaceTime → SpaceTime} {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ}
  {ψ ψ' : SpaceTime → SpaceTime} {m m' : ℝ → Fin 3 → Space}

/-- Coordinates in which a bifold is a quotient by sign changes differ by maps which lift. -/
theorem IsFoldedAt.isFoldMap_id (hA : IsFoldedAt A ψ m) (hA' : IsFoldedAt A ψ' m')
    (h0 : ψ 0 = ψ' 0) : IsFoldMap id ψ m ψ' m' := by
  obtain ⟨i, φ, hi, hφ, hc⟩ := hA
  obtain ⟨j, φ', hj, hφ', hc'⟩ := hA'
  obtain ⟨θ, hθ0, hθ, hθc⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hi hj (by
    rw [hc.self_of_nhds, hc'.self_of_nhds, seamChart_zero, seamChart_zero, h0])
  have h1 : hφ'.localInverse (φ' 0) = 0 := hφ'.localInverse_left_inv hφ'.localInverse_mem_target
  have h2 := hφ.comp (g := θ) _ _ hθ
  have h3 := hφ'.localInverse_isLocalDiffeomorphAt
  have h4 := hφ'.localInverse_eventuallyEq_right
  rw [← hθ0] at h1 h3 h4
  have h5 := h2.comp (g := hφ'.localInverse) _ _ h3
  refine ⟨hφ'.localInverse ∘ θ ∘ φ, h1, h5, ?_⟩
  have h6 := h5.contMDiffAt.continuousAt.tendsto
  rw [show (hφ'.localInverse ∘ θ ∘ φ) 0 = 0 from h1] at h6
  filter_upwards [hc, h6.eventually hc', h2.contMDiffAt.continuousAt.eventually h4,
    hφ.contMDiffAt.continuousAt.eventually hθc] with q h7 h8 h9 h10
  rw [← h8, id, ← h7, ← h10]
  exact congrArg (A.chart j) h9

/-- The quotient map of a seam is continuous. -/
theorem continuousAt_seamChart {s : ℝ} (hm : ∀ᶠ s in 𝓝 s,
    ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j) (v : Space) :
    ContinuousAt (seamChart id m) (s, v) := by
  obtain rfl | hv := eq_or_ne v 0
  · refine continuousAt_fst.prodMk ?_
    rw [ContinuousAt, fold_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 : Continuous fun q : SpaceTime => ‖q.2‖ ^ 2 := by fun_prop
    refine (h1.tendsto' (s, 0) 0 (by simp)).congr' ?_
    filter_upwards [(continuous_fst.tendsto (s, (0 : Space))).eventually hm] with q hq
    exact (norm_fold hq.2.1 hq.2.2 _).symm
  · exact (contDiffAt_seamChart hm.self_of_nhds hv).continuousAt

/-- Maps which lift to the quotients are conformal to first order at the points of the seam. -/
theorem exists_norm_fderiv_eq {f g : SpaceTime → SpaceTime}
    (hm : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j)
    (hm' : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m' s ∧ (∀ i, ‖m' s i‖ = 1) ∧
      ∀ i j, i ≠ j → m' s i ≠ m' s j)
    (hf : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ f q) (hg : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q) (hg0 : g 0 = 0)
    (h : ∀ᶠ q in 𝓝 0, seamChart id m' (g q) = f (seamChart id m q))
    (h0 : ∀ᶠ s : ℝ in 𝓝 0, (f (s, 0)).2 = 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ c : ℝ, ∀ v : Space, ‖(fderiv ℝ f (s, 0) (0, v)).2‖ = c * ‖v‖ := by
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have hgt : Tendsto (fun q => (g q).1) (𝓝 0) (𝓝 0) := by
    have h1 := (continuous_fst.tendsto (g 0)).comp hg.self_of_nhds.continuousAt.tendsto
    rwa [hg0] at h1
  filter_upwards [hm, hs.eventually (hgt.eventually hm'.eventually_nhds), hs.eventually hf,
    hs.eventually hg, hs.eventually h.eventually_nhds, h0] with s h1 h2 h3 h4 h5 h6
  have h7 : (g (s, 0)).2 = 0 := by
    have h8 := congrArg (fun q : SpaceTime => ‖q.2‖) h5.self_of_nhds
    have h9 : seamChart id m (s, 0) = (s, 0) := Prod.ext rfl (fold_zero _)
    simp only [h9, h6, norm_zero] at h8
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((norm_fold h2.self_of_nhds.2.1
      h2.self_of_nhds.2.2 _).symm.trans h8))
  refine exists_norm_eq_of_map_fold h1.2.1 h1.2.2 h2.self_of_nhds.2.1 h2.self_of_nhds.2.2
    (.snd ℝ ℝ Space ∘L fderiv ℝ f (s, 0) ∘L .inr ℝ ℝ Space)
    (.snd ℝ ℝ Space ∘L fderiv ℝ g (s, 0) ∘L .inr ℝ ℝ Space) fun v => ?_
  -- limits of small points
  have h8 : Tendsto (fun c : ℝ => (s, c⁻¹ • v)) atTop (𝓝 (s, 0)) := by
    simpa using (tendsto_const_nhds (x := s)).prodMk_nhds
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
  have h9 : Tendsto (fun c : ℝ => c • (g (s, c⁻¹ • v)).2) atTop
      (𝓝 (fderiv ℝ g (s, 0) (0, v)).2) := by
    refine ((continuous_snd.tendsto _).comp
      ((h4.differentiableAt (by simp)).hasFDerivAt.lim_real (0, v))).congr fun c => ?_
    simp [h7]
  have h10 : Tendsto (fun c : ℝ => (c ^ 2) • (f (s, (c ^ 2)⁻¹ • fold (m s) v)).2) atTop
      (𝓝 (fderiv ℝ f (s, 0) (0, fold (m s) v)).2) := by
    refine (((continuous_snd.tendsto _).comp ((h3.differentiableAt
      (by simp)).hasFDerivAt.lim_real (0, fold (m s) v))).comp
        (tendsto_pow_atTop two_ne_zero)).congr fun c => ?_
    simp [h6]
  have h11 := (continuousAt_seamChart h2 (fderiv ℝ g (s, 0) (0, v)).2).tendsto.comp
    (((continuous_fst.tendsto _).comp (h4.continuousAt.tendsto.comp h8)).prodMk_nhds h9)
  refine tendsto_nhds_unique h10 (((continuous_snd.tendsto _).comp h11).congr' ?_)
  filter_upwards [h8.eventually h5, eventually_gt_atTop 0] with c h12 hc
  have h13 : seamChart id m (s, c⁻¹ • v) = (s, (c ^ 2)⁻¹ • fold (m s) v) := by
    rw [← inv_pow, ← fold_smul (inv_nonneg.2 hc.le)]
    rfl
  rw [h13] at h12
  exact (fold_smul hc.le _).trans (congrArg (fun q : SpaceTime => c ^ 2 • q.2) h12)

/-- If a form is standard in some coordinates in which the bifold is a quotient by sign changes,
then it is a multiple of the standard one in all of them. -/
theorem IsFoldedAt.eventually_exists_inner (hA : IsFoldedAt A ψ m) (hψ : IsSeamFrame S Z ψ m)
    (hA' : IsFoldedAt A ψ' m') (hψ' : IsNormalFrame S Z E G ψ' m')
    (h : IsRadialData S Z E G (ψ 0)) (h0 : ψ 0 = ψ' 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c : ℝ, 0 < c ∧ ∀ v w : Space,
      G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = c * ⟪v, w⟫ := by
  obtain ⟨k, hk, hk0⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  obtain ⟨k', hk', hk''⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ'.isLocalDiffeomorphAt
  obtain ⟨g, hg0, hg, hgc⟩ := hA.isFoldMap_id hA' h0
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have hψt : Tendsto ψ (𝓝 0) (𝓝 (ψ' 0)) := h0 ▸ hk.self_of_nhds.1.continuousAt
  let f : SpaceTime → SpaceTime := k' ∘ ψ
  have hft : Tendsto f (𝓝 0) (𝓝 0) := by
    have h1 := hk'.self_of_nhds.2.1.continuousAt.tendsto.comp hψt
    rwa [hk'.self_of_nhds.2.2.1] at h1
  have hfψ : ∀ᶠ q in 𝓝 0, ψ' (f q) = ψ q := hψt.eventually hk''
  have hf : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ f q := by
    filter_upwards [hk, hft.eventually hk', hfψ] with q h1 h2 h3
    exact (h3 ▸ h2.2.1).comp q h1.1
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    have h1 := hg.contMDiffAt.continuousAt.tendsto
    rwa [hg0] at h1
  have hgd : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ g q :=
    (exists_inverse_of_isLocalDiffeomorphAt hg).choose_spec.1.mono fun q hq => hq.1
  have hfg : ∀ᶠ q in 𝓝 0, seamChart id m' (g q) = f (seamChart id m q) := by
    filter_upwards [hgc, (hgt.eventually ((tendsto_seamChart hψ'.directions).eventually hk'))]
      with q h1 h2
    exact h2.2.2.1.symm.trans (congrArg k' h1)
  have hf0 : ∀ᶠ s : ℝ in 𝓝 0, ψ (s, 0) ∈ Z ∧ (f (s, 0)).2 = 0 := by
    filter_upwards [hs.eventually hψ.mem_iff, hs.eventually (hft.eventually hψ'.mem_iff),
      hs.eventually hfψ] with s h1 h2 h3
    have h4 := h1.2.2 rfl
    exact ⟨h4, h2.2.1 (h3.symm ▸ h4)⟩
  have hσ : Tendsto (fun s : ℝ => (f (s, 0)).1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.tendsto (0 : SpaceTime)).comp (hft.comp hs)
  filter_upwards [exists_norm_fderiv_eq hψ.directions hψ'.directions hf hgd hg0 hfg
    (hf0.mono fun s hs => hs.2), hf0, hs.eventually hk, hs.eventually hψ.mem_iff.eventually_nhds,
    hs.eventually hf, hs.eventually hfψ.eventually_nhds, hσ.eventually hψ'.inner,
    hs.eventually (hft.eventually hk'), hs.eventually
      (hft.eventually hψ'.mem_iff.eventually_nhds), hs.eventually
      (hk.self_of_nhds.1.continuousAt.eventually (h.eventually.and hk0.eventually_nhds))]
    with s ⟨c, hc⟩ ⟨h1, h2⟩ h3 h4 h5 h6 h7 h8 h9 ⟨h10, h11⟩
  let L : Space →L[ℝ] Space := .snd ℝ ℝ Space ∘L fderiv ℝ f (s, 0) ∘L .inr ℝ ℝ Space
  have hx : f (s, 0) = ((f (s, 0)).1, 0) := Prod.ext rfl h2
  have h12 (v : Space) : ∃ t, IsTangentAt Z (ψ (s, 0)) t ∧
      fderiv ℝ ψ (s, 0) (0, v) = t + fderiv ℝ ψ' ((f (s, 0)).1, 0) (0, L v) := by
    refine ⟨fderiv ℝ ψ' (f (s, 0)) ((fderiv ℝ f (s, 0) (0, v)).1, 0), ?_, ?_⟩
    · have h13 := ((isTangentAt_line_iff h2).2 rfl).map (S' := Z)
        (v := ((fderiv ℝ f (s, 0) (0, v)).1, 0)) h8.1 (h9.mono fun x hx => hx.2.2)
      rwa [h6.self_of_nhds] at h13
    · have h13 := ((h8.1.differentiableAt (by simp)).hasFDerivAt.comp (s, (0 : Space))
        (h5.differentiableAt (by simp)).hasFDerivAt).unique
          ((h3.1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq h6)
      rw [← h13, ← hx, ← map_add, ContinuousLinearMap.comp_apply]
      congr 1
      exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hL (v w : Space) : ⟪L v, L w⟫ = c ^ 2 * ⟪v, w⟫ := by
    have h13 (v : Space) : ‖L v‖ = c * ‖v‖ := hc v
    have h14 := norm_add_sq_real (L v) (L w)
    have h15 := norm_add_sq_real v w
    rw [← map_add, h13, h13, h13] at h14
    linear_combination (h14 - c ^ 2 * h15) / (-2)
  have hG (v w : Space) :
      G (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) (fderiv ℝ ψ (s, 0) (0, w)) = c ^ 2 * ⟪v, w⟫ := by
    obtain ⟨t, ht, hv⟩ := h12 v
    obtain ⟨t', ht', hw⟩ := h12 w
    have h13 (w : SpaceTime) : G (ψ (s, 0)) w t' = 0 := by
      rw [(h10.inner.self_of_nhds h1).1, h10.apply_eq_zero h1 ht']
    have h14 (w : SpaceTime) : G (ψ (s, 0)) t w = 0 := h10.apply_eq_zero h1 ht
    have h15 := h7 (L v) (L w)
    rw [← hx, h6.self_of_nhds, hL, hx] at h15
    simp [hv, hw, h13, h14, h15]
  refine ⟨c ^ 2, lt_of_le_of_ne (sq_nonneg c) fun h13 => ?_, hG⟩
  let x : Space := EuclideanSpace.single 0 1
  have h14 := ((h10.inner.self_of_nhds h1).2 (fderiv ℝ ψ (s, 0) (0, x))).2.1
    (by rw [hG, ← h13, zero_mul])
  have h15 : Tendsto k (𝓝 (ψ (s, 0))) (𝓝 (s, 0)) := by
    have h16 := h3.2.1.continuousAt.tendsto
    rwa [h3.2.2.1] at h16
  have h16 := h14.map (S' := {q : SpaceTime | q.2 = 0}) h3.2.1 (by
    filter_upwards [h11, h15.eventually h4] with p h16 h17 h18
    exact h17.2.1 (h16.symm ▸ h18))
  rw [h3.2.2.1, h3.2.2.2, isTangentAt_line_iff rfl] at h16
  simpa [x] using congrArg (fun v : Space => v 0) h16

/-- Fields which lift to a bifold lift to each chart. -/
theorem IsLiftedAt.exists_field (hE : IsLiftedAt A E z) {i : A.Index} {x : Coord 4}
    (hx : x ∈ A.domain i) (hxz : A.chart i x = z) : ∃ F : Coord 4 → Coord 4,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y ∧
        (IsFree (A.axes i) y → fderiv ℝ (A.chart i) y (F y) = E (A.chart i y)) := by
  obtain ⟨j, F, x', hx', hxz', hF⟩ := hE
  obtain ⟨θ, rfl, hθ, hθc⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hx hx' (hxz.trans hxz'.symm)
  obtain ⟨κ, hκ, hκ'⟩ := exists_inverse_of_isLocalDiffeomorphAt hθ
  have ht := hθ.contMDiffAt.continuousAt.tendsto
  refine ⟨fun y => fderiv ℝ κ (θ y) (F (θ y)), ?_⟩
  filter_upwards [hκ, ht.eventually hκ'.eventually_nhds, ht.eventually hF, hθc.eventually_nhds,
    (A.isOpen_domain i).mem_nhds hx, ht.eventually ((A.isOpen_domain j).mem_nhds hx')]
    with y h1 h2 h3 h4 h5 h6
  refine ⟨((h1.2.1.fderiv_right (by simp)).comp y h1.1).clm_apply (h3.1.comp y h1.1), fun hy => ?_⟩
  have h7 : IsFree (A.axes j) (θ y) := by
    rw [← not_not (a := IsFree (A.axes j) _), ← A.chart_mem_iff j _ h6, h4.self_of_nhds,
      A.chart_mem_iff i _ h5, not_not]
    exact hy
  have h8 := ((A.contMDiffAt_chart j _ h6 h7).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h9 := (h8.comp y (h1.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
    (h4.mono fun _ h => h.symm)
  have h10 := fderiv_fderiv_of_eventually_eq (k := θ) (h1.2.1.differentiableAt (by simp))
    (by rw [h1.2.2.1]; exact h1.1.differentiableAt (by simp)) h2 (F (θ y))
  rw [h1.2.2.1] at h10
  rw [h9.fderiv, ContinuousLinearMap.comp_apply, h10, h3.2 h7, h4.self_of_nhds]

/-- The radial field of coordinates in which a bifold is a quotient by sign changes lifts. -/
theorem IsNormalFrame.isLiftedAt (h : IsNormalFrame S Z E G ψ m) (hA : IsFoldedAt A ψ m) :
    IsLiftedAt A E (ψ 0) := by
  obtain ⟨i, φ, hi, hφ, hc⟩ := hA
  obtain ⟨κ, hκ, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ
  refine ⟨i, fun y => fderiv ℝ φ (κ y) (0, (2 : ℝ)⁻¹ • (κ y).2), φ 0, hi,
    hc.self_of_nhds.trans seamChart_zero, ?_⟩
  rw [← hφ.map_nhds_eq', eventually_map]
  have hq := tendsto_seamChart h.directions
  have hk := (exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt).choose_spec.1
  filter_upwards [hκ, hc.eventually_nhds, hφ.contMDiffAt.continuousAt.eventually
    ((A.isOpen_domain i).mem_nhds hi), (continuous_fst.tendsto (0 : SpaceTime)).eventually
      h.directions, hq.eventually h.mem_iff, hq.eventually h.radial, hq.eventually hk]
    with q h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, fun h8 => ?_⟩
  · have h8 : ContDiffAt ℝ ∞ φ (κ (φ q)) := h1.2.2.1.symm ▸ h1.1
    exact ((h8.fderiv_right (by simp)).comp (φ q) h1.2.1).clm_apply
      (contDiffAt_const.prodMk (h1.2.1.snd.const_smul _))
  · have h9 : q.2 ≠ 0 := fun h9 => by
      refine (A.chart_mem_iff i _ h3).not.2 (not_not.2 h8) ?_
      rw [h2.self_of_nhds]
      refine h5.1.2 ⟨0, 0, le_rfl, ?_⟩
      exact (congrArg (fold _) h9).trans (by rw [fold_zero, zero_smul])
    have h10 := ((A.contMDiffAt_chart i _ h3 h8).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h11 := ((contDiffAt_seamChart h4 h9).differentiableAt (by simp)).hasFDerivAt
    have h12 := (HasFDerivAt.comp (g := ψ) q (h7.1.differentiableAt (by simp)).hasFDerivAt
      h11).unique ((h10.comp q (h1.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (h2.mono fun _ h => h.symm))
    have h13 : fderiv ℝ (seamChart id m) q (0, (2 : ℝ)⁻¹ • q.2) = (0, fold (m q.1) q.2) := by
      have h14 := congrArg ((2 : ℝ)⁻¹ • ·) (fderiv_seamChart_radial h4 h9)
      simpa [← map_smul, smul_smul] using h14
    rw [h1.2.2.1]
    refine (DFunLike.congr_fun h12 (0, (2 : ℝ)⁻¹ • q.2)).symm.trans ?_
    rw [ContinuousLinearMap.comp_apply, h13, h2.self_of_nhds]
    exact h6.symm

end FoamBifolds
