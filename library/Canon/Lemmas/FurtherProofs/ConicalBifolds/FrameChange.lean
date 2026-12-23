/-
Coordinates in which radial data of a seam are standard differ by maps which lift.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldSymmetry
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamLift

/-!
# Changes of standard coordinates along a seam

Two systems of coordinates in which the radial data of a seam are standard differ by isometries of
the normal spaces.  These permute the three rays, so they lift to the quotients of the normal spaces
by even sign changes.

## Main results

* `FoamBifolds.IsNormalFrame.exists_isometry`: the coordinates differ by isometries.
* `FoamBifolds.IsNormalFrame.isFoldMap_id`: the identity lifts to the quotients.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ ψ' : SpaceTime → SpaceTime}
  {m m' : ℝ → Fin 3 → Space}

/-- Coordinates in which radial data are standard differ by isometries of the normal spaces. -/
theorem IsNormalFrame.exists_isometry (h : IsNormalFrame S Z E G ψ m)
    (h' : IsNormalFrame S Z E G ψ' m') (h0 : ψ 0 = ψ' 0) :
    ∃ (σ : ℝ → ℝ) (L : ℝ → Space →L[ℝ] Space), σ 0 = 0 ∧ deriv σ 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ σ s ∧ ContDiffAt ℝ ∞ L s ∧ ∀ v, ‖L s v‖ = ‖v‖) ∧
        ∀ᶠ q in 𝓝 0, ψ' (σ q.1, L q.1 q.2) = ψ q := by
  obtain ⟨l, hl, -⟩ := exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  obtain ⟨l', hl', hl0⟩ := exists_inverse_of_isLocalDiffeomorphAt h'.isLocalDiffeomorphAt
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  let k (q : SpaceTime) : SpaceTime := l' (ψ q)
  have hψ := hl.self_of_nhds.1.continuousAt.tendsto
  have hk0 : k 0 = 0 := (congrArg l' h0).trans hl'.self_of_nhds.2.2.1
  have hkt : Tendsto k (𝓝 0) (𝓝 0) := by
    have h1 := hl'.self_of_nhds.2.1.continuousAt.tendsto
    rw [hl'.self_of_nhds.2.2.1, ← h0] at h1
    exact h1.comp hψ
  -- the change of coordinates
  have hk : ∀ᶠ q in 𝓝 0, ψ' (k q) = ψ q := hψ.eventually (h0 ▸ hl0)
  have hkd : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ k q ∧
      ∀ v, fderiv ℝ ψ' (k q) (fderiv ℝ k q v) = fderiv ℝ ψ q v := by
    filter_upwards [hl, hkt.eventually hl', hk.eventually_nhds] with q h1 h2 h3
    have h4 : ContDiffAt ℝ ∞ k q := (h3.self_of_nhds ▸ h2.2.1).comp q h1.1
    refine ⟨h4, fun v => ?_⟩
    have h5 := (h2.1.differentiableAt (by simp)).hasFDerivAt.comp q
      (h4.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (h5.unique
      ((h1.1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq h3)) v
  have hkr : ∀ᶠ q in 𝓝 0, fderiv ℝ k q (0, q.2) = (0, (k q).2) := by
    filter_upwards [hkt.eventually hl', hk, hkd, h.radial, hkt.eventually h'.radial]
      with q h1 h2 h3 h4 h5
    rw [← h1.2.2.2 (fderiv ℝ k q (0, q.2)), h3.2, ← h4, ← h2, h5, h1.2.2.2]
  have hkL := eventually_eq_of_radial (g := k) (p := 0) (by
    filter_upwards [hkd, hkr] with q h1 h2 using ⟨h1.1, h2⟩)
  let σ (s : ℝ) : ℝ := (k (s, 0)).1
  let L (s : ℝ) : Space →L[ℝ] Space :=
    .snd ℝ ℝ Space ∘L fderiv ℝ k (s, 0) ∘L .inr ℝ ℝ Space
  have hkL : ∀ᶠ q in 𝓝 0, k q = (σ q.1, L q.1 q.2) := hkL
  have hσ : ∀ᶠ s in 𝓝 0, k (s, 0) = (σ s, 0) := by
    filter_upwards [hs.eventually hkL] with s h1
    rw [h1, map_zero]
  have hσd : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ σ s := by
    filter_upwards [hs.eventually hkd] with s h1
    exact (h1.1.comp s (contDiffAt_id.prodMk contDiffAt_const)).fst
  refine ⟨σ, L, congrArg Prod.fst hk0, fun h1 => ?_, ?_, ?_⟩
  · -- the change of coordinates is regular along the seam
    have h2 := (hkd.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : Space)))
    have h3 := h2.unique (((hσd.self_of_nhds.differentiableAt (by simp)).hasDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) (0 : Space))).congr_of_eventuallyEq hσ)
    have h4 := hkd.self_of_nhds.2 (1, 0)
    have h5 := hl.self_of_nhds.2.2.2 (1, 0)
    rw [← h4, show fderiv ℝ k 0 (1, 0) = _ from h3, h1, ← Prod.zero_eq_mk, map_zero, map_zero] at h5
    exact zero_ne_one (congrArg Prod.fst h5)
  · have hσt : Tendsto σ (𝓝 0) (𝓝 0) := (continuous_fst.tendsto _).comp (hkt.comp hs)
    filter_upwards [hσd, hs.eventually hkd, hσ, hs.eventually hkL.eventually_nhds, h.inner,
      hσt.eventually h'.inner, hs.eventually hk] with s h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, ?_, fun v => ?_⟩
    · exact contDiffAt_const.clm_comp (((h2.1.fderiv_right (by simp)).comp s
        (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const)
    · have h8 := (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp (s, (0 : Space))
        (h2.1.differentiableAt (by simp)).hasFDerivAt
      have h9 : HasFDerivAt (σ ∘ Prod.fst) _ (s, (0 : Space)) :=
        (h1.differentiableAt (by simp)).hasFDerivAt.comp _ hasFDerivAt_fst
      have h10 : Prod.fst ∘ k =ᶠ[𝓝 (s, 0)] σ ∘ Prod.fst := by
        filter_upwards [h4] with q hq
        rw [Function.comp_apply, hq, Function.comp_apply]
      have h11 := DFunLike.congr_fun (h8.unique (h9.congr_of_eventuallyEq h10)) (0, v)
      have h12 : fderiv ℝ k (s, 0) (0, v) = (0, L s v) := Prod.ext (h11.trans (by simp)) rfl
      have h13 := h6 (L s v) (L s v)
      rw [← h3, h7, ← h12, h2.2, h5, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h13
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h13).symm
  · filter_upwards [hk, hkL] with q h1 h2
    rw [← h2, h1]

/-- Minus one is no even sign change of three axes. -/
theorem fold_neg_ne {d : Fin 3 → Space} (hd : ∀ i, ‖d i‖ = 1) (hne : ∀ i j, i ≠ j → d i ≠ d j)
    {v : Space} (hv : ∀ k, v k ≠ 0) : fold d (-v) ≠ fold d v := fun h => by
  obtain ⟨s, ⟨-, hs⟩, h1⟩ := (fold_eq_iff hd hne _ _).1 h
  have h2 (k : Fin 3) : s k = -1 := by
    refine (Int.units_eq_one_or (s k)).resolve_left fun h3 => hv k ?_
    have h4 := congrFun (congrArg WithLp.ofLp h1) k
    simp only [signAct, h3, Units.val_one, Int.cast_one, one_mul, PiLp.neg_apply] at h4
    linarith
  simp only [h2] at hs
  exact absurd hs (by decide)

/-- **Coordinates in which radial data are standard differ by a map which lifts** to the
quotients. -/
theorem IsNormalFrame.isFoldMap_id (h : IsNormalFrame S Z E G ψ m)
    (h' : IsNormalFrame S Z E G ψ' m') (h0 : ψ 0 = ψ' 0) : IsFoldMap id ψ m ψ' m' := by
  obtain ⟨σ, L, hσ0, hσ1, hL, hψ⟩ := h.exists_isometry h' h0
  have hLc := hL.self_of_nhds.2.1.continuousAt
  have hσ : Tendsto σ (𝓝 0) (𝓝 0) := by
    have h1 := hL.self_of_nhds.1.continuousAt.tendsto
    rwa [hσ0] at h1
  have hm := h.directions.self_of_nhds
  have hm' := h'.directions.self_of_nhds
  have hLt {α : Type} {l : Filter α} {f : α → ℝ} {g : α → Space} {x : Space}
      (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 x)) :
      Tendsto (fun a => L (f a) (g a)) l (𝓝 (L 0 x)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (L 0, x)).comp
      ((hLc.tendsto.comp hf).prodMk_nhds hg)
  -- the isometries permute the rays
  have h1 : ∀ᶠ s in 𝓝 0, ∀ i, ∃ j, L s (m s i) = m' (σ s) j := by
    have h0 : Tendsto Prod.fst (𝓝 (0 : SpaceTime)) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
    have h1 : Tendsto (fun q : SpaceTime => ((σ q.1, L q.1 q.2) : SpaceTime)) (𝓝 0) (𝓝 0) := by
      have h2 := hLt h0 (continuous_snd.tendsto (0 : SpaceTime))
      rw [Prod.snd_zero, map_zero] at h2
      exact (hσ.comp h0).prodMk_nhds h2
    have h2 : ∀ᶠ q : SpaceTime in 𝓝 0, q.2 ∈ rays (m q.1) → L q.1 q.2 ∈ rays (m' (σ q.1)) := by
      filter_upwards [h.mem_iff, h1.eventually h'.mem_iff, hψ] with q h3 h4 h5 h6
      exact h4.1.1 (h5.symm ▸ h3.1.2 h6)
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    filter_upwards [Metric.ball_mem_nhds 0 hε, h.directions, hσ.eventually h'.directions, hL]
      with s h4 h5 h6 h7 i
    obtain ⟨j, c, hc, h8⟩ := h3 (s, (ε / 2) • m s i) (by
      simpa [Prod.norm_def, norm_smul, h5.2.1, abs_of_pos hε, hε] using h4)
      ⟨i, ε / 2, by positivity, rfl⟩
    have h9 := congrArg norm h8
    rw [h7.2.2, norm_smul, norm_smul, h5.2.1, h6.2.1, mul_one, mul_one, Real.norm_of_nonneg hc,
      Real.norm_of_nonneg (by positivity)] at h9
    rw [← h9, map_smul] at h8
    exact ⟨j, smul_right_injective _ (by positivity) h8⟩
  have h2 : ∃ π : Equiv.Perm (Fin 3), ∀ᶠ s in 𝓝 0, ∀ i, L s (m s i) = m' (σ s) (π i) := by
    choose π hπ using h1.self_of_nhds
    rw [hσ0] at hπ
    have hi : Function.Injective π := fun i j hij => by
      by_contra h3
      have h4 := hL.self_of_nhds.2.2 (m 0 i - m 0 j)
      rw [map_sub, hπ, hπ, hij, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h4
      exact hm.2.2 i j h3 h4
    refine ⟨.ofBijective π (Finite.injective_iff_bijective.1 hi), ?_⟩
    have h3 (i j : Fin 3) : ∀ᶠ s in 𝓝 0, j ≠ π i → L s (m s i) ≠ m' (σ s) j := by
      by_cases hij : j = π i
      · exact .of_forall fun s h4 => (h4 hij).elim
      have h4 : Tendsto (fun s => L s (m s i) - m' (σ s) j) (𝓝 0) (𝓝 (L 0 (m 0 i) - m' 0 j)) :=
        (hLt tendsto_id (hm.1.continuousAt.tendsto.apply_nhds i)).sub
          ((hm'.1.continuousAt.tendsto.comp hσ).apply_nhds j)
      filter_upwards [h4.eventually_ne (sub_ne_zero.2 (hπ i ▸ hm'.2.2 _ _ (Ne.symm hij)))]
        with s h5 _ using sub_ne_zero.1 h5
    filter_upwards [h1, eventually_all.2 fun i => eventually_all.2 (h3 i)] with s h4 h5 i
    obtain ⟨j, hj⟩ := h4 i
    by_cases h6 : j = π i
    · rw [hj, h6, Equiv.ofBijective_apply]
    · exact (h5 i j h6 hj).elim
  obtain ⟨π, h2⟩ := h2
  have h3 : ∃ Λ : Space ≃ₗᵢ[ℝ] Space,
      ∀ᶠ s in 𝓝 0, ∀ v, L s (fold (m s) v) = fold (m' (σ s)) (Λ v) := by
    obtain ⟨Λ, hΛ⟩ := exists_map_fold π
    have h3 : ∀ᶠ s in 𝓝 0, (∀ v, L s (fold (m s) v) = fold (m' (σ s)) (Λ v)) ∨
        ∀ v, L s (fold (m s) v) = fold (m' (σ s)) (-Λ v) := by
      filter_upwards [h2, h.directions, hL] with s h4 h5 h6
      let l : Space →ₗᵢ[ℝ] Space := ⟨L s, h6.2.2⟩
      exact hΛ (m s) (m' (σ s)) (l.toLinearIsometryEquiv rfl) h5.2.1 h5.2.2 h4
    -- the sign does not change
    let u : Space := WithLp.toLp 2 fun _ => 1
    have hu : u ≠ 0 := fun h4 => one_ne_zero (congrFun (congrArg WithLp.ofLp h4) 0)
    have h4 (w : Space) (hw : w ≠ 0) (h5 : L 0 (fold (m 0) (Λ.symm u)) ≠ fold (m' 0) w) :
        ∀ᶠ s in 𝓝 0, L s (fold (m s) (Λ.symm u)) ≠ fold (m' (σ s)) w := by
      have h6 := (contDiffAt_fold hm.2.1 hm.2.2 (by simpa using hu)).continuousAt.tendsto.comp
        (hm.1.continuousAt.tendsto.prodMk_nhds (tendsto_const_nhds (x := Λ.symm u)))
      have h7 := (contDiffAt_fold hm'.2.1 hm'.2.2 hw).continuousAt.tendsto.comp
        ((hm'.1.continuousAt.tendsto.comp hσ).prodMk_nhds (tendsto_const_nhds (x := w)))
      filter_upwards [((hLt tendsto_id h6).sub h7).eventually_ne (sub_ne_zero.2 h5)]
        with s h8 using sub_ne_zero.1 h8
    by_cases h5 : L 0 (fold (m 0) (Λ.symm u)) = fold (m' 0) u
    · refine ⟨Λ, ?_⟩
      filter_upwards [h3, h4 (-u) (neg_ne_zero.2 hu) (h5 ▸
        (fold_neg_ne hm'.2.1 hm'.2.2 fun _ => one_ne_zero).symm)] with s h6 h7
      exact h6.resolve_right fun h8 => h7 (by rw [h8, Λ.apply_symm_apply])
    · refine ⟨Λ.trans (.neg ℝ), ?_⟩
      filter_upwards [h3, h4 u hu h5] with s h6 h7
      exact h6.resolve_left fun h8 => h7 (by rw [h8, Λ.apply_symm_apply])
  obtain ⟨Λ, h3⟩ := h3
  refine ⟨fun q => (σ q.1, Λ q.2), by simp [hσ0], ?_, ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (f' := (fderiv ℝ σ 0).prodMap (Λ : Space →L[ℝ] Space)) ?_ (HasFDerivAt.prodMap (0 : SpaceTime)
        (hL.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
          (Λ : Space →L[ℝ] Space).hasFDerivAt) (.prodMap ?_ Λ.bijective)
    · filter_upwards [(continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually hL] with q hq
      exact (hq.1.comp q contDiffAt_fst).prodMk (Λ.contDiff.contDiffAt.comp q contDiffAt_snd)
    · have h4 : ⇑(fderiv ℝ σ 0) = (· * deriv σ 0) := funext fun _ => fderiv_eq_smul_deriv _
      exact (h4 ▸ mulRight_bijective₀ _ hσ1 : Function.Bijective (fderiv ℝ σ 0))
  · filter_upwards [(continuous_fst.tendsto' (0 : SpaceTime) 0 rfl).eventually h3,
      (tendsto_seamChart h.directions).eventually hψ] with q h4 h5
    rw [seamChart, ← h4]
    exact h5

end FoamBifolds
