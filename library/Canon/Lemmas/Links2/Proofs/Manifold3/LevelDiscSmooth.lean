/-
Discs cut out of a side by a transverse function are smoothly embedded closed discs.
-/
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Lemmas.Links2.Proofs.Manifold3.SlideFlow
import Canon.Lemmas.Links2.Proofs.Manifold3.TransverseDisc

/-!
# Level discs are smooth discs

A level disc is a topologically embedded disc that a function cuts out of the side `0 ≤ H`,
transversally to the zeros of `H`.  The part of it above a small height is the unit disc in
coordinates, and a flow that keeps to the disc carries this part onto the whole.

## Main results

* `Published2.Links.Manifold3.exists_levelDisc_parametrisation`
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- A smooth change of heights that lowers `ε` to zero and keeps those above `2 * ε`. -/
theorem exists_lowering {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ k.symm ∧ StrictMono k ∧ k ε = 0 ∧
      (∀ s, 2 * ε ≤ s → k s = s) ∧ (∀ s, |k s - s| ≤ ε) ∧ ∀ s, deriv k s ≠ 0 := by
  set g : ℝ → ℝ := fun s => ε * Real.smoothTransition ((s - ε) / ε)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε))
  have hgm : Monotone g := fun s t hst => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)) hε.le
  have hg0 : ∀ s, 0 ≤ g s := fun s => mul_nonneg hε.le (Real.smoothTransition.nonneg _)
  have hg1 : ∀ s, g s ≤ ε := fun s => mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one _)
  set f : ℝ → ℝ := fun s => s + g s - ε
  have hf : ContDiff ℝ ∞ f := (contDiff_id.add hg).sub contDiff_const
  have hfm : StrictMono f := fun s t hst => by
    have := hgm hst.le
    simp only [f]
    linarith
  have hle : ∀ s, f s ≤ s := fun s => by
    simp only [f]
    linarith [hg1 s]
  have hge : ∀ s, s - ε ≤ f s := fun s => by
    simp only [f]
    linarith [hg0 s]
  have hfs : Surjective f := hf.continuous.surjective
    (tendsto_atTop_mono hge (tendsto_atTop_add_const_right _ _ tendsto_id))
    (tendsto_atBot_mono hle tendsto_id)
  set k : ℝ ≃ₜ ℝ := (hfm.orderIsoOfSurjective f hfs).toHomeomorph
  have hk : ∀ s, k s = f s := fun s => rfl
  have hd : ∀ s, HasDerivAt k (1 + deriv g s) s := fun s =>
    ((hasDerivAt_id s).add (hg.differentiable (by simp) s).hasDerivAt).sub_const ε
  have hpos : ∀ s, 1 + deriv g s ≠ 0 := fun s => by
    have : 0 ≤ deriv g s := hgm.deriv_nonneg
    positivity
  refine ⟨k, hf, k.contDiff_symm_deriv hpos hd hf, hfm, ?_, fun s hs => ?_, fun s => ?_,
    fun s => (hd s).deriv ▸ hpos s⟩
  · simp [hk, f, g]
  · have : 1 ≤ (s - ε) / ε := by
      rw [le_div_iff₀ hε]
      linarith
    simp [hk, f, g, Real.smoothTransition.one_of_one_le this]
  · rw [hk, abs_le]
    constructor <;> simp only [f] <;> linarith [hg0 s, hg1 s]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] {H h : N → ℝ} {U : Set N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Two functions have an onto differential together where one is regular and the other one is
regular along its zeros. -/
theorem surjective_mfderiv_pair {f g : N → ℝ} {y : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y)
    (hfg : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y v = (0 : ℝ) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v ≠ (0 : ℝ)) (hg0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) y) := by
  have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) y _ :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  rw [hd.mfderiv]
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y
  obtain ⟨v, hv0 : B v = 0, hv : A v ≠ 0⟩ := hfg
  obtain ⟨w, hw⟩ : ∃ w, B w ≠ 0 := by
    by_contra! hall
    exact hg0 (ContinuousLinearMap.ext hall)
  rintro ⟨a, b⟩
  refine ⟨((a - b / B w * A w) / A v) • v + (b / B w) • w, Prod.ext ?_ ?_⟩
  · show A (((a - b / B w * A w) / A v) • v + (b / B w) • w) = a
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hv]
    ring
  · show B (((a - b / B w * A w) / A v) • v + (b / B w) • w) = b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv0, div_mul_cancel₀ _ hw]
    ring

/-- A level disc is the image of a smoothly embedded closed disc whose boundary circle goes to the
zeros of the function and along which the function has a nonzero derivative there. -/
theorem exists_levelDisc_parametrisation (D : WaldhausenSphere.LevelDisc H h U)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ (f : ℂ → N) (O : Set ℂ), IsOpen O ∧ closedBall 0 1 ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f O ∧ InjOn f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) ∧
      f '' closedBall 0 1 = D.toFun '' closedBall 0 1 ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, H (f z) = 0 ↔ ‖z‖ = 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ (H ∘ f) z ≠ 0 := by
  set R := D.toFun '' closedBall 0 1
  have hR : IsCompact R := (isCompact_closedBall _ _).image_of_continuousOn D.continuousOn
  have hRmem : ∀ {y}, y ∈ R ↔ y ∈ D.domain ∧ D.cut y = 0 ∧ 0 ≤ H y := fun {y} =>
    Set.ext_iff.1 D.image_eq y
  -- a flow along the disc that changes the heights near the boundary circle
  have hC : IsCompact (R ∩ {y | H y = 0}) :=
    hR.inter_right (isClosed_eq hH.continuous continuous_const)
  obtain ⟨Φ, V, η, hη, hΦ, hΦ0, hadd, hV, hCV, hmove⟩ :=
    exists_slideFlow (G := fun y => (D.cut y, H y)) D.isOpen_domain
      (D.contMDiffOn.prodMk_space hH.contMDiffOn) hC (fun y hy => (hRmem.1 hy.1).1)
      (fun y hy => surjective_mfderiv_pair ((D.contMDiffOn.contMDiffAt (D.isOpen_domain.mem_nhds
        (hRmem.1 hy.1).1)).mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))
        (D.mfderiv_pair y hy.1 hy.2) (hreg y hy.2)) ((0 : ℝ), (1 : ℝ))
  obtain ⟨ε₁, hε₁, hlow⟩ : ∃ ε₁ > (0 : ℝ), ∀ y ∈ R, H y < ε₁ → y ∈ V := by
    obtain ⟨b, hb, hle⟩ := (hR.diff hV).exists_forall_le' hH.continuous.continuousOn (a := 0)
      fun y hy => (hRmem.1 hy.1).2.2.lt_of_ne fun h0 => hy.2 (hCV ⟨hy.1, h0.symm⟩)
    exact ⟨b, hb, fun y hy hlt => by_contra fun hn => (hle y ⟨hy, hn⟩).not_gt hlt⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := D.exists_chart hH hreg
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₀ (lt_min (half_pos hε₁) hη))
  obtain ⟨hεε₀, hεε₁, hεη⟩ : ε < ε₀ ∧ ε < ε₁ / 2 ∧ ε < η := by simpa using hεlt
  obtain ⟨j, e, hj, hji, himage, hjeq, hjd, hej, hes, hes'⟩ := hchart ε hε hεε₀
  obtain ⟨k, hk, hk', hkm, hkε, hk2, hkle, hkd⟩ := exists_lowering hε
  -- the disc above the height `ε` is moved onto the whole disc
  set Ψ : N → N := fun x => Φ (k (H x) - H x) x
  set Ψ' : N → N := fun x => Φ (k.symm (H x) - H x) x
  have hΨ : ContMDiff (𝓡 3) (𝓡 3) ∞ Ψ :=
    hΦ.comp (((hk.contMDiff.comp hH).sub hH).prodMk contMDiff_id)
  have hΨ' : ContMDiff (𝓡 3) (𝓡 3) ∞ Ψ' :=
    hΦ.comp (((hk'.contMDiff.comp hH).sub hH).prodMk contMDiff_id)
  set W : Set N := V ∪ {x | 2 * ε < H x}
  have hW : IsOpen W := hV.union (isOpen_lt continuous_const hH.continuous)
  have hRW : R ⊆ W := fun y hy => (lt_or_ge (H y) ε₁).imp (hlow y hy)
    fun h1 => (by linarith : 2 * ε < ε₁).trans_le h1
  have hval : ∀ x ∈ W, H (Ψ x) = k (H x) := fun x hx => by
    rcases hx with hx | hx
    · have := congrArg Prod.snd (hmove x hx _ ((hkle (H x)).trans hεη.le)).2
      simpa [Ψ] using this
    · simp only [Ψ, hk2 _ (le_of_lt hx), sub_self, hΦ0]
  have hleft : ∀ x ∈ W, Ψ' (Ψ x) = x := fun x hx => by
    show Φ (k.symm (H (Ψ x)) - H (Ψ x)) (Φ (k (H x) - H x) x) = x
    rw [← hadd, hval x hx, k.symm_apply_apply, sub_add_sub_cancel, sub_self, hΦ0]
  have hin : ∀ x ∈ R, ε ≤ H x → Ψ x ∈ R := fun x hx hεx => by
    rcases hRW hx with h1 | h1
    · obtain ⟨h2, h3⟩ := hmove x h1 _ ((hkle (H x)).trans hεη.le)
      have h4 : D.cut (Ψ x) = D.cut x := by simpa using congrArg Prod.fst h3
      refine hRmem.2 ⟨h2, h4.trans (hRmem.1 hx).2.1, ?_⟩
      rw [hval x (hRW hx), ← hkε]
      exact hkm.monotone hεx
    · simpa only [Ψ, hk2 _ (le_of_lt h1), sub_self, hΦ0] using hx
  have hout : ∀ y ∈ R, ∃ x ∈ R, ε ≤ H x ∧ Ψ x = y := fun y hy => by
    rcases hRW hy with h1 | h1
    · have hky : |k.symm (H y) - H y| ≤ ε := by
        have := hkle (k.symm (H y))
        rwa [k.apply_symm_apply, abs_sub_comm] at this
      obtain ⟨h2, h3⟩ := hmove y h1 _ (hky.trans hεη.le)
      have h4 : D.cut (Ψ' y) = D.cut y := by simpa using congrArg Prod.fst h3
      have h5 : H (Ψ' y) = k.symm (H y) := by simpa using congrArg Prod.snd h3
      have h6 : ε ≤ H (Ψ' y) := by
        rw [h5, ← hkm.le_iff_le, hkε, k.apply_symm_apply]
        exact (hRmem.1 hy).2.2
      refine ⟨Ψ' y, hRmem.2 ⟨h2, h4.trans (hRmem.1 hy).2.1, hε.le.trans h6⟩, h6, ?_⟩
      show Φ (k (H (Ψ' y)) - H (Ψ' y)) (Φ (k.symm (H y) - H y) y) = y
      rw [← hadd, h5, k.apply_symm_apply, sub_add_sub_cancel, sub_self, hΦ0]
    · refine ⟨y, hy, by linarith [show 2 * ε < H y from h1], ?_⟩
      simp only [Ψ, hk2 _ (le_of_lt h1), sub_self, hΦ0]
  have hjR : ∀ z ∈ closedBall (0 : ℂ) 1, j z ∈ R ∧ ε ≤ H (j z) := fun z hz =>
    himage.subset (mem_image_of_mem j hz)
  have hej' : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source ∧ e (z, 0) = j z := fun z hz =>
    hej z (mem_closedBall_zero_iff.1 hz)
  set ι : ℂ → ℂ × ℝ := fun z => (z, 0)
  have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  set O : Set ℂ := ι ⁻¹' (e.source ∩ e ⁻¹' W)
  have hO : IsOpen O := (e.isOpen_inter_preimage hW).preimage hι.continuous
  have hBO : closedBall (0 : ℂ) 1 ⊆ O := fun z hz => ⟨(hej' z hz).1, by
    rw [mem_preimage, (hej' z hz).2]
    exact hRW (hjR z hz).1⟩
  have heι : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (e ∘ ι) O :=
    hes.comp hι.contMDiff.contMDiffOn fun z hz => hz.1
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ e ∘ ι) O := hΨ.comp_contMDiffOn heι
  have hfj : ∀ z ∈ closedBall (0 : ℂ) 1, (Ψ ∘ e ∘ ι) z = Ψ (j z) := fun z hz =>
    congrArg Ψ (hej' z hz).2
  refine ⟨Ψ ∘ e ∘ ι, O, hO, hBO, hf, fun z hz w hw hzw => ?_, fun z hz => ?_, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [hfj z hz, hfj w hw] at hzw
    rw [← hji.eq_iff, ← hleft _ (hRW (hjR z hz).1), hzw, hleft _ (hRW (hjR w hw).1)]
  · have hz' := hBO hz
    have hfz := (hf.contMDiffAt (hO.mem_nhds hz')).mdifferentiableAt (by simp)
    have hback : (e.symm ∘ Ψ') ∘ (Ψ ∘ e ∘ ι) =ᶠ[𝓝 z] ι := by
      filter_upwards [hO.mem_nhds hz'] with w hw
      show e.symm (Ψ' (Ψ (e (ι w)))) = ι w
      rw [hleft _ hw.2, e.left_inv hw.1]
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (e.symm ∘ Ψ') ((Ψ ∘ e ∘ ι) z) := by
      have h1 : Ψ' ((Ψ ∘ e ∘ ι) z) ∈ e.target := by
        show Ψ' (Ψ (e (ι z))) ∈ e.target
        rw [hleft _ hz'.2]
        exact e.map_source hz'.1
      exact ((hes'.contMDiffAt (e.open_target.mem_nhds h1)).comp _
        hΨ'.contMDiffAt).mdifferentiableAt (by simp)
    have hd := (mfderiv_comp z hg hfz).symm.trans (hback.mfderiv_eq.trans
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ)).hasMFDerivAt.mfderiv)
    exact fun v w hvw => congrArg Prod.fst ((DFunLike.congr_fun hd v).symm.trans
      ((congrArg _ hvw).trans (DFunLike.congr_fun hd w)))
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hfj z hz]
      exact hin _ (hjR z hz).1 (hjR z hz).2
    · obtain ⟨x, hx, hεx, rfl⟩ := hout y hy
      obtain ⟨z, hz, rfl⟩ := himage.superset ⟨hx, hεx⟩
      exact ⟨z, hz, hfj z hz⟩
  · rw [hfj z hz, hval _ (hRW (hjR z hz).1), ← hkε, hkm.injective.eq_iff, hjeq]
  · have hzc := sphere_subset_closedBall hz
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have hg : DifferentiableAt ℝ (H ∘ e ∘ ι) z :=
      (hH.contMDiffAt.comp z (heι.contMDiffAt (hO.mem_nhds (hBO hzc)))).contDiffAt.differentiableAt
        (by simp)
    have huniq : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
      uniqueDiffOn_convex (convex_closedBall 0 1)
        (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) z hzc
    have hgj : fderiv ℝ (H ∘ j) z = fderiv ℝ (H ∘ e ∘ ι) z :=
      huniq.eq (by_contra fun hn => hjd z hz1 (fderiv_zero_of_not_differentiableAt fun hdj =>
        hn hdj.hasFDerivAt.hasFDerivWithinAt)) (hg.hasFDerivAt.hasFDerivWithinAt.congr
          (fun w hw => congrArg H (hej' w hw).2.symm) (congrArg H (hej' z hzc).2.symm))
    have hcomp : HasFDerivAt (H ∘ Ψ ∘ e ∘ ι) (deriv k (H (e (ι z))) • fderiv ℝ (H ∘ e ∘ ι) z) z :=
      ((hk.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        hg.hasFDerivAt).congr_of_eventuallyEq (by
          filter_upwards [hO.mem_nhds (hBO hzc)] with w hw using hval _ hw.2)
    rw [hcomp.fderiv, ← hgj]
    exact smul_ne_zero (hkd _) (hjd z hz1)

end Published2.Links.Manifold3
