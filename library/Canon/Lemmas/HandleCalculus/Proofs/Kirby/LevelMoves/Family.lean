/-
Tubes of a three-manifold read in a chart in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tubes read in space

A chart `χ` embeds an open set `U` of space in a three-manifold.  Maps of period one with their
cores in `U` give, read through `χ`, maps of period `2π`.  A family of such maps which embed the
cores joins the germs at its two ends, and the germs of tubes with cores in the image of `U` are
germs of such maps.

## Main definitions

* `HandleCalculus.pushTube χ τ`: maps of period one read through a chart.

## Main results

* `HandleCalculus.isGermJoined_pushTube_of_family`: germs joined by a family in space.
* `HandleCalculus.isGermJoined_shrink`: tubes and their shrinkings have one germ.
* `HandleCalculus.exists_pushTube_eq_shrink`: small tubes are read in space.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : Type*} {m : ℕ}

/-- Maps of period one in space read through `χ` with the period `2π`. -/
def pushTube (χ : E3 → Y) (τ : Fin m → ℝ × ℂ → E3) (i : Fin m) (p : ℝ × ℂ) : Y :=
  χ (τ i (p.1 / (2 * π), p.2))

variable [TopologicalSpace Y] [ChartedSpace E3 Y] {χ : E3 → Y} {U : Set E3}

/-- The chart composed with a smooth map of the line times the plane into its domain. -/
theorem bijective_mfderiv_chart_comp (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x)
    {g : ℝ × ℂ → E3} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℂ} (hp : g p ∈ U)
    (h : Injective (fderiv ℝ g p)) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (χ ∘ g) p) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) g p :=
    (hg.differentiable (by simp) p).mdifferentiableAt
  rw [mfderiv_comp p ((hχ _ hp).mdifferentiableAt (by simp)) hgd, mfderiv_eq_fderiv]
  show Bijective (⇑(mfderiv (𝓡 3) (𝓡 3) χ (g p)) ∘ ⇑(fderiv ℝ g p))
  exact (((hχ _ hp).mfderivToContinuousLinearEquiv (by simp)).bijective).comp ⟨h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ g p).toLinearMap)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 h⟩

/-- Maps of period one near their cores stay in an open set which contains the cores. -/
theorem exists_radius_mem {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsCompact S)
    (hU : IsOpen U) {Γ : P → Fin m → ℝ × ℂ → E3}
    (hΓ : ∀ i, Continuous fun q : P × ℝ × ℂ => Γ q.1 i q.2)
    (hper : ∀ u i t w, Γ u i (t + 1, w) = Γ u i (t, w))
    (hmem : ∀ u ∈ S, ∀ i t, Γ u i (t, 0) ∈ U) :
    ∃ r > (0 : ℝ), ∀ u ∈ S, ∀ i t w, ‖w‖ < r → Γ u i (t, w) ∈ U := by
  have h : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ y ∈ S ×ˢ Icc (0 : ℝ) 1, Γ y.1 i (y.2, w) ∈ U := fun i =>
    (hS.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy =>
      ((hΓ i).comp (by fun_prop : Continuous fun z : ℂ × P × ℝ => (z.2.1, z.2.2, z.1)))
        |>.continuousAt.eventually_mem (hU.mem_nhds (hmem y.1 hy.1 i y.2))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h)
  refine ⟨r, hr, fun u hu i t w hw => ?_⟩
  have hp : Periodic (fun t => Γ u i (t, w)) 1 := fun t => hper u i t w
  obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ one_pos t
  exact e ▸ hball (by simpa using hw) i (u, s) ⟨hu, hs.1, hs.2.le⟩

/-- Germs read from two ends of a family in space which embeds the cores are joined. -/
theorem isGermJoined_pushTube_of_family [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (hU : IsOpen U)
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    {τ₀ : Fin 0 → ℝ × ℂ → Y} {Γ : ℝ → Fin m → ℝ × ℂ → E3}
    (hΓ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Γ q.1 i q.2)
    (hper : ∀ u i t w, Γ u i (t + 1, w) = Γ u i (t, w))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, Γ u i (t, 0) ∈ U)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, Injective (fderiv ℝ (Γ u i) (t, 0)))
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i l s t, Γ u i (s, 0) = Γ u l (t, 0) →
      i = l ∧ ∃ n : ℤ, t = s + n) :
    IsGermJoined τ₀ (pushTube χ (Γ 0)) (pushTube χ (Γ 1)) := by
  obtain ⟨r, hr, hball⟩ := exists_radius_mem isCompact_Icc hU (fun i => (hΓ i).continuous) hper hmem
  set σ := smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set δ := r / 2
  have hδ : 0 < δ := half_pos hr
  set K : ℝ → Fin m → ℝ × ℂ → Y := fun u => shrink δ (pushTube χ (Γ (σ u))) with hKdef
  have hin : ∀ (u : ℝ) i (p : ℝ × ℂ), Γ (σ u) i (p.1 / (2 * π), squeezeMix 0 δ p.2) ∈ U :=
    fun u i p => hball _ (hσ u) i _ _
      ((norm_squeezeMix_zero_lt hδ p.2).trans_eq (mul_div_cancel₀ r two_ne_zero))
  have hsq : ContDiff ℝ ∞ (squeezeMix 0 δ) :=
    contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), δ))).prodMk contDiff_id)
  have hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2 := fun i => by
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
        Γ (σ q.1) i (q.2.1 / (2 * π), squeezeMix 0 δ q.2.2) :=
      (hΓ i).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        (((contDiff_fst.comp contDiff_snd).div_const _).prodMk
          (hsq.comp (contDiff_snd.comp contDiff_snd))))
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
        fun q : ℝ × ℝ × ℂ => q :=
      contMDiff_fst.prodMk_space
        ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
    intro q
    exact (hχ _ (hin q.1 i q.2)).contMDiffAt.comp q (hg.contMDiff.comp hid).contMDiffAt
  have hKp : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w) := fun u i t w => by
    show χ (Γ (σ u) i ((t + 2 * π) / (2 * π), _)) = χ (Γ (σ u) i (t / (2 * π), _))
    rw [add_div, div_self two_pi_pos.ne', hper]
  have hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (K u) := fun u _ => by
    refine ⟨fun i => (hK i).comp (contMDiff_const.prodMk contMDiff_id), hKp u, fun i s => ?_,
      fun i l s t e => ?_⟩
    · set Ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 / (2 * π), squeezeMix 0 δ p.2)
      have hΨ : ContDiff ℝ ∞ Ψ :=
        (contDiff_fst.div_const _).prodMk (hsq.comp contDiff_snd)
      have hΨ0 : Ψ (s, 0) = (s / (2 * π), 0) := by simp [Ψ, squeezeMix]
      have hΓu : ContDiff ℝ ∞ (Γ (σ u) i) := (hΓ i).comp (contDiff_prodMk_right _)
      refine bijective_mfderiv_chart_comp (g := Γ (σ u) i ∘ Ψ) hχ (hΓu.comp hΨ)
        (hin u i (s, 0)) ?_
      have hΨd : HasFDerivAt Ψ (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ (squeezeMix 0 δ) 0).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (s, 0) := by
        refine HasFDerivAt.prodMk ?_
          ((hsq.differentiable (by simp) _).hasFDerivAt.comp (s, 0) hasFDerivAt_snd)
        simpa [div_eq_inv_mul] using
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℂ)))).const_mul (2 * π)⁻¹
      rw [fderiv_comp (s, 0) (hΓu.differentiable (by simp) _)
        (hΨ.differentiable (by simp) _), hΨd.fderiv, hΨ0, ContinuousLinearMap.coe_comp]
      refine (hd _ (hσ u) i _).comp fun v v' e => ?_
      simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
        Prod.ext_iff] at e
      exact Prod.ext (mul_left_cancel₀ (by positivity) e.1)
        (injective_fderiv_squeezeMix le_rfl hδ.le (by linarith) 0 e.2)
    · have h := hinj (hin u i (s, 0)) (hin u l (t, 0)) e
      simp only [squeezeMix, smul_zero] at h
      obtain ⟨hil, n, hn⟩ := hcore _ (hσ u) i l _ _ h
      refine ⟨hil, -n, ?_⟩
      rw [div_eq_iff two_pi_pos.ne', add_mul, div_mul_cancel₀ _ two_pi_pos.ne'] at hn
      push_cast
      linarith
  have h := isGermJoined_of_family (τ := τ₀) ⟨fun a => a.elim0, fun a => a.elim0,
    fun a => a.elim0, fun a => a.elim0⟩ hK hKp hcores fun _ _ _ a => a.elim0
  rw [show K 0 = shrink δ (pushTube χ (Γ 0)) by simp [hKdef, σ],
    show K 1 = shrink δ (pushTube χ (Γ 1)) by simp [hKdef, σ]] at h
  obtain ⟨c, hc, hs⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (c * δ) (δ / 2) by positivity)] with s' hs'
  have hq : 0 < s' / δ := div_pos hs'.1 hδ
  have hq2 : s' / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]; linarith [hs'.2, min_le_right (c * δ) (δ / 2)]
  have hh := hs (y := s' / δ) (by
    rw [dist_zero_right, Real.norm_of_nonneg hq.le, div_lt_iff₀ hδ]
    exact hs'.2.trans_le (min_le_left _ _)) hq
  rwa [shrink_shrink hq hq2, shrink_shrink hq hq2, mul_div_cancel₀ _ hδ.ne'] at hh

/-- The germs of tubes are those of their shrinkings. -/
theorem isGermJoined_shrink {τ₀ : Fin 0 → ℝ × ℂ → Y}
    {S : Fin m → ℝ × ℂ → Y} (hS : IsTubes S) {δ : ℝ} (hδ : 0 < δ) :
    IsGermJoined τ₀ S (shrink δ S) := by
  have hoff : ∀ T : Fin m → ℝ × ℂ → Y, IsOff τ₀ T := fun T _ a => a.elim0
  have hsq : IsTubes (shrink δ S) := isTubes_squeezeMix hS.contMDiff hS.periodic (S := univ)
    (fun i s w _ => hS.mfderiv_bijective i (s, w))
    (fun i l s t w _ w' _ => hS.injective i l s t w w') le_rfl hδ.le (by linarith)
    fun _ => mem_univ _
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact ((hS.isJoinedOff_shrink (hoff _) hs).symm _ _).trans _ _ _
    ((hS.isJoinedOff_shrink (hoff _) hδ).trans _ _ _ (hsq.isJoinedOff_shrink (hoff _) hs))

/-- Small tubes with cores in the image of the domain are read through the chart, and their
germs are joined to those of the tubes. -/
theorem exists_pushTube_eq_shrink (hU : IsOpen U)
    (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x) (hinj : InjOn χ U)
    {τ₀ : Fin 0 → ℝ × ℂ → Y} {S : Fin m → ℝ × ℂ → Y} (hS : IsTubes S)
    (hcore : ∀ i s, S i (s, 0) ∈ χ '' U) :
    ∃ δ > (0 : ℝ), ∃ τ : Fin m → ℝ × ℂ → E3, (∀ i, ContDiff ℝ ∞ (τ i)) ∧
      (∀ i t w, τ i (t + 1, w) = τ i (t, w)) ∧ (∀ i p, τ i p ∈ U) ∧
      (∀ i p, Injective (fderiv ℝ (τ i) p)) ∧ pushTube χ τ = shrink δ S ∧
      IsGermJoined τ₀ S (pushTube χ τ) := by
  set V := χ '' U
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨Φ, hxs, heq⟩ := hχ x hx
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hU.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxs⟩, (heq hxs).symm⟩) ?_
    rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
    exact ⟨z, hz, heq hzs⟩
  have hinv : ∀ (x) (hx : x ∈ U), ∀ᶠ y in 𝓝 (χ x), invFunOn χ U y ∈ U ∧
      invFunOn χ U y = (hχ x hx).localInverse y := fun x hx => by
    have hl := hχ x hx
    have hc : ContinuousAt hl.localInverse (χ x) :=
      hl.localInverse_contMDiffAt.continuousAt
    have hx' : hl.localInverse (χ x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
      hc.eventually_mem (by rw [hx']; exact hU.mem_nhds hx)] with y hy hyU
    have e : χ (hl.localInverse y) = y := hl.localInverse_right_inv hy
    have hex : ∃ z ∈ U, χ z = y := ⟨_, hyU, e⟩
    exact ⟨invFunOn_mem hex, hinj (invFunOn_mem hex) hyU ((invFunOn_eq hex).trans e.symm)⟩
  have hper : ∀ i, Periodic (fun t => S i (2 * π * t, 0)) 1 := fun i t => by
    show S i (2 * π * (t + 1), 0) = _
    rw [mul_add, mul_one, hS.periodic]
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ i t w, ‖w‖ < 2 * δ → S i (2 * π * t, w) ∈ V := by
    have h : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, S i (2 * π * t, w) ∈ V := fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        ((hS.contMDiff i).continuous.comp
          (by fun_prop : Continuous fun z : ℂ × ℝ => (2 * π * z.2, z.1)))
            |>.continuousAt.eventually_mem (hV.mem_nhds (hcore i _))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h)
    refine ⟨r / 2, half_pos hr, fun i t w hw => ?_⟩
    have hp : Periodic (fun t => S i (2 * π * t, w)) 1 := fun t => by
      show S i (2 * π * (t + 1), w) = _
      rw [mul_add, mul_one, hS.periodic]
    obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ one_pos t
    exact e ▸ hb (by simpa using hw.trans_eq (mul_div_cancel₀ r two_ne_zero)) i s ⟨hs.1, hs.2.le⟩
  set T : Fin m → ℝ × ℂ → Y := fun i p => shrink δ S i (2 * π * p.1, p.2)
  have hTV : ∀ i p, T i p ∈ V := fun i p => hball i _ _ (norm_squeezeMix_zero_lt hδ p.2)
  have hsq : IsTubes (shrink δ S) := isTubes_squeezeMix hS.contMDiff hS.periodic (S := univ)
    (fun i s w _ => hS.mfderiv_bijective i (s, w))
    (fun i l s t w _ w' _ => hS.injective i l s t w w') le_rfl hδ.le (by linarith)
    fun _ => mem_univ _
  set τ : Fin m → ℝ × ℂ → E3 := fun i p => invFunOn χ U (T i p)
  have hτU : ∀ i p, τ i p ∈ U := fun i p => invFunOn_mem (hTV i p)
  have hτχ : ∀ i p, χ (τ i p) = T i p := fun i p => invFunOn_eq (hTV i p)
  have hscale : ContDiff ℝ ∞ fun p : ℝ × ℂ => (2 * π * p.1, p.2) := by fun_prop
  have hTs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun i =>
    (hsq.contMDiff i).comp (contMDiff_prod_of_contDiff hscale)
  have hτs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (τ i) := fun i p => by
    have hx := hτU i p
    refine ContMDiffAt.congr_of_eventuallyEq
      ((hχ _ hx).localInverse_contMDiffAt.comp_of_eq (hTs i p) (hτχ i p).symm) ?_
    have h := (hinv _ hx).filter_mono (le_of_eq (congrArg 𝓝 (hτχ i p).symm))
    exact ((hTs i).continuous.tendsto p |>.eventually h).mono fun q hq => hq.2
  have hτc : ∀ i, ContDiff ℝ ∞ (τ i) := fun i => by
    have := hτs i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  refine ⟨δ, hδ, τ, hτc, fun i t w => ?_, hτU, fun i p => ?_, ?_, ?_⟩
  · show invFunOn χ U (shrink δ S i (2 * π * (t + 1), w)) = _
    rw [mul_add, mul_one, hsq.periodic]
  · intro v v' e
    have hTd := bijective_mfderiv_comp_prod (hsq.contMDiff i) hscale (p := p)
      (hsq.mfderiv_bijective i _) ?_
    · rw [show shrink δ S i ∘ (fun q : ℝ × ℂ => (2 * π * q.1, q.2)) = χ ∘ τ i from
        funext fun q => (hτχ i q).symm] at hTd
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_comp p
        ((hχ _ (hτU i p)).mdifferentiableAt (by simp))
        ((hτc i).differentiable (by simp) p).mdifferentiableAt, mfderiv_eq_fderiv] at hTd
      exact hTd.1 (congrArg (mfderiv (𝓡 3) (𝓡 3) χ (τ i p)) e)
    · rw [show (fun q : ℝ × ℂ => (2 * π * q.1, q.2)) =
        ⇑(((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) from
        funext fun q => by simp, ContinuousLinearMap.fderiv]
      refine ⟨fun a b h => ?_, fun b => ⟨(b.1 / (2 * π), b.2), ?_⟩⟩
      · simp [Prod.ext_iff] at h
        exact Prod.ext h.1 h.2
      · refine Prod.ext ?_ rfl
        show 2 * π * (b.1 / (2 * π)) = b.1
        field_simp
  · funext i p
    show χ (τ i (p.1 / (2 * π), p.2)) = _
    rw [hτχ]
    show shrink δ S i (2 * π * (p.1 / (2 * π)), p.2) = _
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
  · have e : pushTube χ τ = shrink δ S := funext fun i => funext fun p => by
      show χ (τ i (p.1 / (2 * π), p.2)) = _
      rw [hτχ]
      show shrink δ S i (2 * π * (p.1 / (2 * π)), p.2) = _
      rw [mul_div_cancel₀ _ two_pi_pos.ne']
    rw [e]
    exact isGermJoined_shrink hS hδ

end HandleCalculus

end
