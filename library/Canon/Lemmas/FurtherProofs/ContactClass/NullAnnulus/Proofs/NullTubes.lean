/-
Null tubes correspond under diffeomorphisms of the manifold.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PageRing
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.NullTubes

/-!
# Null tubes correspond

The core of a null tube bounds a disc, which lies in a ball, so any two null tubes of a connected
three-manifold correspond under a diffeomorphism near their cores.

## Main results

* `IsNullTube.eventually_exists_tube`: thin tubes in a null tube.
* `exists_diffeomorph_of_isNullTube`: null tubes correspond.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {Λ Λ' : ℝ × ℂ → M}

/-- A map with positive partial derivatives preserves orientation. -/
theorem preservesAt_of_isPositiveTriple {p : ℝ × ℂ} (h : IsPositiveTriple o (Λ p)
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p ((1, 0) : ℝ × ℂ))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p ((0, 1) : ℝ × ℂ))
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p ((0, Complex.I) : ℝ × ℂ))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o Λ p := by
  obtain ⟨b, hb, hpos⟩ := h
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Manifold3.finrank_real_prod_complex
    finrank_euclideanSpace_fin Manifold3.realComplexBasis b rfl hb.symm
    (lt_of_lt_of_eq hpos (congrArg b.det (funext fun i => ?_)))
  fin_cases i
  exacts [congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p) Manifold3.realComplexBasis_zero.symm,
    congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p) Manifold3.realComplexBasis_one.symm,
    congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ p) Manifold3.realComplexBasis_two.symm]

/-- Near its core a null tube is an embedding of the solid torus. -/
theorem IsNullTube.eventually_isLocalDiffeomorphAt [T2Space M] (h : IsNullTube o Λ) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ β β', IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ (β, w.1) ∧
      (Λ (β, w.1) = Λ (β', w.2) → w.1 = w.2 ∧ ∃ k : ℤ, β - β' = k * (2 * π)) := by
  have hper : ∀ β z (k : ℤ), Λ (β + k * (2 * π), z) = Λ (β, z) := fun β z k =>
    (Periodic.int_mul (f := fun β => Λ (β, z)) (fun β => h.periodic β z) k) β
  have hΛ : ∀ β, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ (β, 0) := fun β => by
    obtain ⟨A, hA, -⟩ := preservesAt_of_isPositiveTriple (h.positive β)
    have hA' : ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0)) = A := funext fun v => (hA v).symm
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => h.contMDiff.contMDiffAt)
      (hA' ▸ A.bijective)
  have key : ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ p ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ (p.1, w.1) ∧
      (Λ (p.1, w.1) = Λ (p.2, w.2) → w.1 = w.2 ∧ ∃ k : ℤ, p.1 - p.2 = k * (2 * π)) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
    obtain ⟨β, β'⟩ := p
    obtain ⟨Φ, hβΦ, hΦ⟩ := hΛ β
    have hΦn : Φ.source ∈ 𝓝 (β, (0 : ℂ)) := Φ.open_source.mem_nhds hβΦ
    have c1 : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.1, q.1.1)) (𝓝 (0, β, β')) (𝓝 (β, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have c2 : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.2, q.1.2)) (𝓝 (0, β, β')) (𝓝 (β', 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    by_cases hβ : Λ (β, 0) = Λ (β', 0)
    · obtain ⟨k, hk⟩ := h.injective β β' hβ
      have c3 : Tendsto (fun q : (ℂ × ℂ) × ℝ × ℝ => (q.2.2 + k * (2 * π), q.1.2)) (𝓝 (0, β, β'))
          (𝓝 (β, 0)) := Continuous.tendsto' (by fun_prop) _ _
            (Prod.ext (by simp only; linarith) rfl)
      filter_upwards [c1 hΦn, c3 hΦn] with q h1 h3
      refine ⟨⟨Φ, h1, hΦ⟩, fun he => ?_⟩
      rw [← hper q.2.2 _ k] at he
      have := Φ.toPartialEquiv.injOn h1 h3 ((hΦ h1).symm.trans (he.trans (hΦ h3)))
      exact ⟨(Prod.ext_iff.1 this).2, k, by linarith [(Prod.ext_iff.1 this).1]⟩
    · have := ((h.contMDiff.continuous.continuousAt.tendsto.comp c1).prodMk_nhds
        (h.contMDiff.continuous.continuousAt.tendsto.comp c2)).eventually
          (isOpen_compl_iff.2 isClosed_diagonal |>.mem_nhds hβ)
      filter_upwards [this, c1 hΦn] with q hq h1
      exact ⟨⟨Φ, h1, hΦ⟩, fun hq' => absurd hq' hq⟩
  have hred : ∀ u : ℝ, ∃ k : ℤ, u + k * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := fun u => by
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos u 0
    refine ⟨-m, ?_⟩
    rw [zero_add, zsmul_eq_mul] at hm
    push_cast
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  filter_upwards [key] with w hw β β'
  obtain ⟨k, hk⟩ := hred β
  obtain ⟨m, hm⟩ := hred β'
  obtain ⟨h1, h2⟩ := hw (_, _) ⟨hk, hm⟩
  simp only [hper] at h2
  refine ⟨?_, fun he => ?_⟩
  · let τ : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
      ⟨Equiv.addRight (k * (2 * π), 0), (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩
    have hτ : ∀ p, τ p = (p.1 + k * (2 * π), p.2) := fun p => Prod.ext rfl (add_zero _)
    have h3 := (τ.isLocalDiffeomorph (β, w.1)).comp (f := τ) (g := Λ) (K := 𝓡 3) (P := M)
      (by rwa [hτ])
    exact h3.congr_of_eventuallyEq (.of_forall fun p => by rw [comp_apply, hτ, hper])
  · obtain ⟨h3, n, hn⟩ := h2 he
    refine ⟨h3, n - k + m, ?_⟩
    push_cast
    linarith

/-- A null tube contains tubes of its core. -/
theorem IsNullTube.eventually_exists_tube [T2Space M] (h : IsNullTube o Λ) :
    ∀ᶠ s : ℝ in atTop, ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K), T.PreservesOrientation o ∧
      ∀ β z, T 0 (β, z) = Λ (β, Knot.radialShrink s z) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h.eventually_isLocalDiffeomorphAt
  filter_upwards [eventually_gt_atTop ((r ^ 2)⁻¹)] with s hs
  have hs0 : 0 < s := (by positivity : 0 < (r ^ 2)⁻¹).trans hs
  have hsr : ∀ z, ‖Knot.radialShrink s z‖ < r := fun z => by
    have h1 := Knot.mul_normSq_radialShrink_lt hs0.le z
    rw [Complex.normSq_eq_norm_sq] at h1
    have h2 : 1 < s * r ^ 2 := by rwa [← div_lt_iff₀ (by positivity), one_div]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (lt_of_mul_lt_mul_left (h1.trans h2) hs0.le)
  have hball' : ∀ z z', dist (Knot.radialShrink s z, Knot.radialShrink s z') 0 < r := fun z z' => by
    rw [dist_zero_right]
    exact max_lt (hsr z) (hsr z')
  let σ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Knot.radialShrink s p.2)
  have hσ : ContDiff ℝ ∞ σ := contDiff_fst.prodMk
    (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => hs0.le)
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Λ ∘ σ) := h.contMDiff.comp hσ.contMDiff
  have hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Λ ∘ σ) p) := fun p => by
    have h1 := (hball (hball' p.2 p.2) p.1 p.1).1
    rw [mfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (Knot.fderiv_prod_radialShrink_injective hs0.le p)
  have hinj : ∀ t t' z z', (Λ ∘ σ) (t, z) = (Λ ∘ σ) (t', z') →
      z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := fun t t' z z' he => by
    obtain ⟨h1, h2⟩ := (hball (hball' z z') t t').2 he
    exact ⟨Knot.radialShrink_injective hs0.le h1, h2⟩
  have hf' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Λ ∘ σ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf
    exact hf
  have hd' : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Λ ∘ σ) p) := fun p => by
    have := hd p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  let K : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => (Λ ∘ σ) (t, 0)
      contMDiff' := fun _ => hf.comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic' := fun _ t => h.periodic _ _
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hf' (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd' (t, 0))
      injective' := fun i j t t' he => ⟨Subsingleton.elim i j, (hinj t t' 0 0 he).2⟩ }
  let T : Knot.Tube K :=
    { toFun := fun _ => Λ ∘ σ
      contMDiff' := fun _ => hf'
      periodic' := fun _ t w => h.periodic _ _
      mfderiv_injective' := fun _ => hd'
      injective' := fun i j t t' z z' he => ⟨Subsingleton.elim i j, hinj t t' z z' he⟩
      core' := fun _ _ => rfl }
  refine ⟨K, T, fun i => T.preserves_of_preservesAt i (x₀ := 0) ?_, fun _ _ => rfl⟩
  have hσ0 : σ 0 = (0, 0) := Prod.ext rfl (Knot.radialShrink_zero s)
  have hσd : fderiv ℝ σ 0 = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
    have h1 : HasFDerivAt (Prod.map id (Knot.radialShrink s)) ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (ContinuousLinearMap.id ℝ ℂ)) ((0 : ℝ), (0 : ℂ)) :=
      (hasFDerivAt_id (0 : ℝ)).prodMap (0, 0) (Knot.hasFDerivAt_radialShrink_zero s)
    exact h1.fderiv
  refine Manifold.Orientation.PreservesAt.comp (f := σ) (g := Λ)
    (o' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) ?_ ?_
      (h.contMDiff.mdifferentiableAt (by simp)) (hσ.contMDiff.mdifferentiableAt (by simp))
  · rw [hσ0]
    exact preservesAt_of_isPositiveTriple (h.positive 0)
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hσd]
    exact lt_of_lt_of_eq one_pos (LinearMap.det_id (A := ℝ) (M := ℝ × ℂ)).symm

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Null tubes correspond** under a diffeomorphism of the manifold. -/
theorem exists_diffeomorph_of_isNullTube (h : IsNullTube o Λ) (h' : IsNullTube o Λ') :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Ψ ∧
      ∀ᶠ z : ℂ in 𝓝 0, ∀ β, Ψ (Λ' (β, z)) = Λ (β, z) := by
  obtain ⟨s, ⟨⟨K, T, hT, hTΛ⟩, K', T', hT', hTΛ'⟩, hs⟩ :=
    ((h.eventually_exists_tube.and h'.eventually_exists_tube).and (eventually_gt_atTop 0)).exists
  have hpush : ∀ {Λ : ℝ × ℂ → M}, IsNullTube o Λ →
      HasNullPush fun p : ℝ × ℝ => Λ (p.1, Knot.radialShrink s p.2) := fun {Λ} h => by
    let ψ : ℝ → ℝ := fun x => (√(1 + s * Complex.normSq x))⁻¹ * x
    have hψ : ∀ x : ℝ, Knot.radialShrink s x = (ψ x : ℂ) := fun x => by
      rw [Knot.radialShrink, Complex.real_smul, ← Complex.ofReal_mul]
    have hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Continuous fun x : ℝ => (Knot.radialShrink s x).re :=
          Complex.continuous_re.comp (Knot.contDiff_radialShrink (g := fun _ : ℝ => s)
            contDiff_const Complex.ofRealCLM.contDiff fun _ => hs.le).continuous
        simp only [hψ, Complex.ofReal_re] at h1
        exact (h1.tendsto' 0 0 (by simp [ψ])).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have := Complex.normSq_nonneg x
        exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hx
    filter_upwards [hψ0.eventually h.hasNullPush] with x ⟨D, hD, h1, h2⟩
    refine ⟨D, hD, fun u => ?_, fun z u => ?_⟩
    · simp only [hψ]
      exact h1 u
    · simpa using h2 z u
  obtain ⟨Ψ, hΨo, hΨ⟩ := exists_diffeomorph_of_hasNullPush hT' hT
    (by simpa only [hTΛ'] using hpush h') (by simpa only [hTΛ] using hpush h)
  refine ⟨Ψ, hΨo o, ?_⟩
  have hmap : map (Knot.radialShrink s) (𝓝 0) = 𝓝 0 := by
    have h1 : ContDiff ℝ ∞ (Knot.radialShrink s) :=
      Knot.contDiff_radialShrink contDiff_const contDiff_id fun _ => hs.le
    have h2 := (h1.contDiffAt.hasStrictFDerivAt' (Knot.hasFDerivAt_radialShrink_zero s)
      (by simp)).map_nhds_eq_of_surj (by simp)
    rwa [Knot.radialShrink_zero] at h2
  rw [← hmap, eventually_map]
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz β
  rw [← hTΛ', ← hTΛ]
  exact hΨ β z (mem_closedBall_zero_iff.1 hz)

end FurtherProofs.ContactClass
