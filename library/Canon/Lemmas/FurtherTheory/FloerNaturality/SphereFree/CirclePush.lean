/-
Moving a point of a smooth circle on a surface along the circle.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.ChartTranslation

/-!
# Pushes along a circle

A point of a smoothly embedded circle on a surface is moved to infinitely many points of the
circle by an isotopy of the surface that maps the circle to itself and is supported near the
point.

## Main results

* `FurtherTheory.FloerNaturality.exists_circleParametrisation`: coordinates near the point.
* `FurtherTheory.FloerNaturality.exists_circlePush`: the isotopy.
-/

open Set Function Metric FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}

/-- Near each of its points a smooth circle is the real axis of a parametrisation by the plane. -/
theorem exists_circleParametrisation (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (s : Circle) {N : Set S} (hN : N ∈ 𝓝 (c s)) :
    ∃ χ : ℂ → S, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ ∧ Injective χ ∧ χ 0 = c s ∧
      range χ ⊆ N ∧ ∀ z, χ z ∈ range c ↔ z.im = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  have hid : ∀ x : S, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x) := fun x => by
    rw [mfderiv_id]
    exact injective_id
  obtain ⟨hsm, hv⟩ :=
    HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := id) (a := c) Topology.IsEmbedding.id contMDiff_id hid (fun _ => rfl) hc
  obtain ⟨H, hH0, hHv, hHt, hHs, hHs', hA⟩ := TorusChart.exists_circleStraightening hsm
    hc.isEmbedding.continuous hc.isEmbedding.injective (hv s)
  set φ := chartAt ℂ (c s)
  have hcs : φ.symm (H 0) = c s := by rw [hHv, φ.left_inv (mem_chart_source ℂ (c s))]
  have hcont : ContinuousAt (fun z => φ.symm (H z)) 0 :=
    (φ.continuousAt_symm (hHt (H.map_source hH0))).comp (H.continuousAt hH0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.open_source.eventually_mem hH0).and (hcont.eventually_mem (hcs ▸ hN)))
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) r with hbdef
  have hb : ∀ z, b z ∈ ball (0 : ℂ) r := fun z =>
    OpenPartialHomeomorph.univBall_target (0 : ℂ) hr ▸ b.map_source (by simp [b])
  have him : ∀ z, (b z).im = 0 ↔ z.im = 0 := fun z => by
    have h1 : b z = (r * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
      rw [hbdef, OpenPartialHomeomorph.univBall, dif_pos hr]
      show r • OpenPartialHomeomorph.univUnitBall z +ᵥ (0 : ℂ) = _
      simp [OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]
    have h2 : r * (√(1 + ‖z‖ ^ 2))⁻¹ ≠ 0 := by positivity
    rw [h1, Complex.smul_im, smul_eq_mul, mul_eq_zero, or_iff_right h2]
  let HD : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := H.toPartialEquiv
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := hHs.contMDiffOn
      contMDiffOn_invFun := hHs'.contMDiffOn }
  refine ⟨fun z => φ.symm (H (b z)), fun z => ?_, fun z w h => ?_, ?_, ?_, fun z => ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b z :=
      (Manifold.partialDiffeomorphUnivBall (0 : ℂ) hr).isLocalDiffeomorphAt _ _ _
        (by simp [Manifold.partialDiffeomorphUnivBall])
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H (b z) :=
      HD.isLocalDiffeomorphAt _ _ _ (hball _ (hb z)).1
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (H (b z)) :=
      Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas (c s))
        (hHt (H.map_source (hball _ (hb z)).1))
    exact (h1.comp 𝓘(ℝ, ℂ) ℂ h2).comp 𝓘(ℝ, ℂ) S h3
  · have hinj := φ.symm.injOn (hHt (H.map_source (hball _ (hb z)).1))
      (hHt (H.map_source (hball _ (hb w)).1)) h
    exact b.injOn (by simp [b]) (by simp [b])
      (H.injOn (hball _ (hb z)).1 (hball _ (hb w)).1 hinj)
  · simp [b, hcs]
  · exact range_subset_iff.2 fun z => (hball _ (hb z)).2
  · exact (hA _ (hball _ (hb z)).1).trans (him z)

/-- Small pushes of the plane along the real axis. -/
private theorem exists_axisPush : ∃ (ε : ℝ) (h : ℝ → ℂ ≃ₜ ℂ), 0 < ε ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => h p.1 p.2) ∧ (∀ t, ContDiff ℝ ∞ (h t).symm) ∧
    (∀ z, h 0 z = z) ∧ (∀ t, ∀ z ∉ closedBall 0 2, h t z = z) ∧
    (∀ t z, (h t z).im = z.im) ∧ ∀ t, h t 0 = (ε * Real.sin t : ℝ) := by
  let ρ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := (ρ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport ρ.hasCompactSupport
    one_ne_zero
  have hρ0 : ρ 0 = 1 := ρ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hρ2 : ∀ z ∉ closedBall (0 : ℂ) 2, ρ z = 0 := fun z hz =>
    ρ.zero_of_le_dist (not_le.1 fun h => hz (mem_closedBall.2 h)).le
  have hρ : ContDiff ℝ ∞ ρ := ρ.contDiff
  generalize (ρ : ℂ → ℝ) = ρ at *
  have hL1 : L / (L + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one L)
  let g : ℝ → ℂ → ℂ := fun t z => (((L + 1 : ℝ)⁻¹ * Real.sin t * ρ z : ℝ) : ℂ)
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℂ => g p.1 p.2 :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).mul
      (hρ.comp contDiff_snd))
  have hgL : ∀ t, LipschitzWith (L / (L + 1)) (g t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    have h := hL.dist_le_mul z w
    rw [Real.dist_eq] at h
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (by positivity), NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
    calc ((L : ℝ) + 1)⁻¹ * |Real.sin t| * |ρ z - ρ w| ≤ ((L : ℝ) + 1)⁻¹ * 1 * (L * dist z w) := by
          gcongr
          exact Real.abs_sin_le_one t
      _ = L / (L + 1) * dist z w := by ring
  let h : ℝ → ℂ ≃ₜ ℂ := fun t => LipschitzPerturbation.homeomorph (g t) (hgL t) hL1
  have hh : ∀ t z, h t z = z + g t z := fun t => LipschitzPerturbation.homeomorph_apply _ _ hL1
  have hg : ∀ t, ContDiff ℝ ∞ (g t) := fun t => (hgs.comp (contDiff_prodMk_right t) :)
  refine ⟨(L + 1 : ℝ)⁻¹, h, by positivity, ?_, fun t =>
    LipschitzPerturbation.contDiff_homeomorph_symm (hgL t) hL1 (by simp) (hg t), fun z => ?_,
    fun t z hz => ?_, fun t z => ?_, fun t => ?_⟩
  · simp only [hh]
    exact contDiff_snd.add hgs
  · simp [hh, g]
  · simp [hh, g, hρ2 z hz]
  · rw [hh, Complex.add_im, Complex.ofReal_im, add_zero]
  · simp [hh, g, hρ0]

/-- **Pushes along a circle.**  An isotopy supported near a point of a smooth circle that maps the
circle to itself moves the point to infinitely many points. -/
theorem exists_circlePush (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (s : Circle) {N : Set S} (hN : N ∈ 𝓝 (c s)) :
    ∃ K ⊆ N, IsCompact K ∧ ∃ φ : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsIsotopyOn K ∅ φ ∧
      (∀ t, φ t '' range c = range c) ∧ (range fun t => φ t (c s)).Infinite := by
  obtain ⟨χ, hχ, hinj, hχ0, hχN, hχc⟩ := exists_circleParametrisation hc s hN
  obtain ⟨ε, h, hε, hh, hh', hh0, hh2, him, hhc⟩ := exists_axisPush
  have hleft := leftInverse_invFun hinj
  obtain ⟨φ, hφ, hφt⟩ := Manifold.exists_diffeomorph_implant (I := 𝓘(ℝ, ℂ)) (g := invFun χ)
    hχ.contMDiff hχ.isOpen_range hleft
    (fun x hx => Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph hχ hinj hx)
    (isCompact_closedBall (0 : ℂ) 2) hh hh2
    fun t => ⟨(h t).symm, hh' t, (h t).symm_apply_apply, (h t).apply_symm_apply⟩
  have hφχ : ∀ t z, φ t (χ z) = χ (h t z) := fun t z =>
    (hφt t _).trans (Manifold.implant_apply hleft _ z)
  have hout : ∀ t, ∀ x ∉ χ '' closedBall 0 2, φ t x = x := fun t x hx =>
    (hφt t x).trans (Manifold.implant_of_notMem_image hleft (hh2 t) hx)
  refine ⟨χ '' closedBall 0 2, (image_subset_range _ _).trans hχN,
    (isCompact_closedBall (0 : ℂ) 2).image hχ.contMDiff.continuous, φ,
    ⟨hφ, fun x => ?_, hout, fun _ _ h => h.elim⟩, fun t => ?_, ?_⟩
  · by_cases hx : x ∈ χ '' closedBall 0 2
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hφχ, hh0]
    · exact hout 0 x hx
  · have hiff : ∀ x, φ t x ∈ range c ↔ x ∈ range c := fun x => by
      by_cases hx : x ∈ χ '' closedBall 0 2
      · obtain ⟨z, -, rfl⟩ := hx
        rw [hφχ, hχc, hχc, him]
      · rw [hout t x hx]
    refine Subset.antisymm (image_subset_iff.2 fun x => (hiff x).2) fun x hx =>
      ⟨(φ t).symm x, (hiff _).1 ?_, (φ t).apply_symm_apply x⟩
    rwa [(φ t).apply_symm_apply]
  · refine ((Icc_infinite (neg_lt_self Real.pi_div_two_pos)).image fun t ht u hu h => ?_).mono
      (image_subset_range _ _)
    simp only [← hχ0, hφχ, hhc] at h
    exact Real.injOn_sin ht hu (mul_left_cancel₀ hε.ne' (Complex.ofReal_injective (hinj h)))

end FurtherTheory.FloerNaturality
