/-
Disjoint squares in a thickened surface are turned upward.
-/
import Canon.Lemmas.Links2.Proofs.SkeinCategory.UprightMotion

/-!
# Turning squares upward

Finitely many disjoint squares in `M × (0, 1)`, for a surface `M`, need not be upward. A motion of
`M × ℝ` with compact support in `M × (0, 1)` turns them upward: each shrinks to a small square about
its centre, which is nearly flat in a chart, and turns there.

## Main results

* `Published2.Links.SkeinCategory.exists_upright_placement`: the motion.
-/

open Set Filter Function RibbonGraphB
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

/-- Every nonzero vector of space is turned upward by a smooth path of injective linear maps that
begins at the identity. -/
theorem exists_linear_turn {v : (ℝ × ℝ) × ℝ} (hv : v ≠ 0) :
    ∃ A : ℝ → ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ, ContDiff ℝ ∞ A ∧
      A 0 = ContinuousLinearMap.id ℝ _ ∧ (∀ t, Injective (A t)) ∧ 0 < (A 1 v).2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, 0 < (v.1.1 + μ * v.2) ^ 2 + v.1.2 ^ 2 := by
    by_cases h : v.2 = 0
    · refine ⟨0, ?_⟩
      by_contra! hn
      have h1 : v.1.1 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
      have h2 : v.1.2 = 0 := by nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
      exact hv (Prod.ext (Prod.ext h1 h2) h)
    · refine ⟨(1 - v.1.1) / v.2, ?_⟩
      rw [div_mul_cancel₀ _ h]
      nlinarith [sq_nonneg v.1.2]
  set a := v.1.1 + μ * v.2 with ha
  set b := v.1.2 with hb
  set lam : ℝ := (1 - v.2) / (a ^ 2 + b ^ 2) with hlam
  set P : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (μ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (((1, 0), 0) : (ℝ × ℝ) × ℝ) with hP
  set Q : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
    (lam • (a • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).smulRight
      (((0, 0), 1) : (ℝ × ℝ) × ℝ) with hQ
  have hPv : ∀ x, P x = ((μ * x.2, 0), 0) := fun x => by simp [hP]
  have hQv : ∀ x, Q x = ((0, 0), lam * (a * x.1.1 + b * x.1.2)) := fun x => by simp [hQ, mul_add]
  refine ⟨fun t => (ContinuousLinearMap.id ℝ _ + t • Q).comp (ContinuousLinearMap.id ℝ _ + t • P),
    ?_, by simp, fun t x y h => ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).clm_comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  · simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      hPv, hQv, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1, h2] at h3
    have h4 : x.2 = y.2 := add_right_cancel h3
    rw [h4] at h1
    exact Prod.ext (Prod.ext (add_right_cancel h1) h2) h4
  · simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, hPv, hQv,
      Prod.fst_add, Prod.snd_add, one_smul, add_zero]
    rw [← ha, ← hb, hlam]
    have : v.2 + (1 - v.2) / (a ^ 2 + b ^ 2) * (a * a + b * b) = 1 := by
      field_simp
      ring
    rw [this]
    exact one_pos

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Squares are turned upward.** Disjoint embedded squares in `M × (0, 1)` are made upward by a
motion of `M × ℝ` with support away from the faces. -/
theorem exists_upright_placement {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    (hin : ∀ c, ∀ q ∈ unitSquare, (κ c q).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (G : ℝ → M × ℝ → M × ℝ) (η : ℝ), 0 < η ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M × ℝ => G p.1 p.2) ∧
      (∀ t, Injective (G t)) ∧
      (∀ t x, Injective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G t) x)) ∧
      (∀ t x, x.2 ∉ Icc η (1 - η) → G t x = x) ∧ (∀ x, G 0 x = x) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (G 1 (κ c p)).2) q (0, 1) := by
  set m : ℝ × ℝ := (1 / 2, 1 / 2) with hm
  have hms : m ∈ unitSquare := by norm_num [unitSquare, hm]
  set J := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ) with hJ
  -- the squares in charts about their centres
  set χ : ι → PartialEquiv (M × ℝ) ((ℝ × ℝ) × ℝ) := fun c => extChartAt J (κ c m) with hχ
  set f : ι → ℝ × ℝ → (ℝ × ℝ) × ℝ := fun c q => χ c (κ c q) with hf
  set D : ι → Set (ℝ × ℝ) := fun c => κ c ⁻¹' (χ c).source with hD
  have hDo : ∀ c, IsOpen (D c) := fun c =>
    (isOpen_extChartAt_source (I := J) (κ c m)).preimage (hκ c).continuous
  have hmD : ∀ c, m ∈ D c := fun c => mem_extChartAt_source (I := J) (κ c m)
  have hfs : ∀ c, ContDiffOn ℝ ∞ (f c) (D c) := fun c => contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := J) (x := κ c m)).comp (hκ c).contMDiffOn fun q hq => by
      simpa [hD, hχ, extChartAt_source] using hq)
  have hfi : ∀ c, ∀ q ∈ unitSquare, q ∈ D c → Injective (fderiv ℝ (f c) q) := fun c q hq hqD => by
    have h1 := isInvertible_mfderiv_extChartAt (I := J) (x := κ c m) (y := κ c q) hqD
    have h2 : κ c q ∈ (chartAt (ModelProd (ℝ × ℝ) ℝ) (κ c m)).source := by
      rw [← extChartAt_source J]
      exact hqD
    rw [← mfderiv_eq_fderiv, show f c = χ c ∘ κ c from rfl, mfderiv_comp q
      ((contMDiffAt_extChartAt' (n := ∞) h2).mdifferentiableAt (by simp))
      ((hκ c).mdifferentiableAt (by simp))]
    exact h1.injective.comp (himm c q hq)
  have hfm : ∀ c, fderiv ℝ (f c) m (0, 1) ≠ 0 := fun c h0 => by
    have h1 := hfi c m hms (hmD c) (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h1)
  choose A hA hA0 hAi hAup using fun c => exists_linear_turn (hfm c)
  have hχ2 : ∀ c y, ((χ c).symm y).2 = y.2 := fun c y => rfl
  obtain ⟨N, hN, hNd⟩ := (finite_range fun c => κ c m).t2_separation
  set R : ι → Set ((ℝ × ℝ) × ℝ) := fun c =>
    ((χ c).target ∩ (χ c).symm ⁻¹' N (κ c m)) ∩ {y | y.2 ∈ Ioo (0 : ℝ) 1} with hR
  have hRo : ∀ c, IsOpen (R c) := fun c =>
    ((continuousOn_extChartAt_symm (I := J) (κ c m)).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := J) (κ c m)) (hN _).2).inter
        (isOpen_Ioo.preimage continuous_snd)
  have hmR : ∀ c, f c m ∈ R c := fun c => by
    have h1 : (χ c).symm (f c m) = κ c m := extChartAt_to_inv (I := J) (κ c m)
    refine ⟨⟨mem_extChartAt_target (I := J) (κ c m), ?_⟩, ?_⟩
    · show (χ c).symm (f c m) ∈ N (κ c m)
      rw [h1]
      exact (hN _).1
    · show (f c m).2 ∈ Ioo (0 : ℝ) 1
      rw [← hχ2 c, h1]
      exact hin c m hms
  have hnear : ∀ᶠ u in 𝓝 m, ∀ c, u ∈ D c ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f c m + A c t (f c u - f c m) ∈ R c) ∧
      0 < (A c 1 (fderiv ℝ (f c) u (0, 1))).2 := by
    refine eventually_all.2 fun c => ((hDo c).eventually_mem (hmD c)).and (Eventually.and ?_ ?_)
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f c m + A c z.2 (f c z.1 - f c m)) (m, t) :=
        continuousAt_const.add (((hA c).continuous.comp continuous_snd).continuousAt.clm_apply
          ((ContinuousAt.comp (f := fun z : (ℝ × ℝ) × ℝ => z.1) (x := (m, t))
            ((hfs c).continuousOn.continuousAt ((hDo c).mem_nhds (hmD c))) continuousAt_fst).sub
              continuousAt_const))
      refine hc.eventually_mem ((hRo c).mem_nhds ?_)
      show f c m + A c t (f c m - f c m) ∈ R c
      rw [sub_self, map_zero, add_zero]
      exact hmR c
    · have hc : ContinuousAt (fun u => (A c 1 (fderiv ℝ (f c) u (0, 1))).2) m :=
        continuousAt_snd.comp ((A c 1).continuous.continuousAt.comp
          ((((hfs c).continuousOn_fderiv_of_isOpen (hDo c) (by simp)).continuousAt
            ((hDo c).mem_nhds (hmD c))).clm_apply continuousAt_const))
      exact continuousAt_const.eventually_lt hc (hAup c)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  -- first the squares shrink to small squares about their centres
  have hzI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set r : ℝ := min ε (1 / 2) with hr
  have hr0 : 0 < r := lt_min hε (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hin1 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ unitSquare, m + s • (q - m) ∈ unitSquare :=
    fun s ⟨hs0, hs1⟩ q ⟨⟨q1, q2⟩, q3, q4⟩ => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [hm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul] <;> nlinarith
  have hs1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t * (1 - r) ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hκ₁ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞
      fun z : ℝ × ℝ × ℝ => κ c (m + (1 - z.1 * (1 - r)) • (z.2 - m)) := fun c =>
    (hκ c).comp (ContDiff.contMDiff (by fun_prop))
  have hlin : ∀ (s : ℝ) (q : ℝ × ℝ), HasFDerivAt (fun p : ℝ × ℝ => m + s • (p - m))
      (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun s q =>
    (((hasFDerivAt_id q).sub_const m).const_smul s).const_add m
  have hlinj : ∀ s : ℝ, s ≠ 0 → Injective (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    fun s hs v w h => smul_right_injective _ hs h
  have hcomp : ∀ c {g : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {q : ℝ × ℝ}, HasFDerivAt g L q →
      Injective L → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (κ c) (g q)) →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => κ c (g p)) q) := fun c g L q hg hL hi => by
    rw [show (fun p => κ c (g p)) = κ c ∘ g from rfl,
      mfderiv_comp q ((hκ c).mdifferentiableAt (by simp)) hg.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hg.fderiv]
    exact hi.comp hL
  obtain ⟨Φ, σ, hΦ, -, hΦ0, ⟨C, hC, hCW, hCfix⟩, -, -, hσ1, -, hfol⟩ :=
    exists_isotopy_of_squares_surface isOpen_univ (subset_univ _) (fun c => (hκ₁ c).contMDiffOn)
      (fun t ht c q hq => hcomp c (hlin (1 - t * (1 - r)) q) (hlinj _ (hs1 t ht).1.ne')
        (himm c _ (hin1 _ (hs1 t ht) q hq)))
      (fun t ht c c' q hq q' hq' h => by
        obtain ⟨h1, h2⟩ := hinj c c' _ (hin1 _ (hs1 t ht) q hq) _ (hin1 _ (hs1 t ht) q' hq') h
        exact ⟨h1, sub_left_injective (smul_right_injective _ (hs1 t ht).1.ne'
          (add_left_cancel h2))⟩)
      (W := {x : M × ℝ | x.2 ∈ Ioo (0 : ℝ) 1})
      (isOpen_Ioo.preimage continuous_snd) (fun t ht c q hq => hin c _ (hin1 _ (hs1 t ht) q hq))
  -- then the small squares turn in the charts
  set O : Set (ℝ × ℝ) := Metric.ball m 1 with hO
  have hO1 : unitSquare ⊆ O := fun q ⟨⟨q1, q2⟩, q3, q4⟩ => by
    rw [hO, Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_lt_iff, abs_lt, abs_lt]
    simp only [hm, Prod.fst_sub, Prod.snd_sub]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hsmall : ∀ q ∈ O, dist (m + r • (q - m)) m < ε := fun q hq => by
    rw [hO, Metric.mem_ball, dist_eq_norm] at hq
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [min_le_left ε (1 / 2), norm_nonneg (q - m)]
  set g : ι → ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun c z =>
    f c m + A c z.1 (f c (m + r • (z.2 - m)) - f c m) with hg
  have hgs : ∀ c, ContDiffOn ℝ ∞ (g c) (univ ×ˢ O) := fun c => by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => f c (m + r • (z.2 - m))) (univ ×ˢ O) :=
      (hfs c).comp (ContDiff.contDiffOn (by fun_prop)) fun z hz => (hball (hsmall _ hz.2) c).1
    exact contDiffOn_const.add (((hA c).comp contDiff_fst).contDiffOn.clm_apply
      (h1.sub contDiffOn_const))
  have hgR : ∀ c, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ O, g c z ∈ R c := fun c z hz =>
    (hball (hsmall _ hz.2) c).2.1 z.1 hz.1
  have hgd : ∀ c t, ∀ q ∈ O, HasFDerivAt (fun p => g c (t, p)) ((A c t).comp
      ((fderiv ℝ (f c) (m + r • (q - m))).comp (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) q :=
    fun c t q hq => by
      have h1 : HasFDerivAt (f c) (fderiv ℝ (f c) (m + r • (q - m))) (m + r • (q - m)) :=
        (((hfs c).contDiffAt ((hDo c).mem_nhds (hball (hsmall _ hq) c).1)).differentiableAt
          (by simp)).hasFDerivAt
      have h2 := (HasFDerivAt.comp (f := fun p => m + r • (p - m)) q h1
        (hlin r q)).sub_const (f c m)
      exact (HasFDerivAt.comp (g := A c t) (f := fun p => f c (m + r • (p - m)) - f c m) q
        (A c t).hasFDerivAt h2).const_add (f c m)
  obtain ⟨Ψ, τ, hΨ, -, hΨ0, ⟨C', hC', hCW', hCfix'⟩, -, -, hτ1, -, hfol'⟩ :=
    exists_isotopy_of_squares_surface (κ := fun c z => (χ c).symm (g c z)) Metric.isOpen_ball hO1
      (fun c => (contMDiffOn_extChartAt_symm (I := J) (κ c m)).comp
        ((hgs c).mono (prod_mono (subset_univ _) Subset.rfl)).contMDiffOn
        fun z hz => (hgR c z hz).1.1)
      (fun t ht c q hq => by
        have h1 := hgR c (t, q) ⟨ht, hO1 hq⟩
        have hu := hfi c _ (hin1 r ⟨hr0, by linarith⟩ q hq) (hball (hsmall _ (hO1 hq)) c).1
        have h2 := hgd c t q (hO1 hq)
        have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := J) h1.1.1
        rw [J.range_eq_univ, mfderivWithin_univ] at h3
        rw [show (fun p => (χ c).symm (g c (t, p))) = (χ c).symm ∘ fun p => g c (t, p) from rfl,
          mfderiv_comp q ?_ h2.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h2.fderiv]
        · exact h3.injective.comp ((hAi c t).comp (hu.comp (hlinj r hr0.ne')))
        · exact ((contMDiffOn_extChartAt_symm (I := J) (κ c m)).contMDiffAt
            ((isOpen_extChartAt_target (I := J) (κ c m)).mem_nhds h1.1.1)).mdifferentiableAt
              (n := ∞) (by simp))
      (fun t ht c c' q hq q' hq' h => by
        have h1 := hgR c (t, q) ⟨ht, hO1 hq⟩
        have h2 := hgR c' (t, q') ⟨ht, hO1 hq'⟩
        obtain rfl : c = c' := by
          by_contra hne
          have h3 : κ c m ≠ κ c' m := fun he => hne (hinj c c' m hms m hms he).1
          exact (hNd ⟨c, rfl⟩ ⟨c', rfl⟩ h3).le_bot
            ⟨h1.1.2, (congrArg (· ∈ N (κ c' m)) h).mpr h2.1.2⟩
        have h3 : g c (t, q) = g c (t, q') := (χ c).symm.injOn h1.1.1 h2.1.1 h
        have h4 := sub_left_injective (hAi c t (add_left_cancel h3))
        have h5 := (χ c).injOn (hball (hsmall _ (hO1 hq)) c).1 (hball (hsmall _ (hO1 hq')) c).1 h4
        have h6 := (hinj c c _ (hin1 r ⟨hr0, by linarith⟩ q hq) _
          (hin1 r ⟨hr0, by linarith⟩ q' hq') h5).2
        exact ⟨rfl, sub_left_injective (smul_right_injective _ hr0.ne' (add_left_cancel h6))⟩)
      (W := {x : M × ℝ | x.2 ∈ Ioo (0 : ℝ) 1}) (isOpen_Ioo.preimage continuous_snd)
      (fun t ht c q hq => (hgR c (t, q) ⟨ht, hO1 hq⟩).2)
  obtain ⟨η, hη, hηC⟩ := (hC.union hC').exists_forall_le' (f := fun x : M × ℝ => min x.2 (1 - x.2))
    (continuous_snd.min (continuous_const.sub continuous_snd)).continuousOn (a := 0) fun x hx =>
      lt_min (hx.elim (fun h => (hCW h).1) fun h => (hCW' h).1)
        (sub_pos.2 (hx.elim (fun h => (hCW h).2) fun h => (hCW' h).2))
  have hout : ∀ x : M × ℝ, x.2 ∉ Icc η (1 - η) → x ∉ C ∪ C' := fun x hx h =>
    hx ⟨(hηC x h).trans (min_le_left _ _), by linarith [(hηC x h).trans (min_le_right _ _)]⟩
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × M × ℝ => Ψ p.1 (Φ p.1 p.2) :=
    hΨ.comp (contMDiff_fst.prodMk hΦ)
  refine ⟨fun t x => Ψ t (Φ t x), η, hη, hG, fun t => (Ψ t).injective.comp (Φ t).injective,
    fun t x => ((Φ t).trans (Ψ t)).mfderivToContinuousLinearEquiv (by simp) x |>.injective,
    fun t x hx => ?_, fun x => ?_, fun c q hq => ?_⟩
  · show Ψ t (Φ t x) = x
    rw [hCfix t x fun h => hout x hx (.inl h), hCfix' t x fun h => hout x hx (.inr h)]
  · show Ψ 0 (Φ 0 x) = x
    rw [hΦ0, hΨ0]
  · have hq' := hO1 hq
    have h1 : HasFDerivAt (fun p => (g c (1, p)).2) _ q :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp q (hgd c 1 q hq')
    have h2 : DifferentiableAt ℝ (fun p => (Ψ 1 (Φ 1 (κ c p))).2) q :=
      (((hG.comp (contMDiff_const.prodMk contMDiff_id)).comp (hκ c)).mdifferentiableAt
        (by simp)).snd.differentiableAt
    show 0 < fderiv ℝ (fun p => (Ψ 1 (Φ 1 (κ c p))).2) q (0, 1)
    rw [fderiv_eq_of_eqOn_square h2 h1.differentiableAt (fun p hp => ?_) hq, h1.fderiv]
    · have h3 := (hball (hsmall _ hq') c).2.2
      have h4 : (A c 1 (fderiv ℝ (f c) (m + r • (q - m)) (r • ((0 : ℝ), (1 : ℝ))))).2 =
          r * (A c 1 (fderiv ℝ (f c) (m + r • (q - m)) (0, 1))).2 := by
        rw [map_smul, map_smul]
        rfl
      exact (mul_pos hr0 h3).trans_eq h4.symm
    · have h3 := hfol 1 c p hp
      have h4 := hfol' 1 c p hp
      simp only [hσ1, hτ1, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul, sub_sub_cancel,
        hg, hA0, ContinuousLinearMap.id_apply] at h3 h4
      have h5 : (χ c).symm (f c (m + r • (p - m))) = κ c (m + r • (p - m)) :=
        (χ c).left_inv (hball (hsmall _ (hO1 hp)) c).1
      show (Ψ 1 (Φ 1 (κ c p))).2 = (g c (1, p)).2
      rw [h3, ← h5, h4]
      rfl

end Published2.Links.SkeinCategory
