/-
The Coulomb gauge of one-forms near a point of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GapEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NearPrimitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize

/-!
# The Coulomb gauge near a point

Near each point of a framed four-manifold a smooth one-form differs by the differential of a smooth
function from a one-form without divergence which its exterior derivative bounds in `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_gap_near`: a potential which vanishes near a point and has a
  gap.
* `FurtherProofs.MonopoleKnot.exists_coulomb_near`: the Coulomb gauge.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- A smooth function with compact support which vanishes at a point with derivative one along a
field of the frame. -/
private theorem exists_frameDeriv_eq_one (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 4) (x : M) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧ g x = 0 ∧ frameDeriv e i g x = 1 := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (V := E)
    (x := e i x) ((he.linearIndependent (mem_univ x)).ne_zero i)
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  set h : M → ℝ := fun y => ℓ (extChartAt I x y - extChartAt I x x)
  have hh : ContMDiffOn I 𝓘(ℝ) ∞ h (chartAt H x).source :=
    (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt
  have h1 : HasMFDerivAt I 𝓘(ℝ) h x (ℓ.comp (tangentCoordChange I x x x) : E →L[ℝ] ℝ) := by
    have h2 := hasMFDerivAt_extChartAt (I := I) (mem_chart_source H x)
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source H x)] at h2
    exact (ℓ.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).hasMFDerivAt.comp x h2
  have h2 : (fun y => f y • h y) =ᶠ[𝓝 x] h := by
    filter_upwards [f.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
  refine ⟨fun y => f y • h y, f.contMDiff_smul hh, f.hasCompactSupport.smul_right, ?_, ?_⟩
  · simp [h]
  · refine (congrArg (fun L : E →L[ℝ] ℝ => L (e i x)) (h2.mfderiv_eq.trans h1.mfderiv)).trans ?_
    exact (congrArg ℓ (tangentCoordChange_self (mem_extChartAt_source x))).trans hℓ

/-- **A potential with a gap** which vanishes near a point. -/
theorem exists_gap_near [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (x : M) :
    ∃ (m : M → ℝ) (C K : ℝ), ContMDiff I 𝓘(ℝ) ∞ m ∧ (∀ y, 0 ≤ m y) ∧ (∀ y, m y ≤ C) ∧
      (∀ᶠ y in 𝓝 x, m y = 0) ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        ∫ y, φ y ^ 2 ∂frameVolume e ≤
          K * ∫ y, ∑ i, frameDeriv e i φ y ^ 2 + m y * φ y ^ 2 ∂frameVolume e := by
  obtain ⟨g, hg, hgc, hgx, hdg⟩ := exists_frameDeriv_eq_one he 0 x
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set q : M → ℝ := fun y => frameDeriv e 0 g y + frameDivergence he 0 y * g y - g y ^ 2
  have hqc : Continuous q := ((contMDiff_frameDeriv (hei 0) hg).continuous.add
    ((continuous_frameDivergence he 0).mul hg.continuous)).sub (hg.continuous.pow 2)
  have hqs : HasCompactSupport q := HasCompactSupport.intro hgc fun y hy => by
    simp only [q, frameDeriv_eq_zero_of_notMem_tsupport _ _ hy, image_eq_zero_of_notMem_tsupport hy]
    ring
  obtain ⟨B, hB⟩ := hqs.exists_bound_of_continuous hqc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hN : {y | 1 / 2 < q y} ∈ 𝓝 x := (isOpen_lt continuous_const hqc).mem_nhds (by
    simp only [mem_ofPred_eq, q, hdg, hgx]
    norm_num)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hN
  set m : M → ℝ := fun y => (B + 1) * (1 - χ y)
  have hm : ContMDiff I 𝓘(ℝ) ∞ m := contMDiff_const.mul (contMDiff_const.sub χ.contMDiff)
  have hqm : ∀ y, 1 / 2 ≤ q y + m y := fun y => by
    have h1 : 0 ≤ m y := mul_nonneg (by linarith) (by linarith [χ.le_one (x := y)])
    by_cases hy : y ∈ tsupport χ
    · have h2 : 1 / 2 < q y := hχ hy
      linarith
    · have h2 := (abs_le.1 (hB y)).1
      simp only [m, image_eq_zero_of_notMem_tsupport hy]
      linarith
  refine ⟨m, B + 1, (1 / 2)⁻¹, hm,
    fun y => mul_nonneg (by linarith) (by linarith [χ.le_one (x := y)]),
    fun y => mul_le_of_le_one_right (by linarith) (by linarith [χ.nonneg (x := y)]), ?_,
    fun φ hφ hφc => integral_sq_le_of_forall_le he 0 hg hm (by norm_num) hqm hφ hφc⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  simp [m, hy]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The interior estimate for one-forms without divergence.** -/
theorem exists_sobolevSize_le_near (he : IsLocalFrameOn I E ∞ e univ) {x : M} {N : Set M}
    (hN : N ∈ 𝓝 x) : ∃ U ∈ 𝓝 x, U ⊆ N ∧ ∃ C : ℝ≥0, ∀ b : Fin 4 → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (b i)) →
      (∀ y ∈ N, ∑ i, (frameDeriv e i (b i) y + frameDivergence he i y * b i y) = 0) →
        ∑ i, sobolevSize e U 1 (b i) ≤
          C * (∑ i, eLpNorm (b i) 2 ((frameVolume e).restrict N) +
            ∑ i, ∑ j, eLpNorm (fun z => frameDeriv e i (b j) z - frameDeriv e j (b i) z -
              ∑ k, structureFunction he i j k z * b k z) 2 ((frameVolume e).restrict N)) := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hN
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hK : IsCompact (tsupport χ) := χ.hasCompactSupport
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, ∀ y ∈ tsupport χ, ∀ i j k, |structureFunction he i j k y| ≤ N₀ := by
    have hc : Continuous fun y i j k => structureFunction he i j k y :=
      continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
        (contMDiff_structureFunction he i j k).continuous
    obtain ⟨N₀, h⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨N₀, fun y hy i j k => ((norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans
      (norm_le_pi_norm (fun i j k => structureFunction he i j k y) i))).trans (h y hy)⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ i y, |frameDeriv e i χ y| ≤ D := by
    have hc : Continuous fun y i => frameDeriv e i χ y :=
      continuous_pi fun i => (contMDiff_frameDeriv (hei i) hχs).continuous
    obtain ⟨D, h⟩ := (HasCompactSupport.intro hK fun y hy => funext fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i hy).exists_bound_of_continuous hc
    exact ⟨D.toNNReal, fun i y => ((norm_le_pi_norm (fun i => frameDeriv e i χ y) i).trans
      (h y)).trans (Real.le_coe_toNNReal D)⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (WithLp 2 (FormSpace × FormSpace)) zero_le_one
  obtain ⟨L, hL⟩ := exists_eLpNorm_frameDeriv_le he
    (fun i p q => doubleSymbol_skew deformationSymbol i p q)
    (fun i j p => doubleSymbol_anticomm isDiracSymbol_deformationSymbol i j p) hv hN₀
  have hU1 (y : M) (hy : y ∈ interior {y | χ y = 1}) : χ y = 1 :=
    interior_subset (s := {y | χ y = 1}) hy
  have hU : interior {y | χ y = 1} ⊆ N := fun y hy => hχ (subset_tsupport _ (by
    rw [Function.mem_support, hU1 y hy]
    exact one_ne_zero))
  refine ⟨interior {y | χ y = 1}, interior_mem_nhds.2 χ.eventuallyEq_one, hU,
    1 + 16 * (L * (1 + 33 * D)), fun b hb hdb => ?_⟩
  set u : Fin 4 → M → ℝ := fun i y => χ y * b i y
  have hu (i : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ (u i) := hχs.mul (hb i)
  have huK (i : Fin 4) : tsupport (u i) ⊆ tsupport χ := tsupport_mul_subset_left
  have huc (i : Fin 4) : HasCompactSupport (u i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (huK i)
  have hdu (i j : Fin 4) (y : M) : frameDeriv e i (u j) y =
      χ y * frameDeriv e i (b j) y + frameDeriv e i χ y * b j y :=
    frameDeriv_fun_mul _ _ (hχs.mdifferentiableAt (by simp)) ((hb j).mdifferentiableAt (by simp))
  have hKm : MeasurableSet (tsupport χ) := (isClosed_tsupport _).measurableSet
  set ν := (frameVolume e).restrict (tsupport χ)
  have hν {f : M → ℝ} : eLpNorm f 2 ν ≤ eLpNorm f 2 ((frameVolume e).restrict N) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hχ le_rfl)
  have hχ1 (y : M) : |χ y| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg (x := y)], χ.le_one⟩
  set B : Fin 4 → Fin 4 → M → ℝ := fun i j z => frameDeriv e i (b j) z - frameDeriv e j (b i) z -
    ∑ k, structureFunction he i j k z * b k z
  set β := ∑ i, eLpNorm (b i) 2 ((frameVolume e).restrict N)
  have hβ (i : Fin 4) : eLpNorm (b i) 2 ν ≤ β := hν.trans (Finset.single_le_sum
    (f := fun i => eLpNorm (b i) 2 ((frameVolume e).restrict N)) (fun _ _ => zero_le)
      (Finset.mem_univ i))
  have hr {f : M → ℝ} (hf : ∀ y ∉ tsupport χ, f y = 0) :
      eLpNorm f 2 (frameVolume e) = eLpNorm f 2 ν :=
    (eLpNorm_restrict_eq_of_support_subset fun y hy => by
      by_contra h
      exact hy (hf y h)).symm
  have n1 (i : Fin 4) : eLpNorm (u i) 2 (frameVolume e) ≤
      eLpNorm (b i) 2 ((frameVolume e).restrict N) := by
    rw [hr fun y hy => by simp [u, image_eq_zero_of_notMem_tsupport hy]]
    refine (eLpNorm_mono fun y => ?_).trans hν
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have n2 : eLpNorm (fun y => ∑ i, (frameDeriv e i (u i) y + frameDivergence he i y * u i y)) 2
      (frameVolume e) ≤ D * β := by
    rw [hr fun y hy => by
      simp [hdu, u, image_eq_zero_of_notMem_tsupport hy,
        frameDeriv_eq_zero_of_notMem_tsupport _ _ hy]]
    refine (eLpNorm_le_sum_of_ae (s := Finset.univ) (g := b) (C := fun _ => D)
      (fun i _ => (hb i).continuous.aestronglyMeasurable)
      ((ae_restrict_mem hKm).mono fun y hy => ?_)).trans
        ((Finset.sum_le_sum fun i _ => mul_le_mul' le_rfl hν).trans_eq (Finset.mul_sum _ _ _).symm)
    have h1 : ∑ i, (frameDeriv e i (u i) y + frameDivergence he i y * u i y) =
        ∑ i, frameDeriv e i χ y * b i y := by
      have h2 : ∀ i, frameDeriv e i (u i) y + frameDivergence he i y * u i y =
          χ y * (frameDeriv e i (b i) y + frameDivergence he i y * b i y) +
            frameDeriv e i χ y * b i y := fun i => by
        rw [hdu]
        ring
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.mul_sum,
        hdb y (hχ hy), mul_zero, zero_add]
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hD i y) (norm_nonneg _)
  have n3 (i j : Fin 4) : eLpNorm (fun y => frameDeriv e i (u j) y - frameDeriv e j (u i) y -
      ∑ k, structureFunction he i j k y * u k y) 2 (frameVolume e) ≤
        eLpNorm (B i j) 2 ((frameVolume e).restrict N) + 2 * D * β := by
    rw [hr fun y hy => by
      simp [hdu, u, image_eq_zero_of_notMem_tsupport hy,
        frameDeriv_eq_zero_of_notMem_tsupport _ _ hy]]
    refine (eLpNorm_le_sum_of_ae (s := Finset.univ) (g := ![B i j, b j, b i]) (C := ![1, D, D])
      (fun k _ => ?_) (ae_of_all _ fun y => ?_)).trans ?_
    · fin_cases k
      exacts [(((contMDiff_frameDeriv (hei _) (hb _)).continuous.sub
        (contMDiff_frameDeriv (hei _) (hb _)).continuous).sub (continuous_finsetSum _ fun k _ =>
          (contMDiff_structureFunction he _ _ k).continuous.mul
            (hb k).continuous)).aestronglyMeasurable, (hb j).continuous.aestronglyMeasurable,
        (hb i).continuous.aestronglyMeasurable]
    · have h1 : frameDeriv e i (u j) y - frameDeriv e j (u i) y -
          ∑ k, structureFunction he i j k y * u k y =
            χ y * B i j y + frameDeriv e i χ y * b j y - frameDeriv e j χ y * b i y := by
        have h2 : ∑ k, structureFunction he i j k y * u k y =
            χ y * ∑ k, structureFunction he i j k y * b k y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h2, hdu, hdu]
        ring
      rw [h1]
      simp only [Fin.sum_univ_three, Matrix.cons_val, NNReal.coe_one, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hD i y) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hD j y) (norm_nonneg _)
    · simp only [Fin.sum_univ_three, Matrix.cons_val, ENNReal.coe_one, one_mul]
      refine (add_le_add (add_le_add hν (mul_le_mul' le_rfl (hβ j)))
        (mul_le_mul' le_rfl (hβ i))).trans (le_of_eq ?_)
      ring
  set δ := ∑ i, ∑ j, eLpNorm (B i j) 2 ((frameVolume e).restrict N)
  have n4 (i j : Fin 4) : eLpNorm (frameDeriv e i (u j)) 2 (frameVolume e) ≤
      L * ((1 + 33 * D) * (β + δ)) := by
    refine (hL u hu huc huK i j).trans (mul_le_mul' le_rfl ((add_le_add (add_le_add
      (Finset.sum_le_sum fun i _ => n1 i) n2) (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => n3 i j)).trans ?_))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    calc β + D * β + (δ + 4 * (4 * (2 * D * β))) ≤ β + D * β + (δ + 4 * (4 * (2 * D * β))) +
          33 * D * δ := le_self_add
      _ = _ := by ring
  have n5 (i : Fin 4) : sobolevSize e (interior {y | χ y = 1}) 1 (b i) ≤
      eLpNorm (b i) 2 ((frameVolume e).restrict N) + 4 * (L * ((1 + 33 * D) * (β + δ))) := by
    rw [sobolevSize_congr (g := u i) isOpen_interior fun y hy => by simp [u, hU1 y hy]]
    refine (sobolevSize_mono (subset_univ _)).trans ?_
    simp only [sobolevSize_succ, sobolevSize_zero, Measure.restrict_univ]
    refine add_le_add (n1 i) ((Finset.sum_le_sum fun j _ => n4 j i).trans_eq ?_)
    simp
  refine (Finset.sum_le_sum fun i _ => n5 i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  push_cast
  calc β + 4 * (4 * (L * ((1 + 33 * D) * (β + δ)))) ≤
        β + 4 * (4 * (L * ((1 + 33 * D) * (β + δ)))) + δ := le_self_add
    _ = _ := by ring

/-- **The Coulomb gauge near a point.** -/
theorem exists_coulomb_near (he : IsLocalFrameOn I E ∞ e univ) (x : M) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ a : Fin 4 → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) →
      ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧
        (∀ y ∈ U, ∑ i, (frameDeriv e i (fun z => a i z - frameDeriv e i θ z) y +
          frameDivergence he i y * (a i y - frameDeriv e i θ y)) = 0) ∧
        ∑ i, sobolevSize e U 1 (fun z => a i z - frameDeriv e i θ z) ≤
          C * ∑ i, ∑ j, eLpNorm (fun z => frameDeriv e i (a j) z - frameDeriv e j (a i) z -
            ∑ k, structureFunction he i j k z * a k z) 2 ((frameVolume e).restrict O) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  obtain ⟨V, hV, C₁, hC₁⟩ := exists_primitive_near he x hO
  obtain ⟨m, C, K, hm, hm0, hmC, hmx, hgap⟩ := exists_gap_near he x
  obtain ⟨L, hL⟩ := exists_solution_of_gap he hm hm0 hmC hgap
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hV
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hN : interior ({y | χ y = 1 ∧ m y = 0} ∩ (V ∩ O)) ∈ 𝓝 x :=
    interior_mem_nhds.2 (inter_mem (χ.eventuallyEq_one.and hmx) (inter_mem hV hO))
  set N := interior ({y | χ y = 1 ∧ m y = 0} ∩ (V ∩ O))
  have hNs (y : M) (hy : y ∈ N) : (χ y = 1 ∧ m y = 0) ∧ y ∈ V ∧ y ∈ O :=
    interior_subset (s := {y | χ y = 1 ∧ m y = 0} ∩ (V ∩ O)) hy
  obtain ⟨U, hU, hUN, C₂, hC₂⟩ := exists_sobolevSize_le_near he hN
  refine ⟨U, hU, C₂ * (4 * C₁ + 4 * (L * (4 * C₁)) + 1), fun a ha => ?_⟩
  obtain ⟨γ, hγ, hγa⟩ := hC₁ a ha
  set c : Fin 4 → M → ℝ := fun i y => χ y * (a i y - frameDeriv e i γ y)
  have hfd {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (i : Fin 4) :
      ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i f) := contMDiff_frameDeriv (hei i) hf
  have hc (i : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ (c i) := hχs.mul ((ha i).sub (hfd hγ i))
  have hcc (i : Fin 4) : HasCompactSupport (c i) := χ.hasCompactSupport.mul_right
  obtain ⟨ξ, hξ, -, hξd, hξe⟩ := hL (fun _ => 0) c contMDiff_const hc MemLp.zero
    fun i => (hc i).continuous.memLp_of_hasCompactSupport (hcc i)
  have hθ : ContMDiff I 𝓘(ℝ) ∞ fun y => γ y + ξ y := hγ.add hξ
  have hdθ (i : Fin 4) (y : M) : frameDeriv e i (fun y => γ y + ξ y) y =
      frameDeriv e i γ y + frameDeriv e i ξ y :=
    frameDeriv_fun_add e i (hγ.mdifferentiableAt (by simp)) (hξ.mdifferentiableAt (by simp))
  set θ : M → ℝ := fun y => γ y + ξ y
  set b : Fin 4 → M → ℝ := fun i z => a i z - frameDeriv e i θ z
  have hb (i : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ (b i) := (ha i).sub (hfd hθ i)
  have hbc (i : Fin 4) (y : M) (hy : y ∈ N) : b i y = c i y - frameDeriv e i ξ y := by
    simp only [b, c, hdθ, (hNs y hy).1.1]
    ring
  have hdb (y : M) (hy : y ∈ N) :
      ∑ i, (frameDeriv e i (b i) y + frameDivergence he i y * b i y) = 0 := by
    have h1 (i : Fin 4) : frameDeriv e i (b i) y =
        frameDeriv e i (fun z => c i z - frameDeriv e i ξ z) y := by
      have h2 : b i =ᶠ[𝓝 y] fun z => c i z - frameDeriv e i ξ z :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hy) (hbc i)
      exact congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e i y)) h2.mfderiv_eq
    have h2 := hξe y
    rw [(hNs y hy).1.2, zero_mul, add_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [h1, hbc i y hy]
  set F : Fin 4 → Fin 4 → M → ℝ := fun i j z => frameDeriv e i (a j) z - frameDeriv e j (a i) z -
    ∑ k, structureFunction he i j k z * a k z
  have hF (i j : Fin 4) : (fun z => frameDeriv e i (b j) z - frameDeriv e j (b i) z -
      ∑ k, structureFunction he i j k z * b k z) = F i j := funext fun z => by
    have h1 (i j : Fin 4) : frameDeriv e i (a j) z =
        frameDeriv e i (b j) z + frameDeriv e i (frameDeriv e j θ) z := by
      rw [← frameDeriv_fun_add e i ((hb j).mdifferentiableAt (by simp))
        ((hfd hθ j).mdifferentiableAt (by simp))]
      simp only [b, sub_add_cancel]
    have h2 := frameDeriv_frameDeriv_sub he i j hθ z
    simp only [smul_eq_mul] at h2
    simp only [F, h1 i j, h1 j i]
    have h3 : ∑ k, structureFunction he i j k z * a k z =
        ∑ k, structureFunction he i j k z * b k z +
          ∑ k, structureFunction he i j k z * frameDeriv e k θ z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [b]; ring
    rw [h3]
    linear_combination -h2
  set S := ∑ i, ∑ j, eLpNorm (F i j) 2 ((frameVolume e).restrict O)
  have n1 (i : Fin 4) : eLpNorm (c i) 2 (frameVolume e) ≤ C₁ * S := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := tsupport χ) fun y hy => by
      by_contra h
      exact hy (by simp [c, image_eq_zero_of_notMem_tsupport h])]
    refine ((eLpNorm_mono fun y => ?_).trans (eLpNorm_mono_measure _
      (Measure.restrict_mono hχ le_rfl))).trans (hγa i)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.2 ⟨by linarith [χ.nonneg (x := y)], χ.le_one⟩)
  have n2 (i : Fin 4) : eLpNorm (frameDeriv e i ξ) 2 (frameVolume e) ≤ L * (4 * (C₁ * S)) := by
    refine (hξd i).trans (mul_le_mul' le_rfl ?_)
    rw [eLpNorm_zero', zero_add]
    exact (Finset.sum_le_sum fun i _ => n1 i).trans_eq (by simp)
  have n3 (i : Fin 4) : eLpNorm (b i) 2 ((frameVolume e).restrict N) ≤
      C₁ * S + L * (4 * (C₁ * S)) := by
    have h1 : b i = (fun z => a i z - frameDeriv e i γ z) - frameDeriv e i ξ := funext fun z => by
      simp only [b, hdθ, Pi.sub_apply]
      ring
    rw [h1]
    refine (eLpNorm_sub_le ((ha i).sub (hfd hγ i)).continuous.aestronglyMeasurable
      (hfd hξ i).continuous.aestronglyMeasurable one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy => (hNs y hy).2.1)
        le_rfl)).trans (hγa i)
    · exact (eLpNorm_restrict_le _ _ _ _).trans (n2 i)
  refine ⟨θ, hθ, fun y hy => hdb y (hUN hy), (hC₂ b hb hdb).trans ?_⟩
  simp only [hF]
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((add_le_add (Finset.sum_le_sum fun i _ => n3 i)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => eLpNorm_mono_measure _
      (Measure.restrict_mono (fun y hy => (hNs y hy).2.2) le_rfl))).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast
  ring

end FurtherProofs.MonopoleKnot
