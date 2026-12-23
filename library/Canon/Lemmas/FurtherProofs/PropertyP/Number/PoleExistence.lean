/-
Approximate squares of distances on framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Pole

/-!
# Existence of poles

Near every point of a framed four-manifold there are poles with common constants: in a chart the
square of the norm of the coordinates which are orthonormal at the pole, a cut-off keeping it large
elsewhere.  If the ends have translations, then the constants are common to all points.

## Main results

* `FurtherProofs.PropertyP.exists_nhds_isPole`: poles near a point.
* `FurtherProofs.PropertyP.IsPole.map`: poles are carried along by identifications of the frame.
* `FurtherProofs.PropertyP.HasTranslations.exists_isKernelFamily`: measures which behave like the
  fundamental solution.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Metric Module FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

/-- Gradient and Laplacian of the square norm near the origin of orthonormal coordinates. -/
theorem square_estimates {L : ℝ} (hL : 0 ≤ L) (y : EuclideanSpace ℝ (Fin 4))
    (h k : Fin 4 → EuclideanSpace ℝ (Fin 4)) (hy : ‖y‖ ≤ 1)
    (hh : ∀ i, ‖h i - EuclideanSpace.single i 1‖ ≤ L * ‖y‖) (hk : ∀ i, ‖k i‖ ≤ L) :
    |∑ i, (2 * ⟪y, h i⟫) ^ 2 - 4 * ‖y‖ ^ 2| ≤ 16 * L * (2 + L) * (‖y‖ ^ 2 * ‖y‖) ∧
      |∑ i, 2 * (‖h i‖ ^ 2 + ⟪y, k i⟫) - 8| ≤ 8 * (L * (2 + L) + L) * ‖y‖ := by
  have hn : 0 ≤ ‖y‖ := norm_nonneg y
  have hd : ∀ i, |⟪y, h i⟫ - y i| ≤ L * ‖y‖ ^ 2 := fun i => by
    have h1 : ⟪y, h i⟫ - y i = ⟪y, h i - EuclideanSpace.single i 1⟫ := by
      simp [inner_sub_right, EuclideanSpace.inner_single_right]
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hh i) hn).trans_eq ?_)
    ring
  have hyi : ∀ i, |y i| ≤ ‖y‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq y, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← EuclideanSpace.real_norm_sq_eq y]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_eq
      (b := ∑ _i : Fin 4, 4 * L * (2 + L) * (‖y‖ ^ 2 * ‖y‖)) (by simp; ring)
    rw [show (2 * ⟪y, h i⟫) ^ 2 - 4 * y i ^ 2 =
      4 * ((⟪y, h i⟫ - y i) * (⟪y, h i⟫ - y i + 2 * y i)) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |⟪y, h i⟫ - y i + 2 * y i| ≤ (2 + L) * ‖y‖ := by
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hn) hL
      have h4 : |2 * y i| ≤ 2 * ‖y‖ := by
        rw [abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (hyi i) zero_le_two
      linarith [abs_add_le (⟪y, h i⟫ - y i) (2 * y i), hd i]
    calc 4 * (|⟪y, h i⟫ - y i| * |⟪y, h i⟫ - y i + 2 * y i|)
        ≤ 4 * (L * ‖y‖ ^ 2 * ((2 + L) * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hd i) h2 (abs_nonneg _) (by positivity))
            zero_le_four
      _ = 4 * L * (2 + L) * (‖y‖ ^ 2 * ‖y‖) := by ring
  · rw [show (8 : ℝ) = ∑ _i : Fin 4, (2 : ℝ) by simp; norm_num, ← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_eq
      (b := ∑ _i : Fin 4, 2 * ((L * (2 + L) + L) * ‖y‖)) (by simp; ring)
    rw [show 2 * (‖h i‖ ^ 2 + ⟪y, k i⟫) - 2 = 2 * ((‖h i‖ - 1) * (‖h i‖ + 1) + ⟪y, k i⟫) by ring,
      abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) zero_le_two
    have h1 : |‖h i‖ - 1| ≤ L * ‖y‖ := by
      simpa using (abs_norm_sub_norm_le (h i) (EuclideanSpace.single i (1 : ℝ))).trans (hh i)
    have h2 : |‖h i‖ + 1| ≤ 2 + L := by
      rw [abs_of_nonneg (by positivity)]
      have := (abs_le.1 h1).2
      nlinarith
    rw [abs_mul]
    calc |‖h i‖ - 1| * |‖h i‖ + 1| + |⟪y, k i⟫|
        ≤ L * ‖y‖ * (2 + L) + ‖y‖ * L :=
          add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hk i) hn))
      _ = (L * (2 + L) + L) * ‖y‖ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **Orthonormal coordinates** at every point of a part of a chart: the linear maps which normalise
the chart there are bounded, and with them the derivatives along the frame are near the standard
basis. -/
theorem exists_coordinates (he : IsLocalFrameOn I E ∞ e univ) (p : M) {Q : Set E}
    (hQc : IsCompact Q) (hQv : Convex ℝ Q) (hQt : Q ⊆ (extChartAt I p).target) {Z : M → E}
    (hZ : ContMDiff I 𝓘(ℝ, E) ∞ Z)
    (hZφ : ∀ z ∈ Q, Z =ᶠ[𝓝 ((extChartAt I p).symm z)] extChartAt I p) :
    ∃ α β L : ℝ, 1 ≤ α ∧ 1 ≤ β ∧ 0 ≤ L ∧ ∀ z₀ ∈ Q,
      ∃ (B : EuclideanSpace ℝ (Fin 4) →L[ℝ] E) (P : E →L[ℝ] EuclideanSpace ℝ (Fin 4)),
        (∀ v, B (P v) = v) ∧ ‖P‖ ≤ β ∧ ‖B‖ ≤ α ∧ ∀ z ∈ Q, ∀ i,
          ‖P (frameDeriv e i Z ((extChartAt I p).symm z)) - EuclideanSpace.single i 1‖ ≤
              L * ‖P (z - z₀)‖ ∧
            ‖P (frameDeriv e i (frameDeriv e i Z) ((extChartAt I p).symm z) +
              frameDivergence he i ((extChartAt I p).symm z) •
                frameDeriv e i Z ((extChartAt I p).symm z))‖ ≤ L := by
  set φ := extChartAt I p
  have hei := fun i => contMDiff_totalSpace_of_isLocalFrameOn he i
  have hV := fun i => contMDiff_frameDeriv (hei i) hZ
  have hfr : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt (mem_univ p))).trans (by simp)
  obtain ⟨ℓ⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hfr])⟩
  set A : E → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun z =>
    ∑ i, (EuclideanSpace.proj i).smulRight (ℓ (frameDeriv e i Z (φ.symm z))) with hA
  have hVc : ∀ i, ContinuousOn (fun z => frameDeriv e i Z (φ.symm z)) Q := fun i =>
    (hV i).continuous.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hQt)
  have hAc : ContinuousOn A Q := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.proj i)).continuous.comp_continuousOn
        (ℓ.continuous.comp_continuousOn (hVc i))
  have hAu : ∀ z ∈ Q, IsUnit (A z) := fun z hz => by
    have hVm : ∀ i, frameDeriv e i Z (φ.symm z) =
        mfderiv I 𝓘(ℝ, E) φ (φ.symm z) (e i (φ.symm z)) := fun i =>
      DFunLike.congr_fun (hZφ z hz).mfderiv_eq (e i (φ.symm z))
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (A z) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hw' : ∑ i, w i • frameDeriv e i Z (φ.symm z) = 0 := ℓ.injective (by
        simpa [hA] using hw)
      have hsum : mfderiv I 𝓘(ℝ, E) φ (φ.symm z) (∑ i, w i • e i (φ.symm z)) = 0 := by
        simp only [map_sum, map_smul, ← hVm]
        exact hw'
      have hker := (isInvertible_mfderiv_extChartAt (φ.map_target (hQt hz))).bijective.injective
        (hsum.trans (map_zero _).symm)
      ext i
      exact Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (φ.symm z)))
        (fun i => w i) hker i
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (A z).toLinearMap) hinj⟩
  have hPc : ContinuousOn (fun z => Ring.inverse (A z)) Q := fun z hz => by
    obtain ⟨u, hu⟩ := hAu z hz
    have : ContinuousAt Ring.inverse (A z) := hu ▸ NormedRing.inverse_continuousAt u
    exact this.comp_continuousWithinAt (hAc z hz)
  obtain ⟨β, hβ⟩ := hQc.exists_bound_of_continuousOn hPc
  obtain ⟨α, hα⟩ := hQc.exists_bound_of_continuousOn hAc
  obtain ⟨b, hb⟩ := hQc.exists_bound_of_continuousOn
    (f := fun z i => frameDeriv e i (frameDeriv e i Z) (φ.symm z) +
      frameDivergence he i (φ.symm z) • frameDeriv e i Z (φ.symm z)) (continuousOn_pi.2 fun i =>
        ((contMDiff_frameDeriv (hei i) (hV i)).continuous.add
          ((continuous_frameDivergence he i).smul (hV i).continuous)).comp_continuousOn
            ((continuousOn_extChartAt_symm p).mono hQt))
  obtain ⟨Lip, hLip⟩ : ∃ Lip, LipschitzOnWith Lip (fun z i => frameDeriv e i Z (φ.symm z)) Q :=
    ContDiffOn.exists_lipschitzOnWith (n := 1) ((contDiffOn_pi.2 fun i =>
      (contMDiffOn_iff_contDiffOn.1 ((hV i).comp_contMDiffOn (contMDiffOn_extChartAt_symm p))).of_le
        (by simp)).mono hQt) one_ne_zero hQv hQc
  set β' := |β| * ‖(ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin 4))‖ + 1
  set α' := ‖(ℓ.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] E)‖ * |α| + 1
  refine ⟨α', β', β' * Lip * α' + β' * |b|, le_add_of_nonneg_left (by positivity),
    le_add_of_nonneg_left (by positivity), by positivity, fun z₀ hz₀ => ?_⟩
  set P := (Ring.inverse (A z₀)).comp (ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) with hP
  set B := (ℓ.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] E).comp (A z₀) with hB
  have hPB : ∀ v, P (B v) = v := fun v => by
    rw [hP, hB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, ℓ.apply_symm_apply]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hAu z₀ hz₀)) v
  have hBP : ∀ v, B (P v) = v := fun v => by
    refine (congrArg ℓ.symm (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hAu z₀ hz₀))
      (ℓ v))).trans (ℓ.symm_apply_apply v)
  have hPn : ‖P‖ ≤ β' := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right ((hβ z₀ hz₀).trans (le_abs_self β)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hBn : ‖B‖ ≤ α' := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left ((hα z₀ hz₀).trans (le_abs_self α)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  refine ⟨B, P, hBP, hPn, hBn, fun z hz i => ⟨?_, ?_⟩⟩
  · have hsingle : P (frameDeriv e i Z (φ.symm z₀)) = EuclideanSpace.single i 1 := by
      refine (congrArg P ?_).trans (hPB (EuclideanSpace.single i 1))
      rw [hB, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.eq_symm_apply]
      simp [hA]
    rw [← hsingle, ← map_sub]
    have h1 : ‖frameDeriv e i Z (φ.symm z) - frameDeriv e i Z (φ.symm z₀)‖ ≤ Lip * ‖z - z₀‖ := by
      have h4 := hLip.dist_le_mul z hz z₀ hz₀
      rw [dist_eq_norm, dist_eq_norm] at h4
      exact (norm_le_pi_norm _ i).trans h4
    have h2 : ‖z - z₀‖ ≤ α' * ‖P (z - z₀)‖ := by
      conv_lhs => rw [← hBP (z - z₀)]
      exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left h2 Lip.coe_nonneg
    refine ((P.le_opNorm _).trans (mul_le_mul hPn (h1.trans h3) (norm_nonneg _)
      (by positivity))).trans ?_
    have h4 : 0 ≤ β' * |b| * ‖P (z - z₀)‖ := by positivity
    linarith
  · refine ((P.le_opNorm _).trans (mul_le_mul hPn (((norm_le_pi_norm _ i).trans (hb z hz)).trans
      (le_abs_self b)) (norm_nonneg _) (by positivity))).trans ?_
    exact le_add_of_nonneg_left (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
/-- The derivatives of the square of the norm of a vector valued function. -/
theorem laplacian_norm_sq_vector (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {y : M → V} (hy : ContMDiff I 𝓘(ℝ, V) ∞ y)
    (x : M) : (∀ i, frameDeriv e i (fun z => ‖y z‖ ^ 2) x = 2 * ⟪y x, frameDeriv e i y x⟫) ∧
      laplacian he (fun z => ‖y z‖ ^ 2) x = ∑ i, 2 * (‖frameDeriv e i y x‖ ^ 2 +
        ⟪y x, frameDeriv e i (frameDeriv e i y) x +
          frameDivergence he i x • frameDeriv e i y x⟫) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hy' := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hy
  have h1 : ∀ i, frameDeriv e i (fun z => ‖y z‖ ^ 2) = fun z => 2 * ⟪y z, frameDeriv e i y z⟫ :=
    fun i => funext fun z => by
      simp only [← real_inner_self_eq_norm_sq]
      refine (frameDeriv_fun_bilin e i (innerSL ℝ) (hy.mdifferentiableAt hd)
        (hy.mdifferentiableAt hd)).trans ?_
      rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_comm (y z)]
      ring
  have h2 : ∀ i, frameDeriv e i (fun z => 2 * ⟪y z, frameDeriv e i y z⟫) x =
      2 * (‖frameDeriv e i y x‖ ^ 2 + ⟪y x, frameDeriv e i (frameDeriv e i y) x⟫) := fun i => by
    refine (frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((contMDiff_bilin (innerSL ℝ) hy (hy' i)).mdifferentiableAt (x := x) hd)).trans ?_
    have h3 := frameDeriv_fun_bilin e i (innerSL ℝ) (hy.mdifferentiableAt (x := x) hd)
      ((hy' i).mdifferentiableAt hd)
    rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq] at h3
    exact congrArg (2 * ·) h3
  refine ⟨fun i => by rw [h1], Finset.sum_congr rfl fun i _ => ?_⟩
  rw [h1, h2, inner_add_right, inner_smul_right]
  ring

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume of the part of a compact set of a chart over a ball is comparable to the fourth power
of the radius. -/
theorem exists_chart_ball_bounds (he : IsLocalFrameOn I E ∞ e univ) (p : M) {Q : Set E}
    (hQ : IsCompact Q) (hQt : Q ⊆ (extChartAt I p).target) : ∃ m U : ℝ, 0 < m ∧ 0 ≤ U ∧
      ∀ z₀ δ, 0 ≤ δ → ∀ S, MeasurableSet S →
        (closedBall z₀ δ ⊆ Q ∩ (extChartAt I p).symm ⁻¹' S →
          ENNReal.ofReal (m * δ ^ 4) ≤ frameVolume e S) ∧
        ((∀ x ∈ S, x ∈ (extChartAt I p).source ∧ extChartAt I p x ∈ Q ∩ closedBall z₀ δ) →
          frameVolume e S ≤ ENNReal.ofReal (U * δ ^ 4)) := by
  set μ := (finBasis ℝ E).addHaar
  set φ := extChartAt I p
  have hfr : finrank ℝ E = 4 := (finrank_eq_card_basis (he.toBasisAt (mem_univ p))).trans (by simp)
  have hg := (contDiffOn_toReal_chartDensity he p).continuousOn.mono hQt
  obtain ⟨d, hd0, hdQ⟩ := hQ.exists_forall_le' (a := (0 : ℝ)) hg
    fun z hz => toReal_chartDensity_pos he p (hQt hz)
  obtain ⟨U₀, hU₀⟩ := hQ.exists_bound_of_continuousOn hg
  have hb0 : 0 < (μ (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ z₀ δ, 0 ≤ δ →
      μ (closedBall z₀ δ) = ENNReal.ofReal ((μ (ball 0 1)).toReal * δ ^ 4) := fun z₀ δ hδ => by
    rw [Measure.addHaar_closedBall μ z₀ hδ, hfr, mul_comm _ (δ ^ 4),
      ENNReal.ofReal_mul (pow_nonneg hδ 4), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine ⟨d * (μ (ball 0 1)).toReal, |U₀| * (μ (ball 0 1)).toReal, mul_pos hd0 hb0,
    by positivity, fun z₀ δ hδ S hS => ⟨fun hsub => ?_, fun hsup => ?_⟩⟩
  · calc ENNReal.ofReal (d * (μ (ball 0 1)).toReal * δ ^ 4)
        = ∫⁻ _ in closedBall z₀ δ, ENNReal.ofReal d ∂μ := by
          rw [setLIntegral_const, hball z₀ δ hδ, mul_assoc, ENNReal.ofReal_mul hd0.le]
      _ ≤ ∫⁻ z in closedBall z₀ δ, chartDensity e p z ∂μ :=
          setLIntegral_mono' measurableSet_closedBall fun z hz =>
            (ENNReal.ofReal_le_iff_le_toReal
              (chartDensity_ne_top he p (hQt (hsub hz).1))).2 (hdQ z (hsub hz).1)
      _ ≤ ∫⁻ z in φ.target ∩ φ.symm ⁻¹' S, chartDensity e p z ∂μ :=
          lintegral_mono_set fun z hz => ⟨hQt (hsub hz).1, (hsub hz).2⟩
      _ = chartVolume e p S := (chartVolume_apply e p hS).symm
      _ ≤ _ := Measure.le_iff'.1 (le_iSup (fun x => chartVolume e x) p) _
  have hzS : ∀ z ∈ φ.target ∩ φ.symm ⁻¹' S, z ∈ Q ∩ closedBall z₀ δ := fun z hz => by
    simpa [φ.right_inv hz.1] using (hsup _ hz.2).2
  rw [frameVolume_apply_of_subset e p hS (fun x hx => by
    simpa [φ, extChartAt_source] using (hsup x hx).1), chartVolume_apply e p hS]
  calc ∫⁻ z in φ.target ∩ φ.symm ⁻¹' S, chartDensity e p z ∂μ
      ≤ ∫⁻ _ in φ.target ∩ φ.symm ⁻¹' S, ENNReal.ofReal |U₀| ∂μ :=
        setLIntegral_mono measurable_const fun z hz => by
          rw [← ENNReal.ofReal_toReal (chartDensity_ne_top he p hz.1)]
          exact ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans ((hU₀ z (hzS z hz).1).trans (le_abs_self U₀)))
    _ ≤ ENNReal.ofReal |U₀| * μ (closedBall z₀ δ) := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl (measure_mono fun z hz => (hzS z hz).2)
    _ = _ := by rw [hball z₀ δ hδ, ← ENNReal.ofReal_mul (abs_nonneg U₀), mul_assoc]

/-- **Near every point there are poles** with common constants, small outside a given neighbourhood
of the point nowhere. -/
theorem exists_nhds_isPole [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) {p : M} {W : Set M}
    (hW : W ∈ 𝓝 p) : ∃ U ∈ 𝓝 p, ∃ C r c : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < c ∧
      ∀ x₀ ∈ U, ∃ D, IsPole he C r c x₀ D ∧ {x | D x ≤ r ^ 2} ⊆ W := by
  set φ := extChartAt I p
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  set O : Set M := interior ({x | χ x = 1} ∩ W)
  have hpO : p ∈ O := mem_interior_iff_mem_nhds.2 (inter_mem χ.eventuallyEq_one hW)
  have htgt : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 (φ p) :=
    inter_mem ((isOpen_extChartAt_target_of_boundaryless p).mem_nhds (mem_extChartAt_target p))
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by
        rw [extChartAt_to_inv]; exact isOpen_interior.mem_nhds hpO))
  obtain ⟨s, hs0, hs⟩ := nhds_basis_closedBall.mem_iff.1 htgt
  set ρ := s / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  set Q := closedBall (φ p) (2 * ρ) with hQdef
  have hQ : Q ⊆ φ.target ∩ φ.symm ⁻¹' O :=
    (closedBall_subset_closedBall (by rw [hρ]; linarith)).trans hs
  have hO : ∀ x ∈ O, (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    eventually_of_mem (isOpen_interior.mem_nhds hx) fun z hz =>
      (interior_subset hz).1
  set Z : M → E := fun x => χ x • φ x
  have hZ : ContMDiff I 𝓘(ℝ, E) ∞ Z := χ.contMDiff_smul contMDiffOn_extChartAt
  have hZO : ∀ x ∈ O, Z =ᶠ[𝓝 x] φ := fun x hx => (hO x hx).mono fun z hz => by simp [Z, hz]
  obtain ⟨R, hR⟩ := χ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    ((continuousOn_extChartAt p).mono (χ.tsupport_subset_extChartAt_source))
  obtain ⟨α, β, L, hα1, hβ1, hL, hcoord⟩ := exists_coordinates he p
    (isCompact_closedBall (φ p) (2 * ρ)) (convex_closedBall _ _) (fun z hz => (hQ hz).1) hZ
      fun z hz => hZO _ (hQ hz).2
  obtain ⟨m, Mv, hm, hMv, hball⟩ := exists_chart_ball_bounds he p
    (isCompact_closedBall (φ p) (2 * ρ)) fun z hz => (hQ hz).1
  set r := min (1 / 2) (ρ / (α + |R|)) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ρ, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (ball_mem_nhds _ hρ0)),
    16 * L * (2 + L) + 8 * (L * (2 + L) + L) + Mv * α ^ 4, r, m / β ^ 4, by positivity, hr0,
    by positivity, ?_⟩
  rintro x₀ ⟨hx₀s, hx₀b⟩
  set z₀ := φ x₀ with hz₀def
  have hz₀ : dist z₀ (φ p) < ρ := hx₀b
  have hz₀Q : z₀ ∈ Q := mem_closedBall.2 (by linarith)
  obtain ⟨B, P, hBP, hPn, hBn, hder⟩ := hcoord z₀ hz₀Q
  set y : M → EuclideanSpace ℝ (Fin 4) := fun x => P (Z x - z₀) with hy_def
  set w : M → ℝ := fun x => 1 - χ x with hw_def
  have hy : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ y :=
    P.contMDiff.comp (hZ.sub contMDiff_const)
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := contMDiff_const.sub χ.contMDiff
  set D : M → ℝ := fun x => ‖y x‖ ^ 2 + w x ^ 2 with hD_def
  have hD : ContMDiff I 𝓘(ℝ) ∞ D :=
    ((contDiff_norm_sq ℝ).comp_contMDiff hy).add ((contDiff_id.pow 2).comp_contMDiff hw)
  have hD0 : ∀ x, 0 ≤ D x := fun x => by positivity
  have hDO : ∀ x ∈ O, D =ᶠ[𝓝 x] fun z => ‖y z‖ ^ 2 := fun x hx =>
    (hO x hx).mono fun z hz => by simp [hD_def, hw_def, hz]
  have hsupp : ∀ x, D x ≤ r ^ 2 → x ∈ tsupport χ := fun x hx => subset_tsupport _ fun h0 => by
    have h1 : w x ^ 2 ≤ (1 / 2) ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (hx.trans (pow_le_pow_left₀ hr0.le (min_le_left _ _) 2))
    norm_num [hw_def, h0] at h1
  have hnear : ∀ x, D x ≤ r ^ 2 → x ∈ O ∧ φ x ∈ Q ∧ x ∈ φ.source := fun x hx => by
    have hDy : ‖y x‖ ≤ √(D x) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hDw : |w x| ≤ √(D x) := Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _))
    have hsr : √(D x) ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, hx⟩
    have hxs : x ∈ φ.source := χ.tsupport_subset_extChartAt_source (hsupp x hx)
    have hdist : ‖φ x - z₀‖ ≤ ρ := by
      have h1 : φ x - z₀ = B (y x) + w x • φ x := by
        rw [hy_def, hBP]
        simp [Z, hw_def, sub_smul]
      rw [h1]
      calc ‖B (y x) + w x • φ x‖ ≤ α * √(D x) + √(D x) * |R| := by
            refine (norm_add_le _ _).trans (add_le_add ((B.le_opNorm _).trans
              (mul_le_mul hBn hDy (norm_nonneg _) (by positivity))) ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hDw ((hR x (hsupp x hx)).trans (le_abs_self R)) (norm_nonneg _)
              (Real.sqrt_nonneg _)
        _ = √(D x) * (α + |R|) := by ring
        _ ≤ ρ := by
          rw [← le_div_iff₀ (by positivity)]
          exact hsr.trans (min_le_right _ _)
    have hxQ : φ x ∈ Q := mem_closedBall.2 (by
      have := dist_triangle (φ x) z₀ (φ p)
      rw [← dist_eq_norm] at hdist
      linarith)
    exact ⟨by simpa [φ.left_inv hxs] using (hQ hxQ).2, hxQ, hxs⟩
  have hDy : ∀ x ∈ O, D x = ‖y x‖ ^ 2 := fun x hx => (hDO x hx).self_of_nhds
  have hC : 0 ≤ Mv * α ^ 4 := by positivity
  have hest : ∀ x, D x < r ^ 2 →
      |∑ i, frameDeriv e i D x ^ 2 - 4 * D x| ≤ 16 * L * (2 + L) * (D x * √(D x)) ∧
        |laplacian he D x - 8| ≤ 8 * (L * (2 + L) + L) * √(D x) := fun x hx => by
    obtain ⟨hxO, hxQ, hxs⟩ := hnear x hx.le
    have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h1 : ∀ i, frameDeriv e i y = fun z => P (frameDeriv e i Z z) := fun i => funext fun z => by
      refine (frameDeriv_clm_apply e i P ((hZ.sub contMDiff_const).mdifferentiableAt hd)).trans
        (congrArg P ?_)
      simpa [sub_eq_add_neg, frameDeriv_fun_const] using
        frameDeriv_fun_add e i (hZ.mdifferentiableAt (x := z) hd)
          (g := fun _ => -z₀) (contMDiff_const.mdifferentiableAt hd)
    have h2 : ∀ i, frameDeriv e i (frameDeriv e i y) x +
        frameDivergence he i x • frameDeriv e i y x =
          P (frameDeriv e i (frameDeriv e i Z) x + frameDivergence he i x • frameDeriv e i Z x) :=
      fun i => by
        rw [h1, frameDeriv_clm_apply e i P ((contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn he i) hZ).mdifferentiableAt hd)]
        simp
    have h3 := hder (φ x) hxQ
    rw [φ.left_inv hxs, ← (hZO x hxO).self_of_nhds] at h3
    have h4 : ‖y x‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by
      rw [← hDy x hxO]
      exact hx.le.trans (pow_le_one₀ hr0.le ((min_le_left _ _).trans (by norm_num))))
    obtain ⟨h5, h6⟩ := laplacian_norm_sq_vector he hy x
    have h7 := square_estimates hL (y x) (fun i => P (frameDeriv e i Z x)) (fun i =>
      P (frameDeriv e i (frameDeriv e i Z) x + frameDivergence he i x • frameDeriv e i Z x)) h4
        (fun i => (h3 i).1) (fun i => (h3 i).2)
    have h8 : ∀ i, frameDeriv e i D x = 2 * ⟪y x, P (frameDeriv e i Z x)⟫ := fun i =>
      (DFunLike.congr_fun (hDO x hxO).mfderiv_eq (e i x)).trans ((h5 i).trans (by rw [h1]))
    rw [laplacian_congr (hDO x hxO), h6, hDy x hxO, Real.sqrt_sq (norm_nonneg _)]
    simp only [h8, h2]
    simp only [h1]
    exact h7
  refine ⟨D, ⟨hD, hD0, fun x => ⟨fun hx => ?_, ?_⟩, ?_, fun x hx => (hest x hx).1.trans ?_,
    fun x hx => (hest x hx).2.trans ?_, fun δ hδ hδr => ?_, fun δ hδ hδr => ?_⟩,
    fun x hx => (interior_subset (hnear x hx).1).2⟩
  · obtain ⟨hxO, -, hxs⟩ := hnear x (hx.trans_le (sq_nonneg r))
    have hy0 : y x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((hDy x hxO).symm.trans hx))
    refine φ.injOn hxs hx₀s (sub_eq_zero.1 ?_)
    rw [← (hZO x hxO).self_of_nhds, ← hz₀def, ← hBP (Z x - z₀)]
    exact (congrArg B hy0).trans (map_zero _)
  · rintro rfl
    have hxO : x ∈ O := φ.left_inv hx₀s ▸ (hQ hz₀Q).2
    rw [hDy x hxO, hy_def]
    simp [(hZO x hxO).self_of_nhds, hz₀def]
  · exact χ.hasCompactSupport.isCompact.of_isClosed_subset
      (isClosed_le hD.continuous continuous_const) hsupp
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (hD0 x) (Real.sqrt_nonneg _))
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  · have hδρ : δ ≤ ρ := (hδr.trans (min_le_right _ _)).trans
      (div_le_self hρ0.le (by linarith [abs_nonneg R]))
    rw [show m / β ^ 4 * δ ^ 4 = m * (δ / β) ^ 4 by field_simp]
    refine (hball z₀ _ (by positivity) _
      (isClosed_le hD.continuous continuous_const).measurableSet).1 fun z hz => ?_
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzQ : z ∈ Q := mem_closedBall.2 (by
      have := dist_triangle z z₀ (φ p)
      rw [dist_eq_norm z z₀] at this
      linarith [div_le_self hδ.le hβ1])
    obtain ⟨hzt, hzO⟩ := hQ hzQ
    refine ⟨hzQ, ?_⟩
    have hzy : ‖y (φ.symm z)‖ ≤ δ := by
      simp only [hy_def]
      rw [(hZO _ hzO).self_of_nhds, φ.right_inv hzt]
      exact (P.le_opNorm _).trans ((mul_le_mul hPn hz (norm_nonneg _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    exact (hDy _ hzO).trans_le (pow_le_pow_left₀ (norm_nonneg _) hzy 2)
  · refine le_trans ((hball z₀ (α * δ) (by positivity) _
      (isOpen_lt hD.continuous continuous_const).measurableSet).2 fun x hx => ?_)
        (ENNReal.ofReal_le_ofReal ?_)
    · replace hx : D x < δ ^ 2 := hx
      obtain ⟨hxO, hxQ, hxs⟩ := hnear x (hx.le.trans (pow_le_pow_left₀ hδ.le hδr 2))
      refine ⟨hxs, hxQ, mem_closedBall.2 ?_⟩
      rw [dist_eq_norm, show φ x - z₀ = B (y x) by rw [hy_def, hBP, (hZO x hxO).self_of_nhds]]
      exact (B.le_opNorm _).trans (mul_le_mul hBn
        ((sq_le_sq₀ (norm_nonneg _) hδ.le).1 (hDy x hxO ▸ hx.le)) (norm_nonneg _) (by positivity))
    · rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Poles are carried along by identifications of the frame. -/
theorem IsPole.map [T2Space M] [SigmaCompactSpace M] {he : IsLocalFrameOn I E ∞ e univ} {C r c : ℝ}
    {z : M} {D : M → ℝ} {σ : OpenPartialHomeomorph M M} (h : IsPole he C r c z D) (hr : 0 < r)
    (hσ : IsFrameIdentification e e σ) (hD : {x | D x ≤ r ^ 2} ⊆ σ.source) :
    ∃ D', IsPole he C (r / 2) c (σ z) D' := by
  classical
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℝ → ℝ := fun t => radialCutoff (t / r ^ 2) with ha
  set g : ℝ → ℝ := fun t => a t * t + (1 - a t) * r ^ 2 with hg_def
  have hac : ContDiff ℝ ∞ a := contDiff_radialCutoff.comp (contDiff_id.div_const _)
  have hg : ContDiff ℝ ∞ g :=
    (hac.mul contDiff_id).add ((contDiff_const.sub hac).mul contDiff_const)
  have hg1 : ∀ t, t ≤ (r / 2) ^ 2 → g t = t := fun t ht => by
    have h1 : a t = 1 := Real.smoothTransition.one_of_one_le (by
      have h2 : t / r ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ hr2]
        linarith
      linarith)
    simp [hg_def, h1]
  have hg2 : ∀ t, r ^ 2 ≤ t → g t = r ^ 2 := fun t ht => by
    simp [hg_def, ha, (radialCutoff_eq_zero ((one_le_div hr2).2 ht)).1]
  have hg3 : ∀ t, t ≤ r ^ 2 → t ≤ g t := fun t ht => by
    have h1 : a t ≤ 1 := Real.smoothTransition.le_one _
    have h2 : g t = t + (1 - a t) * (r ^ 2 - t) := by
      simp only [hg_def]
      ring
    rw [h2]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht))
  set K := σ '' {x | D x ≤ r ^ 2}
  have hK : IsCompact K := h.isCompact.image_of_continuousOn (σ.continuousOn.mono hD)
  set D' : M → ℝ := fun x => if x ∈ σ.target then g (D (σ.symm x)) else r ^ 2 with hD'
  have h1 : ∀ x ∈ σ.target, D' =ᶠ[𝓝 x] fun x => g (D (σ.symm x)) := fun x hx =>
    eventually_of_mem (σ.open_target.mem_nhds hx) fun y hy => if_pos hy
  have h2 : ∀ x ∉ K, D' x = r ^ 2 := fun x hx => by
    by_cases hxt : x ∈ σ.target
    · refine (if_pos hxt).trans (hg2 _ (not_lt.1 fun h3 => hx ?_))
      exact ⟨σ.symm x, h3.le, σ.right_inv hxt⟩
    · exact if_neg hxt
  have h3 : ∀ x, D' x ≤ (r / 2) ^ 2 → x ∈ σ.target ∧ D (σ.symm x) ≤ (r / 2) ^ 2 ∧ x ∈ K ∧
      D' x = D (σ.symm x) := fun x hx => by
    have h4 : x ∈ K := by_contra fun h4 => by
      rw [h2 x h4] at hx
      linarith
    obtain ⟨y, hy, rfl⟩ := h4
    have h5 : D' (σ y) = g (D y) := (if_pos (σ.map_source (hD hy))).trans (by
      rw [σ.left_inv (hD hy)])
    have h6 : D y ≤ (r / 2) ^ 2 := (hg3 _ hy).trans (h5 ▸ hx)
    refine ⟨σ.map_source (hD hy), ?_, ⟨y, hy, rfl⟩, ?_⟩
    · rwa [σ.left_inv (hD hy)]
    · rw [h5, σ.left_inv (hD hy), hg1 _ h6]
  have hDs : ContMDiff I 𝓘(ℝ) ∞ D' := fun x => by
    by_cases hx : x ∈ σ.target
    · exact ((hg.contMDiff.comp h.contMDiff).contMDiffAt.comp x
        (hσ.contMDiffOn_symm.contMDiffAt (σ.open_target.mem_nhds hx))).congr_of_eventuallyEq
          (h1 x hx)
    · refine (contMDiffAt_const (c := r ^ 2)).congr_of_eventuallyEq (eventually_of_mem
        (hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx ?_) h2)
      obtain ⟨y, hy, rfl⟩ := hxK
      exact σ.map_source (hD hy)
  have hloc : ∀ x, D' x < (r / 2) ^ 2 → D' =ᶠ[𝓝 x] fun x => D (σ.symm x) := fun x hx =>
    eventually_of_mem ((isOpen_lt hDs.continuous continuous_const).mem_nhds hx) fun y hy =>
      (h3 y (le_of_lt (α := ℝ) hy)).2.2.2
  have hgr : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → ∀ i, ∀ x ∈ σ.target,
      frameDeriv e i (fun z => u (σ.symm z)) x = frameDeriv e i u (σ.symm x) := fun hu i x hx =>
    hσ.symm.frameDeriv_comp hx i (hu.mdifferentiableAt hd)
  have him : ∀ {S : Set M}, MeasurableSet S → S ⊆ {x | D x ≤ r ^ 2} →
      frameVolume e (σ '' S) = frameVolume e S := fun hS hSD =>
    hσ.frameVolume_image hS (hSD.trans hD)
  have hr4 : (r / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (half_pos hr).le (half_le_self hr.le) 2
  have hz : z ∈ σ.source := hD (((h.eq_zero_iff z).2 rfl).trans_le hr2.le)
  have hv : ∀ y, D y ≤ (r / 2) ^ 2 → D' (σ y) = D y := fun y hy => by
    have h4 : y ∈ σ.source := hD (hy.trans hr4)
    refine (if_pos (σ.map_source h4)).trans ?_
    rw [σ.left_inv h4, hg1 _ hy]
  refine ⟨D', hDs, fun x => ?_, fun x => ⟨fun hx => ?_, ?_⟩, ?_, fun x hx => ?_, fun x hx => ?_,
    fun δ hδ hδr => ?_, fun δ hδ hδr => ?_⟩
  · by_contra hx
    have h4 := (h3 x ((not_le.1 hx).le.trans (sq_nonneg _))).2.2.2
    exact hx (h4 ▸ h.nonneg _)
  · obtain ⟨h4, -, -, h5⟩ := h3 x (hx.trans_le (sq_nonneg _))
    rw [← (h.eq_zero_iff _).1 (h5.symm.trans hx), σ.right_inv h4]
  · rintro rfl
    have h4 := (h.eq_zero_iff z).2 rfl
    rw [hv z (h4.trans_le (sq_nonneg _)), h4]
  · exact hK.of_isClosed_subset (isClosed_le hDs.continuous continuous_const) fun x hx =>
      (h3 x hx).2.2.1
  · obtain ⟨h4, h5, -, h6⟩ := h3 x hx.le
    have h7 : ∀ i, frameDeriv e i D' x = frameDeriv e i D (σ.symm x) := fun i =>
      (DFunLike.congr_fun (hloc x hx).mfderiv_eq (e i x)).trans (hgr h.contMDiff i x h4)
    simp only [h7, h6]
    exact h.gradient_le _ ((h6 ▸ hx).trans_le hr4)
  · obtain ⟨h4, h5, -, h6⟩ := h3 x hx.le
    have h7 : laplacian he D' x = laplacian he D (σ.symm x) := by
      rw [laplacian_congr (hloc x hx)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h8 : frameDeriv e i (fun x => D (σ.symm x)) =ᶠ[𝓝 x] fun x =>
          frameDeriv e i D (σ.symm x) :=
        eventually_of_mem (σ.open_target.mem_nhds h4) fun y hy => hgr h.contMDiff i y hy
      rw [hgr h.contMDiff i x h4]
      refine congrArg₂ (· + · * _) ((DFunLike.congr_fun h8.mfderiv_eq (e i x)).trans
        (hgr (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) h.contMDiff) i x
          h4)) (hσ.symm.frameDivergence_eq h4 i)
    rw [h7, h6]
    exact h.laplacian_le _ ((h6 ▸ hx).trans_le hr4)
  · have h4 : δ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hδ.le hδr 2
    refine (h.volume_ge δ hδ (hδr.trans (half_le_self hr.le))).trans
      ((him (isClosed_le h.contMDiff.continuous continuous_const).measurableSet fun x hx =>
        le_trans (α := ℝ) hx (h4.trans hr4)).symm.trans_le (measure_mono ?_))
    rintro _ ⟨y, hy, rfl⟩
    exact (hv y (le_trans (α := ℝ) hy h4)).trans_le hy
  · have h4 : δ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hδ.le hδr 2
    refine le_trans (measure_mono fun x hx => ?_) ((him (isOpen_lt h.contMDiff.continuous
      continuous_const).measurableSet fun x hx => (lt_of_lt_of_le (α := ℝ) hx
        (h4.trans hr4)).le).trans_le (h.volume_le δ hδ (hδr.trans (half_le_self hr.le))))
    obtain ⟨h5, -, -, h6⟩ := h3 x ((le_of_lt (α := ℝ) hx).trans h4)
    exact ⟨σ.symm x, h6.symm.trans_lt hx, σ.right_inv h5⟩

/-- **Kernels exist** on a framed four-manifold whose ends have translations. -/
theorem HasTranslations.exists_isKernelFamily [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {τ : M → ℝ} (h : HasTranslations e τ) (hτ : Continuous τ)
    (hc : IsCompact {x | τ x ≤ 1}) :
    ∃ (κ : M → Measure M) (C : ℝ≥0), IsKernelFamily he κ C := by
  obtain ⟨C, r, c, hC, hr, hc', hD⟩ := IsCompact.induction_on hc
    (p := fun s => ∃ C r c : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < c ∧ ∀ x ∈ s, ∃ D, IsPole he C r c x D ∧
      (1 ≤ τ x → {y | D y ≤ r ^ 2} ⊆ {y | 0 < τ y}))
    ⟨0, 1, 1, le_rfl, one_pos, one_pos, fun _ h => absurd h (notMem_empty _)⟩
    (fun s t hst ⟨C, r, c, hC, hr, hc, h⟩ => ⟨C, r, c, hC, hr, hc, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨C, r, c, hC, hr, hc, h⟩ ⟨C', r', c', hC', hr', hc', h'⟩ =>
      ⟨max C C', min r r', min c c', le_max_of_le_left hC, lt_min hr hr', lt_min hc hc',
        fun x hx => hx.elim
          (fun hx => (h x hx).imp fun D hD => ⟨hD.1.mono (le_max_left _ _) (lt_min hr hr').le
            (min_le_left _ _) (min_le_left _ _), fun h1 y hy => hD.2 h1 (le_trans (α := ℝ) hy
              (pow_le_pow_left₀ (lt_min hr hr').le (min_le_left _ _) 2))⟩)
          fun hx => (h' x hx).imp fun D hD => ⟨hD.1.mono (le_max_right _ _) (lt_min hr hr').le
            (min_le_right _ _) (min_le_right _ _), fun h1 y hy => hD.2 h1 (le_trans (α := ℝ) hy
              (pow_le_pow_left₀ (lt_min hr hr').le (min_le_right _ _) 2))⟩⟩)
    fun p _ => by
      rcases lt_or_ge 0 (τ p) with hp | hp
      · obtain ⟨U, hU, C, r, c, hC, hr, hc, h⟩ := exists_nhds_isPole he
          ((isOpen_lt continuous_const hτ).mem_nhds hp)
        exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, C, r, c, hC, hr, hc, fun x hx =>
          (h x hx).imp fun D hD => ⟨hD.1, fun _ => hD.2⟩⟩
      · obtain ⟨U, hU, C, r, c, hC, hr, hc, h⟩ := exists_nhds_isPole he (p := p) univ_mem
        exact ⟨U ∩ {y | τ y < 1}, mem_nhdsWithin_of_mem_nhds (inter_mem hU
          ((isOpen_lt hτ continuous_const).mem_nhds (hp.trans_lt one_pos))), C, r, c, hC, hr, hc,
          fun x hx => (h x hx.1).imp fun D hD => ⟨hD.1, fun h1 => absurd hx.2 h1.not_gt⟩⟩
  refine exists_isKernelFamily_of_isPole hC (half_pos hr) hc' fun x => ?_
  rcases le_or_gt (τ x) 1 with hx | hx
  · obtain ⟨D, hD, -⟩ := hD x hx
    exact ⟨D, hD.mono le_rfl (half_pos hr).le (half_le_self hr.le) le_rfl⟩
  obtain ⟨σ, hσ, hσs, hσt⟩ := h (τ x - 1) (by linarith)
  obtain ⟨z, hz, rfl⟩ := hσt x (by linarith)
  have hz1 : τ z = 1 := by linarith [(hσs z hz).2]
  obtain ⟨D, hD, hD1⟩ := hD z hz1.le
  exact hD.map hr hσ fun y hy => (hσs y (hD1 hz1.ge hy)).1

end FurtherProofs.PropertyP
