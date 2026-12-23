/-
Primitives of one-forms near a point of a framed manifold.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.OneForm
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ComponentFunction

/-!
# Primitives of one-forms near a point

Near each point of a framed manifold a one-form is, in square mean, within a multiple of its
exterior derivative of an exact form.

## Main result

* `FurtherProofs.MonopoleKnot.exists_primitive_near`: the primitive.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory Module Filter Metric
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.MonopoleKnot

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A linear map on a Euclidean space is bounded by its values on the standard basis. -/
private theorem norm_le_sum_single {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Space n →L[ℝ] V) : ‖B‖ ≤ ∑ k, ‖B (EuclideanSpace.single k 1)‖ := by
  refine B.opNorm_le_bound (by positivity) fun v => ?_
  have h : B v = ∑ k, v k • B (EuclideanSpace.single k 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v k) (norm_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- A one-form read in an adapted chart. -/
private theorem exists_chartForm {p : Space n → M} {r : M → Space n} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1) {a : Fin n → M → ℝ}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) :
    ∃ β : Space n → Space n →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (ball 0 R) ∧
      (∀ z v, β z v = ∑ i, he.coeff i (p z) (mfderiv 𝓘(ℝ, Space n) I p z v) * a i (p z)) ∧
      ∀ z ∈ ball 0 R, ‖AveragedPoincare.curl β z‖ ≤ 4 * n ^ 2 * ∑ i, ∑ j,
        |frameDeriv e i (a j) (p z) - frameDeriv e j (a i) (p z) -
          ∑ k, structureFunction he i j k (p z) * a k (p z)| := by
  set L : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
  set re : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ 1
  have hre : ∀ q, re q = q.re := fun q => by simp [re, Quaternion.inner_def]
  have hreL : ∀ t, re (L t) = t := fun t => by simp [L, hre]
  have hL : ∀ t, ‖L t‖ = |t| := fun t => by simp [L, norm_smul]
  set A : Fin n → M → ℍ[ℝ] := fun i y => L (a i y)
  have hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) := fun i => L.contMDiff.comp (ha i)
  have hcurv : ∀ i j y, curvature he A i j y = L (frameDeriv e i (a j) y - frameDeriv e j (a i) y -
      ∑ k, structureFunction he i j k y * a k y) := fun i j y => by
    have h1 : ∀ i j, frameDeriv e i (A j) y = L (frameDeriv e i (a j) y) := fun i j =>
      frameDeriv_clm_apply e i L ((ha j).mdifferentiableAt (by simp))
    have h2 : ⁅A i y, A j y⁆ = 0 := by
      simp [A, L, Ring.lie_def, smul_comm (a j y) (a i y)]
    rw [curvature, h2, add_zero, PropertyP.extDeriv, h1, h1]
    simp only [A, map_sub, map_sum, ← map_smul, smul_eq_mul]
  have hB := contDiffOn_formPullback (he := he) isOpen_ball h.contMDiffOn hA
  set B := formPullback he p A
  refine ⟨fun z => re ∘L B z, contDiffOn_const.clm_comp hB, fun z v => ?_, fun z hz => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, formPullback_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hreL, smul_eq_mul]
  · have hd : DifferentiableAt ℝ B z :=
      (hB.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hder : ∀ v w, fderiv ℝ (fun z => re ∘L B z) z v w = re (fderiv ℝ B z v w) := fun v w => by
      have h1 := (hasFDerivAt_const re z).clm_comp hd.hasFDerivAt
      rw [h1.fderiv]
      simp
    have hc : ∀ v w, AveragedPoincare.curl (fun z => re ∘L B z) z v w =
        re (Local.formCurvature B z v w) := fun v w => by
      have h1 : re ⁅B z v, B z w⁆ = 0 := by
        simp [hre, Ring.lie_def]
        ring
      rw [Local.formCurvature, map_add, h1, add_zero, map_sub, ← hder, ← hder]
      rfl
    set S := ∑ i, ∑ j, |frameDeriv e i (a j) (p z) - frameDeriv e j (a i) (p z) -
      ∑ k, structureFunction he i j k (p z) * a k (p z)|
    have hS : ∑ i, ∑ j, ‖curvature he A i j (p z)‖ = S := by simp only [hcurv, hL, S]
    have hS0 : 0 ≤ S := by positivity
    have h1 : ∀ k l, ‖AveragedPoincare.curl (fun z => re ∘L B z) z (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1)‖ ≤ 4 * S := fun k l => by
      have h2 := h.norm_formCurvature_sub_le hθ hz hA k l
      rw [hS] at h2
      have h3 : ‖curvature he A k l (p z)‖ ≤ S := hS ▸
        (Finset.single_le_sum (f := fun j => ‖curvature he A k j (p z)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans
            (Finset.single_le_sum (f := fun i => ∑ j, ‖curvature he A i j (p z)‖)
              (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
      rw [hc]
      refine (norm_inner_le_norm (𝕜 := ℝ) (1 : ℍ[ℝ]) _).trans ?_
      rw [norm_one, one_mul]
      refine (norm_le_norm_add_norm_sub' _ (curvature he A k l (p z))).trans
        ((add_le_add h3 h2).trans ?_)
      nlinarith
    refine (norm_le_sum_single _).trans ((Finset.sum_le_sum fun k _ => (norm_le_sum_single _).trans
      (Finset.sum_le_sum fun l _ => h1 k l)).trans_eq ?_)
    simp
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [BoundarylessManifold I M] in
/-- The norms in square mean on the image of a set in an adapted chart. -/
theorem eLpNorm_image_le {p : Space n → M} {r : M → Space n} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) {s : Set (Space n)} (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R)
    {f : M → ℝ} (hf : Continuous f) :
    eLpNorm f 2 ((frameVolume e).restrict (p '' s)) ≤ 2 * eLpNorm (f ∘ p) 2 (volume.restrict s) ∧
      eLpNorm (f ∘ p) 2 (volume.restrict s) ≤
        2 * eLpNorm f 2 ((frameVolume e).restrict (p '' s)) := by
  obtain ⟨h1, h2⟩ := h.restrict_image_le hs hsR
  have hm : AEMeasurable p (volume.restrict s) :=
    (h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs
  have h3 : eLpNorm (f ∘ p) 2 (volume.restrict s) = eLpNorm f 2 ((volume.restrict s).map p) :=
    (eLpNorm_map_measure hf.aestronglyMeasurable hm).symm
  have h4 : (2 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≤ 2 := by
    conv_rhs => rw [← ENNReal.rpow_one 2]
    exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by simp; norm_num)
  have h5 {μ ν : Measure M} (hμ : μ ≤ (2 : ℝ≥0∞) • ν) : eLpNorm f 2 μ ≤ 2 * eLpNorm f 2 ν := by
    refine (eLpNorm_mono_measure f hμ).trans ?_
    rw [eLpNorm_smul_measure_of_ne_top (by simp), smul_eq_mul]
    exact mul_le_mul' h4 le_rfl
  rw [h3]
  exact ⟨h5 h1, h5 h2⟩

variable [T2Space M] [SigmaCompactSpace M]

/-- **Primitives of one-forms near a point**, up to a multiple of the exterior derivative. -/
theorem exists_primitive_near (he : IsLocalFrameOn I E ∞ e univ) (x : M) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ a : Fin n → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) →
      ∃ γ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ γ ∧
        ∀ i, eLpNorm (fun y => a i y - frameDeriv e i γ y) 2 ((frameVolume e).restrict U) ≤
          C * ∑ i, ∑ j, eLpNorm (fun z => frameDeriv e i (a j) z - frameDeriv e j (a i) z -
            ∑ k, structureFunction he i j k z * a k z) 2 ((frameVolume e).restrict O) := by
  set θ : ℝ := (2 * (n + 1 : ℝ))⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθn : n * θ ≤ 1 / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  obtain ⟨p, r, R, hp, hp0, hpO⟩ := exists_isFrameChart he x hO hθ0
  have hR := hp.pos
  have hsS : ball (0 : Space n) (R / 3) ⊆ ball 0 (R / 2) := ball_subset_ball (by linarith)
  have hSR : ball (0 : Space n) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hKR : closedBall (0 : Space n) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hK3 : closedBall (0 : Space n) (R / 3) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hK : IsCompact (p '' closedBall 0 (R / 3)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono hK3)
  set D : ℝ≥0 := (2 + R ^ 2 * 2 ^ finrank ℝ (Space n)).toNNReal
  refine ⟨p '' ball 0 (R / 3), (hp.mono (by positivity) (by linarith)).isOpen_image.mem_nhds
    ⟨0, mem_ball_self (by positivity), hp0⟩, 2 * (2 * n * (D * (4 * n ^ 2 * 2))), fun a ha => ?_⟩
  obtain ⟨β, hβ, hβa, hβc⟩ := exists_chartForm hp hθ1 ha
  obtain ⟨γ₀, hγ₀, hle⟩ := AveragedPoincare.exists_primitive (volume : Measure (Space n))
    isOpen_ball (convex_ball 0 R) isOpen_ball ⟨0, mem_ball_self (by positivity)⟩ isBounded_ball
    (convex_ball 0 (R / 2)) (closure_ball_subset_closedBall.trans hKR) hR.le (fun a ha x hx => by
      rw [mem_ball_zero_iff] at ha hx
      linarith [norm_sub_le x a]) hβ
  obtain ⟨γ, hγ, hγe, -⟩ := exists_contMDiff_eqOn (I := I) hK.isClosed (O := univ) univ_mem
    (f := fun y => γ₀ (r y)) fun y hy => ⟨p '' ball 0 R,
      hp.isOpen_image.mem_nhds (image_mono hK3 hy), fun y => γ₀ (r y),
      hγ₀.contMDiffOn.comp hp.contMDiffOn_inv (by
        rintro _ ⟨z, hz, rfl⟩
        rwa [mem_preimage, hp.left_inv z hz]), fun _ _ => rfl⟩
  refine ⟨γ, hγ, fun i => ?_⟩
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set b : Fin n → M → ℝ := fun i y => a i y - frameDeriv e i γ y
  have hb : ∀ i, Continuous (b i) := fun i =>
    (ha i).continuous.sub (contMDiff_frameDeriv (hei i) hγ).continuous
  set F : Fin n × Fin n → M → ℝ := fun q z => frameDeriv e q.1 (a q.2) z -
    frameDeriv e q.2 (a q.1) z - ∑ k, structureFunction he q.1 q.2 k z * a k z
  have hF : ∀ q, Continuous (F q) := fun q =>
    ((contMDiff_frameDeriv (hei _) (ha _)).continuous.sub
      (contMDiff_frameDeriv (hei _) (ha _)).continuous).sub (continuous_finsetSum _ fun k _ =>
        (contMDiff_structureFunction he _ _ k).continuous.mul (ha k).continuous)
  -- the difference in the chart
  have hbβ : ∀ z ∈ ball (0 : Space n) (R / 3), |b i (p z)| ≤ 2 * n * ‖β z - fderiv ℝ γ₀ z‖ := by
    intro z hz
    have hzR := hSR (hsS hz)
    have hpd : MDifferentiableAt 𝓘(ℝ, Space n) I p z :=
      (hp.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hzR)).mdifferentiableAt (by simp)
    have h1 : γ ∘ p =ᶠ[𝓝 z] γ₀ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hγe ⟨w, ball_subset_closedBall hw, rfl⟩).trans
        (congrArg γ₀ (hp.left_inv w (hSR (hsS hw))))
    have h2 : ∀ v, β z v - fderiv ℝ γ₀ z v =
        ∑ i, he.coeff i (p z) (mfderiv 𝓘(ℝ, Space n) I p z v) • b i (p z) := fun v => by
      have h3 := mfderiv_comp z ((hγ (p z)).mdifferentiableAt (by simp)) hpd
      rw [mfderiv_eq_fderiv, h1.fderiv_eq] at h3
      have h4 : fderiv ℝ γ₀ z v = ∑ i, he.coeff i (p z) (mfderiv 𝓘(ℝ, Space n) I p z v) *
          frameDeriv e i γ (p z) := by
        refine (DFunLike.congr_fun h3 v).trans ?_
        refine (congrArg (mfderiv I 𝓘(ℝ) γ (p z)) (eq_sum_coeff he _)).trans ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      rw [hβa, h4, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, smul_eq_mul]
    set T := ∑ i, |b i (p z)|
    have h3 : ∀ j, |b j (p z)| ≤ ‖β z - fderiv ℝ γ₀ z‖ + θ * T := fun j => by
      have h4 := IsFrameChart.norm_sum_smul_sub_le (k := j) (δ := θ)
        (c := fun i => frameCoeff he p z i j)
        (fun i => by simpa only [Matrix.one_apply] using hp.abs_sub_le z hzR i j) fun i => b i (p z)
      have h5 : ∑ i, frameCoeff he p z i j • b i (p z) =
          (β z - fderiv ℝ γ₀ z) (EuclideanSpace.single j 1) := (h2 _).symm
      have h6 := (β z - fderiv ℝ γ₀ z).le_opNorm (EuclideanSpace.single j 1)
      rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one] at h6
      rw [h5] at h4
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add h6 h4)
    have h4 : T ≤ n * (‖β z - fderiv ℝ γ₀ z‖ + θ * T) :=
      (Finset.sum_le_sum fun j _ => h3 j).trans_eq (by simp; ring)
    have hT : 0 ≤ T := by positivity
    refine (Finset.single_le_sum (f := fun i => |b i (p z)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ?_
    nlinarith
  have hms := measurableSet_ball (x := (0 : Space n)) (ε := R / 3)
  have hmS := measurableSet_ball (x := (0 : Space n)) (ε := R / 2)
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Space n) (R / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem : ∀ {f : Space n → ℝ}, ContinuousOn f (ball 0 R) →
      MemLp f 2 (volume.restrict (ball (0 : Space n) (R / 2))) := fun {f} hf => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space n) (R / 2)).exists_bound_of_continuousOn
      (hf.mono hKR)
    exact MemLp.of_bound ((hf.mono hSR).aestronglyMeasurable hmS) C
      ((ae_restrict_mem hmS).mono fun y hy => hC y (ball_subset_closedBall hy))
  have hdc : ContinuousOn (fun z => ‖β z - fderiv ℝ γ₀ z‖) (ball 0 R) :=
    (hβ.continuousOn.sub (hγ₀.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))).norm
  have hcc : ContinuousOn (fun z => ‖AveragedPoincare.curl β z‖) (ball 0 R) := by
    have hd := hβ.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    exact (hd.sub ((ContinuousLinearMap.flipₗᵢ ℝ (Space n) (Space n) ℝ).continuous.comp_continuousOn
      hd)).norm
  have n1 : eLpNorm (b i) 2 ((frameVolume e).restrict (p '' ball 0 (R / 3))) ≤
      2 * eLpNorm (b i ∘ p) 2 (volume.restrict (ball 0 (R / 3))) :=
    (eLpNorm_image_le hp hms (hsS.trans hSR) (hb i)).1
  have n2 : eLpNorm (b i ∘ p) 2 (volume.restrict (ball 0 (R / 3))) ≤ (2 * n : ℝ≥0) *
      eLpNorm (fun z => ‖β z - fderiv ℝ γ₀ z‖) 2 (volume.restrict (ball 0 (R / 2))) := by
    refine le_trans (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ae_restrict_mem hms).mono fun z hz => ?_) 2) (mul_le_mul' le_rfl
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsS le_rfl)))
    have h := hbβ z hz
    rw [← NNReal.coe_le_coe]
    simpa using h
  have n3 : eLpNorm (fun z => ‖β z - fderiv ℝ γ₀ z‖) 2 (volume.restrict (ball 0 (R / 2))) ≤
      D * eLpNorm (fun z => ‖AveragedPoincare.curl β z‖) 2 (volume.restrict (ball 0 (R / 2))) := by
    refine (eLpNorm_le_of_integral_sq_le (hmem hdc) (MemLp.zero (p := 2)) (hmem hcc)
      (C := R ^ 2 * 2 ^ finrank ℝ (Space n)) (by positivity) ?_).trans (by simp [D])
    simpa using hle
  have n4 : eLpNorm (fun z => ‖AveragedPoincare.curl β z‖) 2 (volume.restrict (ball 0 (R / 2))) ≤
      ∑ q, (4 * n ^ 2 : ℝ≥0) * eLpNorm (F q ∘ p) 2 (volume.restrict (ball 0 (R / 2))) := by
    refine eLpNorm_le_sum_of_ae (fun q _ => (((hF q).comp_continuousOn
      (hp.contMDiffOn.continuousOn.mono hSR)).aestronglyMeasurable hmS))
        ((ae_restrict_mem hmS).mono fun z hz => ?_)
    refine (Real.norm_of_nonneg (norm_nonneg (AveragedPoincare.curl β z))).trans_le
      ((hβc z (hSR hz)).trans_eq ?_)
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    push_cast
    rfl
  have n5 : ∀ q, eLpNorm (F q ∘ p) 2 (volume.restrict (ball 0 (R / 2))) ≤
      2 * eLpNorm (F q) 2 ((frameVolume e).restrict O) := fun q =>
    (eLpNorm_image_le hp hmS hSR (hF q)).2.trans (mul_le_mul' le_rfl
      (eLpNorm_mono_measure _ (Measure.restrict_mono ((image_mono hSR).trans hpO) le_rfl)))
  calc eLpNorm (b i) 2 ((frameVolume e).restrict (p '' ball 0 (R / 3)))
      ≤ 2 * ((2 * n : ℝ≥0) * (D * ∑ q, (4 * n ^ 2 : ℝ≥0) *
          (2 * eLpNorm (F q) 2 ((frameVolume e).restrict O)))) :=
        n1.trans (mul_le_mul' le_rfl (n2.trans (mul_le_mul' le_rfl (n3.trans (mul_le_mul' le_rfl
          (n4.trans (Finset.sum_le_sum fun q _ => mul_le_mul' le_rfl (n5 q))))))))
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
        push_cast
        ring

end FurtherProofs.MonopoleKnot
