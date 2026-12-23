/-
The elliptic estimate for one-forms on framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CliffordVectors
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The elliptic estimate for one-forms

On a framed manifold with a module over the Clifford algebra the derivatives along the frame of a
one-form with compact support are bounded in square mean by its exterior derivative, its
divergence and the form.

## Main results

* `FurtherProofs.MonopoleKnot.eLpNorm_le_sum`: domination by finitely many functions.
* `FurtherProofs.MonopoleKnot.exists_eLpNorm_frameDeriv_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function bounded almost everywhere by finitely many others is bounded by them in square
mean. -/
theorem eLpNorm_le_sum_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {V κ : Type*}
    [NormedAddCommGroup V] {s : Finset κ} {f : X → V} {g : κ → X → ℝ} {C : κ → ℝ≥0}
    (hg : ∀ k ∈ s, AEStronglyMeasurable (g k) μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ k ∈ s, C k * |g k x|) :
    eLpNorm f 2 μ ≤ ∑ k ∈ s, C k * eLpNorm (g k) 2 μ := by
  have h1 : eLpNorm f 2 μ ≤ eLpNorm (∑ k ∈ s, fun x => (C k : ℝ) * |g k x|) 2 μ :=
    eLpNorm_mono_ae_real (h.mono fun x hx => hx.trans_eq (by rw [Finset.sum_apply]))
  refine h1.trans ((eLpNorm_sum_le (fun k hk => (hg k hk).norm.const_mul _) one_le_two).trans
    (Finset.sum_le_sum fun k _ => ?_))
  exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_mul]
    simp) 2

/-- A function bounded by finitely many others is bounded by them in square mean. -/
theorem eLpNorm_le_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {V κ : Type*}
    [NormedAddCommGroup V] {s : Finset κ} {f : X → V} {g : κ → X → ℝ} {C : κ → ℝ≥0}
    (hg : ∀ k ∈ s, AEStronglyMeasurable (g k) μ)
    (h : ∀ x, ‖f x‖ ≤ ∑ k ∈ s, C k * |g k x|) :
    eLpNorm f 2 μ ≤ ∑ k ∈ s, C k * eLpNorm (g k) 2 μ :=
  eLpNorm_le_sum_of_ae hg (ae_of_all _ h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {σ : ι → F →L[ℝ] F}

/-- An estimate of squares in square mean. -/
theorem eLpNorm_le_of_integral_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (H : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ 2 * ∫ x, ‖g x‖ ^ 2 ∂μ + C * ∫ x, ‖h x‖ ^ 2 ∂μ) :
    eLpNorm f 2 μ ≤ (2 + C).toNNReal * (eLpNorm g 2 μ + eLpNorm h 2 μ) := by
  rw [← PropertyP.norm_sq_eq_integral hf.coeFn_toLp, ← PropertyP.norm_sq_eq_integral hg.coeFn_toLp,
    ← PropertyP.norm_sq_eq_integral hh.coeFn_toLp] at H
  have h1 : ‖hf.toLp f‖ ≤ (2 + C) * (‖hg.toLp g‖ + ‖hh.toLp h‖) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (H.trans ?_)
    set x := ‖hg.toLp g‖
    set y := ‖hh.toLp h‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    calc 2 * x ^ 2 + C * y ^ 2 ≤ (2 + C) * (x + y) ^ 2 := by
          nlinarith [mul_nonneg hx hy, mul_nonneg hC (mul_nonneg hx hy),
            mul_nonneg hC (sq_nonneg x)]
      _ ≤ (2 + C) ^ 2 * (x + y) ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  have h2 := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hg.eLpNorm_ne_top, ENNReal.ofReal_toReal hh.eLpNorm_ne_top] at h2

variable (he : IsLocalFrameOn I E ∞ e univ)

/-- **The elliptic estimate for one-forms** of compact support in a set on which the structure
functions are bounded. -/
theorem exists_eLpNorm_frameDeriv_le (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) {b : F}
    (hb : ‖b‖ = 1) {K : Set M} {N : ℝ} (hN : ∀ x ∈ K, ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ∃ C : ℝ≥0, ∀ u : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i)) → (∀ i, HasCompactSupport (u i)) →
      (∀ i, tsupport (u i) ⊆ K) → ∀ i j, eLpNorm (frameDeriv e i (u j)) 2 (frameVolume e) ≤
        C * (∑ i, eLpNorm (u i) 2 (frameVolume e) +
          eLpNorm (fun x => ∑ i, (frameDeriv e i (u i) x + frameDivergence he i x * u i x)) 2
            (frameVolume e) +
          ∑ i, ∑ j, eLpNorm (fun x => frameDeriv e i (u j) x - frameDeriv e j (u i) x -
            ∑ k, structureFunction he i j k x * u k x) 2 (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC, hle⟩ := FrameDiracType.exists_integral_sq_frameDeriv_le_of_bound he hskew hcl N
  set m : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  set N' : ℝ≥0 := N.toNNReal
  have hN' : ∀ x ∈ K, ∀ i j k, |structureFunction he i j k x| ≤ N' := fun x hx i j k =>
    (hN x hx i j k).trans (Real.le_coe_toNNReal N)
  have hσ : ∀ i (c : F), ‖c‖ = 1 → ‖σ i c‖ = 1 := fun i c hc => by
    have h := inner_cliffordMap hskew hcl hc i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨(2 + C).toNNReal * (1 + (m * N' + m * m * N')), fun u hu huc huK i j => ?_⟩
  set U : M → F := fun x => ∑ j, u j x • -σ j b with hU
  have hd : ∀ i x, frameDeriv e i U x = ∑ j, frameDeriv e i (u j) x • -σ j b := fun i x => by
    have h1 : ∀ j, ContMDiff I 𝓘(ℝ, F) ∞ fun x => u j x • -σ j b := fun j =>
      (hu j).smul contMDiff_const
    rw [hU, frameDeriv_finsetSum e i _ fun j _ => (h1 j).mdifferentiableAt (by simp)]
    exact Finset.sum_congr rfl fun j _ => frameDeriv_clm_apply e i
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-σ j b)) ((hu j).mdifferentiableAt (by simp))
  have hUs : ContMDiff I 𝓘(ℝ, F) ∞ U := ContMDiff.sum fun j _ => (hu j).smul contMDiff_const
  have hUc : HasCompactSupport U := HasCompactSupport.intro (K := ⋃ j, tsupport (u j))
    (isCompact_iUnion huc) fun x hx => by
      simp only [mem_iUnion, not_exists] at hx
      exact Finset.sum_eq_zero fun j _ => by
        rw [image_eq_zero_of_notMem_tsupport (hx j), zero_smul]
  have hUK : tsupport U ⊆ ⋃ j, tsupport (u j) := closure_minimal (fun x hx => by
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    exact hx (Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport (h j), zero_smul]))
    (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
  have h1 := hle U hUs hUc fun x hx => hN x (iUnion_subset huK (hUK hx))
  set P : M → ℝ := fun x => ∑ i, (frameDeriv e i (u i) x + frameDivergence he i x * u i x) with hP
  set Q : ι → ι → M → ℝ := fun i j x => frameDeriv e i (u j) x - frameDeriv e j (u i) x -
    ∑ k, structureFunction he i j k x * u k x with hQ
  have hG : ∀ x, ‖∑ i, σ i (frameDeriv e i U x)‖ ≤
      |P x| + ∑ i, ∑ j, |Q i j x| + (m * N' + m * m * N') * ∑ k, |u k x| := fun x => by
    by_cases hx : x ∈ K
    swap
    · have h0 : ∀ i j, frameDeriv e i (u j) x = 0 := fun i j =>
        frameDeriv_eq_zero_of_notMem_tsupport e i fun h => hx (huK j h)
      simp only [hd, h0, zero_smul, Finset.sum_const_zero, map_zero, norm_zero]
      positivity
    have h2 : |∑ i, frameDeriv e i (u i) x| ≤ |P x| + m * N' * ∑ k, |u k x| := by
      have h3 : ∑ i, frameDeriv e i (u i) x = P x - ∑ i, frameDivergence he i x * u i x := by
        rw [hP, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => eq_sub_iff_add_eq.2 rfl
      rw [h3]
      refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hN' x hx j i j).trans (le_of_eq ?_))) (abs_nonneg _)
      simp [m]
    have h4 : ∀ i j, |frameDeriv e i (u j) x - frameDeriv e j (u i) x| ≤
        |Q i j x| + N' * ∑ k, |u k x| := fun i j => by
      have h3 : frameDeriv e i (u j) x - frameDeriv e j (u i) x =
          Q i j x + ∑ k, structureFunction he i j k x * u k x := by
        rw [hQ]
        exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
      rw [h3]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hN' x hx i j k) (abs_nonneg _)
    simp only [hd]
    rw [sum_cliffordMap hcl]
    have h5 : ‖(2⁻¹ : ℝ) • ∑ i, ∑ j, (frameDeriv e i (u j) x - frameDeriv e j (u i) x) •
        σ i (σ j b)‖ ≤ ∑ i, ∑ j, (|Q i j x| + N' * ∑ k, |u k x|) := by
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
      rw [norm_smul, hσ i _ (hσ j b hb), mul_one]
      exact h4 i j
    have h6 : ‖(∑ i, frameDeriv e i (u i) x) • b‖ ≤ |P x| + m * N' * ∑ k, |u k x| := by
      rwa [norm_smul, hb, mul_one]
    refine (norm_sub_le _ _).trans ((add_le_add h6 h5).trans (le_of_eq ?_))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m,
      NNReal.coe_natCast]
    ring
  have hfd : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i (u j)) := fun i j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hu j)
  have hfU : ∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (frameDeriv e i U) := fun i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hUs
  have hPc : Continuous P := continuous_finsetSum _ fun i _ => (hfd i i).continuous.add
    ((continuous_frameDivergence he i).mul (hu i).continuous)
  have hQc : ∀ i j, Continuous (Q i j) := fun i j => ((hfd i j).continuous.sub
    (hfd j i).continuous).sub (continuous_finsetSum _ fun k _ =>
      (contMDiff_structureFunction he i j k).continuous.mul (hu k).continuous)
  have hfUc : ∀ i, HasCompactSupport (frameDeriv e i U) := fun i =>
    hasCompactSupport_frameDeriv e i hUc
  have hGc : Continuous fun x => ∑ i, σ i (frameDeriv e i U x) := continuous_finsetSum _ fun i _ =>
    (σ i).continuous.comp (hfU i).continuous
  have hGs : HasCompactSupport fun x => ∑ i, σ i (frameDeriv e i U x) :=
    HasCompactSupport.intro hUc fun x hx => Finset.sum_eq_zero fun i _ => by
      rw [frameDeriv_eq_zero_of_notMem_tsupport e i hx, map_zero]
  set K : ℝ≥0 := m * N' + m * m * N' with hK
  have n1 : eLpNorm (fun x => ∑ i, σ i (frameDeriv e i U x)) 2 (frameVolume e) ≤
      eLpNorm P 2 (frameVolume e) + (∑ i, ∑ j, eLpNorm (Q i j) 2 (frameVolume e) +
        ∑ k, K * eLpNorm (u k) 2 (frameVolume e)) := by
    refine (eLpNorm_le_sum (κ := Unit ⊕ (ι × ι) ⊕ ι) (s := Finset.univ)
      (g := Sum.elim (fun _ => P) (Sum.elim (fun p => Q p.1 p.2) u))
      (C := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun _ => K)) (fun k _ => ?_)
      fun x => ?_).trans (le_of_eq ?_)
    · rcases k with k | k | k
      exacts [hPc.aestronglyMeasurable, (hQc _ _).aestronglyMeasurable,
        (hu k).continuous.aestronglyMeasurable]
    · refine (hG x).trans (le_of_eq ?_)
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum, hK, add_assoc]
    · simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have n2 : eLpNorm U 2 (frameVolume e) ≤ ∑ k, eLpNorm (u k) 2 (frameVolume e) := by
    refine (eLpNorm_le_sum (s := Finset.univ) (g := u) (C := fun _ => 1)
      (fun k _ => (hu k).continuous.aestronglyMeasurable) fun x => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ => le_of_eq ?_)).trans (le_of_eq (by simp))
    rw [norm_smul, norm_neg, hσ k b hb, NNReal.coe_one, mul_one, one_mul, Real.norm_eq_abs]
  have n3 : eLpNorm (frameDeriv e i (u j)) 2 (frameVolume e) ≤
      eLpNorm (frameDeriv e i U) 2 (frameVolume e) := eLpNorm_mono fun x => by
    have h2 : frameDeriv e i (u j) x = ⟪-σ j b, frameDeriv e i U x⟫ := by
      rw [hd, inner_sum]
      simp only [real_inner_smul_right, inner_neg_neg, inner_cliffordMap hskew hcl hb, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h2]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_neg, hσ j b hb, one_mul]
  have h2 : ∫ x, ‖frameDeriv e i U x‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ∑ i, ‖frameDeriv e i U x‖ ^ 2 ∂frameVolume e := by
    have h3 : ∀ i, Integrable (fun x => ‖frameDeriv e i U x‖ ^ 2) (frameVolume e) := fun i =>
      ((hfU i).continuous.memLp_of_hasCompactSupport (hfUc i)).norm.integrable_sq
    exact integral_mono (h3 i) (integrable_finsetSum _ fun i _ => h3 i) fun x =>
      Finset.single_le_sum (f := fun i => ‖frameDeriv e i U x‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
  refine n3.trans ((eLpNorm_le_of_integral_sq_le
    ((hfU i).continuous.memLp_of_hasCompactSupport (hfUc i)) (hGc.memLp_of_hasCompactSupport hGs)
    (hUs.continuous.memLp_of_hasCompactSupport hUc) hC (h2.trans h1)).trans ?_)
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ((add_le_add n1 n2).trans ?_) _
  rw [← Finset.mul_sum, ENNReal.coe_add 1 K, ENNReal.coe_one, add_mul, one_mul]
  set A := ∑ k, eLpNorm (u k) 2 (frameVolume e)
  set B := ∑ i, ∑ j, eLpNorm (Q i j) 2 (frameVolume e)
  calc _ = (A + eLpNorm P 2 (frameVolume e) + B) + K * A := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (by rw [add_assoc]; exact le_self_add) _)

end FurtherProofs.MonopoleKnot
