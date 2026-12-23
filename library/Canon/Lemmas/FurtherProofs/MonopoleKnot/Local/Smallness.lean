/-
Sequences on framed four-manifolds which do not concentrate in the critical norm.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Elliptic

/-!
# Sequences which do not concentrate

A sequence of functions on a framed manifold of dimension four which is a Cauchy sequence in `L²`
near a point, and for which the values of an operator of Dirac type are small in `L²` near the
point, all at once, is small in `L⁴` near the point, all at once.  So is a Cauchy sequence in
`L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.isEquiSmall_of_tendsto`: Cauchy sequences in `L²_1`.
* `FurtherProofs.MonopoleKnot.exists_eLpNorm_four_le_of_dirac`: the criterion.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {K : Set M}
  {V : Type*} [NormedAddCommGroup V]

omit [BoundarylessManifold I M] in
/-- A continuous function is small in `L⁴` near a point without mass. -/
theorem exists_mem_nhds_eLpNorm_four_le (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : Continuous f) {x : M} (hx : frameVolume e {x} = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, eLpNorm f 4 ((frameVolume e).restrict U) ≤ ε := by
  have := Manifold.metrizableSpace I M
  have := isLocallyFiniteMeasure_frameVolume he
  have hC : 0 < ‖f x‖₊ + 1 := by positivity
  obtain ⟨W, hxW, hWo, hW⟩ := ({x} : Set M).exists_isOpen_lt_of_lt (μ := frameVolume e)
    (((ε / (‖f x‖₊ + 1)) ^ 4 : ℝ≥0) : ℝ≥0∞) (by rw [hx]; positivity)
  have hO : IsOpen {y | ‖f y‖₊ < ‖f x‖₊ + 1} := isOpen_lt hf.nnnorm continuous_const
  refine ⟨W ∩ {y | ‖f y‖₊ < ‖f x‖₊ + 1}, (hWo.inter hO).mem_nhds ⟨hxW rfl, lt_add_one ‖f x‖₊⟩, ?_⟩
  refine (eLpNorm_le_of_ae_nnnorm_bound (C := ‖f x‖₊ + 1) ((ae_restrict_iff'
    (hWo.inter hO).measurableSet).2 (ae_of_all _ fun y hy ↦ hy.2.le))).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ ((‖f x‖₊ + 1 : ℝ≥0) : ℝ≥0∞) *
        (((ε / (‖f x‖₊ + 1)) ^ 4 : ℝ≥0) : ℝ≥0∞) ^ (4 : ℝ)⁻¹ := by
        gcongr
        exact (measure_mono inter_subset_left).trans hW.le
    _ = ε := by
        rw [ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
          mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one, ← ENNReal.coe_mul,
          mul_div_cancel₀ _ hC.ne']

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Points have no volume. -/
private theorem frameVolume_singleton [Nontrivial E] (e : ι → (x : M) → TangentSpace I x) (x : M) :
    frameVolume e {x} = 0 := by
  rw [frameVolume_apply_of_subset e x (measurableSet_singleton x)
    (singleton_subset_iff.2 (mem_chart_source H x)), chartVolume_apply e x
      (measurableSet_singleton x)]
  refine setLIntegral_measure_zero _ _ (measure_mono_null (fun y hy ↦ ?_)
    (measure_singleton (extChartAt I x x)))
  exact ((extChartAt I x).right_inv hy.1).symm.trans (congrArg (extChartAt I x) hy.2)

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Cauchy sequences in `L²_1`** are small in `L⁴` near each point, all at once. -/
theorem isEquiSmall_of_tendsto (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    {K' : Set M} (hK' : IsCompact K') {w : ℕ → M → V} (hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n))
    (h : Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K' 1 (w p.1 - w p.2)) atTop (𝓝 0))
    (hK : K ⊆ interior K') : IsEquiSmall e K (range w) := fun x hx ε hε ↦ by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hE]; norm_num)
  obtain ⟨L, hL, hxL, hLK⟩ := exists_compact_subset isOpen_interior (hK hx)
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le V hE he hL hK' hLK
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
    (h1.eventually_le_const (ENNReal.coe_pos.2 (half_pos hε)))
  choose O hO hwO using fun n ↦ exists_mem_nhds_eLpNorm_four_le he (hw n).continuous
    (frameVolume_singleton e x) (half_pos hε)
  refine ⟨L ∩ ⋂ n ∈ Finset.range (N + 1), O n, inter_mem (mem_interior_iff_mem_nhds.1 hxL)
    ((Finset.iInter_mem_sets _).2 fun n _ ↦ hO n), ?_⟩
  rintro _ ⟨m, rfl⟩
  have hUO (n : ℕ) (hn : n ≤ N) : eLpNorm (w n) 4 ((frameVolume e).restrict
      (L ∩ ⋂ n ∈ Finset.range (N + 1), O n)) ≤ (ε / 2 : ℝ≥0) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_right.trans
      (biInter_subset_of_mem (Finset.mem_range_succ_iff.2 hn))) le_rfl)).trans (hwO n)
  rcases le_total m N with hm | hm
  · exact (hUO m hm).trans (ENNReal.coe_le_coe.2 (half_le_self ε.2))
  rw [← sub_add_cancel (w m) (w N), ← add_halves ε, ENNReal.coe_add]
  refine (eLpNorm_add_le ((hw m).continuous.sub (hw N).continuous).aestronglyMeasurable
    (hw N).continuous.aestronglyMeasurable (by norm_num)).trans (add_le_add ?_ (hUO N le_rfl))
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
    ((hC _ ((hw m).sub (hw N))).trans (hN m N hm le_rfl))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [DecidableEq ι] {γ : ι → V →L[ℝ] W}

/-- **A Cauchy sequence with small images** under an operator of Dirac type does not concentrate. -/
theorem exists_eLpNorm_four_le_of_dirac (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) (hK : IsCompact K) {x : M} (hx : x ∈ interior K)
    (hx0 : frameVolume e {x} = 0) {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
    (h0 : Tendsto (fun m : ℕ × ℕ ↦ sobolevSize e K 0 (f m.1 - f m.2)) atTop (𝓝 0))
    (hD : ∀ ε : ℝ≥0, 0 < ε → ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ m n,
      eLpNorm (fun y ↦ ∑ i, γ i (frameDeriv e i (f m - f n) y)) 2 ((frameVolume e).restrict U) ≤
        ε + C * sobolevSize e K 0 (f m - f n)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ n, eLpNorm (f n) 4 ((frameVolume e).restrict U) ≤ ε := by
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨A, hA⟩ := exists_sobolevSize_one_le he hγ hK
  obtain ⟨T, hT⟩ := PropertyP.exists_isSobolevPiece_of_isCompact hE he hK
  set η : ℝ≥0 := ε / (4 * (T + 1) * (A + 1))
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, C, hUC⟩ := hD η hη
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (Filter.inter_mem hU (mem_interior_iff_mem_nhds.1 hx))
  have hχU := hχ.trans inter_subset_left
  have hχK := hχ.trans inter_subset_right
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  set R : M → V →L[ℝ] W := fun y ↦ ∑ i, frameDeriv e i χ y • γ i
  have hR : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ R :=
    contMDiff_finsetSum fun i _ ↦ (contMDiff_frameDeriv (hei i) hχs).smul contMDiff_const
  obtain ⟨C₁, hC₁⟩ := exists_sobolevSize_apply_le he hK hR 0
  -- the estimate of the differences
  have hd (m n : ℕ) : eLpNorm (fun y ↦ χ y • (f m - f n) y) 4 (frameVolume e) ≤
      (T + 1) * (A * (η + (C + C₁ + 1) * sobolevSize e K 0 (f m - f n))) := by
    have hv : ContMDiff I 𝓘(ℝ, V) ∞ (f m - f n) := (hf m).sub (hf n)
    have hle := hUC m n
    set v := f m - f n
    set w : M → V := fun y ↦ χ y • v y
    have hw : ContMDiff I 𝓘(ℝ, V) ∞ w := hχs.smul hv
    have hwχ : tsupport w ⊆ tsupport χ := closure_mono (Function.support_smul_subset_left χ v)
    have hwc : HasCompactSupport w :=
      χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport w) hwχ
    have hdw (y : M) : ∑ i, γ i (frameDeriv e i w y) =
        χ y • ∑ i, γ i (frameDeriv e i v y) + R y (v y) := by
      have h1 (i : ι) : frameDeriv e i w y = χ y • frameDeriv e i v y + frameDeriv e i χ y • v y :=
        frameDeriv_fun_smul e i (hχs.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
      simp only [h1, map_add, map_smul, Finset.sum_add_distrib, R, Finset.smul_sum,
        _root_.sum_apply, _root_.smul_apply]
    have h1 : eLpNorm (fun y ↦ χ y • ∑ i, γ i (frameDeriv e i v y)) 2 (frameVolume e) ≤
        η + C * sobolevSize e K 0 v := by
      rw [← eLpNorm_restrict_eq_of_support_subset (s := U) fun y hy ↦
        hχU (subset_closure fun h ↦ hy (by simp [h]))]
      refine (eLpNorm_mono fun y ↦ ?_).trans hle
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h2 : eLpNorm (fun y ↦ R y (v y)) 2 (frameVolume e) ≤ C₁ * sobolevSize e K 0 v := by
      refine le_trans (le_of_eq ?_) (hC₁ v hv)
      rw [← sobolevSize_univ_of_tsupport_subset, sobolevSize_zero, Measure.restrict_univ]
      refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport χ)).trans hχK
      by_contra h
      exact hy (by simp [R, fun i ↦ frameDeriv_eq_zero_of_notMem_tsupport e i h])
    have h3 : eLpNorm w 2 (frameVolume e) ≤ sobolevSize e K 0 v := by
      rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun y hy ↦
        hχK (hwχ (subset_closure hy))]
      refine eLpNorm_mono fun y ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h4 := hA w hw (hwχ.trans hχK)
    simp only [hdw] at h4
    have h5 : Continuous fun y ↦ χ y • ∑ i, γ i (frameDeriv e i v y) := hχs.continuous.smul
      (continuous_finsetSum _ fun i _ ↦ (γ i).continuous.comp
        (contMDiff_frameDeriv (hei i) hv).continuous)
    have h6 : Continuous fun y ↦ R y (v y) :=
      (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hR hv).continuous
    calc _ ≤ (T + 1) * sobolevSize e univ 1 w :=
          (hT.eLpNorm_four_le_jetNorm he hw hwc (hwχ.trans hχK)).trans_eq
            (by simp [PropertyP.jetNorm, sobolevSize_succ, sobolevSize_zero])
      _ ≤ (T + 1) * (A * (η + C * sobolevSize e K 0 v + C₁ * sobolevSize e K 0 v +
            sobolevSize e K 0 v)) := by
          gcongr
          refine h4.trans ?_
          gcongr
          exact (eLpNorm_add_le h5.aestronglyMeasurable h6.aestronglyMeasurable one_le_two).trans
            (add_le_add h1 h2)
      _ = _ := by ring
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ≥ N, (C + C₁ + 1) * sobolevSize e K 0 (f m - f N) ≤ η := by
    have h1 := ENNReal.Tendsto.const_mul (a := (C + C₁ + 1 : ℝ≥0∞)) h0 (.inr (by finiteness))
    rw [mul_zero] at h1
    obtain ⟨N, hN⟩ := (eventually_atTop_prod_self.1
      (h1.eventually_le_const (ENNReal.coe_pos.2 hη)))
    exact ⟨N, fun m hm ↦ hN m N hm le_rfl⟩
  choose O hO hfO using fun n ↦ exists_mem_nhds_eLpNorm_four_le he (hf n).continuous hx0
    (half_pos hε)
  refine ⟨{y | χ =ᶠ[𝓝 y] 1} ∩ ⋂ n ∈ Finset.range (N + 1), O n,
    inter_mem χ.eventuallyEq_one.eventuallyEq_nhds ((Finset.iInter_mem_sets _).2 fun n _ ↦ hO n),
    fun m ↦ ?_⟩
  have hUO (n : ℕ) (hn : n ≤ N) : eLpNorm (f n) 4 ((frameVolume e).restrict
      ({y | χ =ᶠ[𝓝 y] 1} ∩ ⋂ n ∈ Finset.range (N + 1), O n)) ≤ (ε / 2 : ℝ≥0) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_right.trans
      (biInter_subset_of_mem (Finset.mem_range_succ_iff.2 hn))) le_rfl)).trans (hfO n)
  rcases le_total m N with hm | hm
  · exact (hUO m hm).trans (ENNReal.coe_le_coe.2 (half_le_self ε.2))
  have h1 : f m =ᵐ[(frameVolume e).restrict ({y | χ =ᶠ[𝓝 y] 1} ∩
      ⋂ n ∈ Finset.range (N + 1), O n)] (fun y ↦ χ y • (f m - f N) y) + f N :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      ((ae_restrict_iff' isOpen_setOfPred_eventually_nhds.measurableSet).2
        (ae_of_all _ fun y hy ↦ by simp [hy.self_of_nhds]))
  rw [eLpNorm_congr_ae h1]
  refine (eLpNorm_add_le (hχs.continuous.smul ((hf m).continuous.sub
    (hf N).continuous)).aestronglyMeasurable (hf N).continuous.aestronglyMeasurable
      (by norm_num)).trans ?_
  have h2 : (T + 1) * (A * (η + η)) ≤ ε / 2 := by
    calc (T + 1) * (A * (η + η)) ≤ (T + 1) * ((A + 1) * (η + η)) := by
          gcongr
          exact le_self_add
      _ = ε / 2 := by
          simp only [η]
          field_simp
          norm_num
  calc _ ≤ (((T + 1) * (A * (η + η)) : ℝ≥0) : ℝ≥0∞) + (ε / 2 : ℝ≥0) := by
        refine add_le_add ((eLpNorm_restrict_le _ _ _ _).trans ((hd m N).trans ?_)) (hUO N le_rfl)
        push_cast
        gcongr
        exact hN m hm
    _ ≤ ε := by
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 ((add_le_add h2 le_rfl).trans_eq (add_halves ε))

end FurtherProofs.MonopoleKnot
