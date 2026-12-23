/-
Functions of Sobolev class of finite order are continuously differentiable.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth

/-!
# Finite order of differentiability from Sobolev classes

On a closed manifold of dimension `n` with a frame a function of class `L²_{n+m}` is almost
everywhere equal to one of class `C^m`.

## Main results

* `FurtherTheory.EmptyLink.exists_contDiff_ae_eq_of_memSobolevOn`: the case of a Euclidean space.
* `FurtherTheory.EmptyLink.exists_contMDiff_ae_eq_of_memFrameL2Sobolev`: the case of a closed
  manifold.
-/

open MeasureTheory Set Module Function Filter DiracSystem Manifold Manifold.SobolevEmbedding
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherTheory.EmptyLink

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {K : Set E}

/-- A function whose weak derivatives along the vectors of a basis have continuous
representatives is continuously differentiable, if it has enough weak derivatives for its
mollifications to converge uniformly. -/
theorem contDiff_succ_of_tendstoUniformly (b : Basis ι ℝ E) {m : ℕ} {w u : E → F} {g ui : ι → E → F}
    (hw : MemLp w 2 μ) (hg2 : ∀ i, MemLp (g i) 2 μ) (hg : ∀ i, HasWeakDeriv μ w (b i) (g i))
    (hui : ∀ i, ContDiff ℝ m (ui i))
    (hut : TendstoUniformly (fun (n : ℕ) x => mollify μ (1 / (n + 1)) w x) u atTop)
    (hlim : ∀ i, TendstoUniformly (fun (n : ℕ) x => mollify μ (1 / (n + 1)) (g i) x) (ui i) atTop) :
    ContDiff ℝ (m + 1) u := by
  set P : ι → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  set U' : E → E →L[ℝ] F := fun x => ∑ i, (P i).smulRight (ui i x)
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hfd : ∀ (n : ℕ) (x : E), fderiv ℝ (mollify μ (1 / (n + 1)) w) x =
      ∑ i, (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x) := fun n x => by
    refine ContinuousLinearMap.ext fun y => ?_
    conv_lhs => rw [← b.sum_repr y, map_sum]
    simp only [map_smul, (hg _).fderiv_mollify hw (hg2 _) (hn n) x]
    simp [P]
  have hU' : TendstoUniformly (fun (n : ℕ) x => fderiv ℝ (mollify μ (1 / (n + 1)) w) x) U'
      atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    set C : ℝ := ∑ i, ‖P i‖
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => norm_nonneg _
    have := eventually_all.2 fun i =>
      Metric.tendstoUniformly_iff.1 (hlim i) (η / (C + 1)) (by positivity)
    filter_upwards [this] with n hn' x
    rw [dist_eq_norm, hfd, ← Finset.sum_sub_distrib]
    calc ‖∑ i, ((P i).smulRight (ui i x) - (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x))‖
        ≤ ∑ i, ‖P i‖ * (η / (C + 1)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [show (P i).smulRight (ui i x) - (P i).smulRight (mollify μ (1 / (n + 1)) (g i) x) =
              (P i).smulRight (ui i x - mollify μ (1 / (n + 1)) (g i) x) from
            ContinuousLinearMap.ext fun y => by simp [smul_sub],
            ContinuousLinearMap.norm_smulRight_apply, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hn' i x).le (norm_nonneg _)
      _ < η := by
          rw [← Finset.sum_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨U', ContDiff.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E F (P i)).contDiff.comp (hui i), fun x => ?_⟩
  exact hasFDerivAt_of_tendstoUniformly hU' (fun n y =>
    ((contDiff_mollify (hn n) (hw.locallyIntegrable one_le_two)).differentiable (by simp)
      y).hasFDerivAt) (fun y => hut.tendsto_at y) x

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [Fintype ι] in
/-- The classes decrease with the order. -/
theorem memSobolevOn_of_add {v : ι → E} {k : ℕ} : ∀ {m : ℕ} {w : E → F},
    MemSobolevOn μ v K (k + m) w → MemSobolevOn μ v K k w
  | 0, _, h => h
  | _ + 1, _, h => memSobolevOn_of_add h.of_succ

/-- **A function with `n + m` square integrable weak derivatives on a space of dimension `n` is
almost everywhere equal to a function of class `C^m`.** -/
theorem exists_contDiff_ae_eq_of_memSobolevOn (b : Basis ι ℝ E) (hK : IsCompact K) (m : ℕ)
    {w : E → F} (h : MemSobolevOn μ b K (Fintype.card ι + m) w) :
    ∃ u : E → F, ContDiff ℝ m u ∧ u =ᵐ[μ] w := by
  induction m generalizing w with
  | zero =>
    obtain ⟨u, hu, hue, -⟩ := exists_tendstoUniformly_mollify b hK h
    exact ⟨u, contDiff_zero.2 hu, hue⟩
  | succ m ih =>
    choose g hg hgk using h.2
    choose ui hui huie using fun i => ih (hgk i)
    obtain ⟨u, -, hue, hut⟩ := exists_tendstoUniformly_mollify b hK (memSobolevOn_of_add h)
    refine ⟨u, ?_, hue⟩
    refine mod_cast contDiff_succ_of_tendstoUniformly b h.memLp_and_eq_zero.1
      (fun i => (hgk i).memLp_and_eq_zero.1) hg hui hut fun i => ?_
    obtain ⟨u', hu', hue', hut'⟩ := exists_tendstoUniformly_mollify b hK
      (memSobolevOn_of_add (hgk i))
    rwa [Measure.eq_of_ae_eq ((huie i).trans hue'.symm) (hui i).continuous hu']

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- A real function of class `L²_{n+m}` cut off in a chart is almost everywhere equal to one of
class `C^m`. -/
theorem exists_contMDiff_nat_ae_eq_cutoff (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) (x₀ : M)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχs : tsupport χ ⊆ (chartAt H x₀).source) {f : M → ℝ}
    (hf : MemFrameL2Sobolev he (finrank ℝ E + m) f) :
    ∃ q : M → ℝ, ContMDiff I 𝓘(ℝ) m q ∧ (fun x => χ x * f x) =ᵐ[frameVolume e] q := by
  have hχc : HasCompactSupport χ := HasCompactSupport.of_compactSpace χ
  have hχs' : tsupport χ ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hK : IsCompact (extChartAt I x₀ '' tsupport χ) := hχc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono hχs')
  obtain ⟨w, hw, hwe⟩ := exists_contDiff_ae_eq_of_memSobolevOn (finBasis ℝ E) hK m
    (memSobolevOn_chartExtend he x₀ _ hχ hχs subset_rfl hK hχc (by rwa [Fintype.card_fin]))
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hχL, hLs⟩ := exists_compact_between hχc.isCompact (chartAt H x₀).open_source hχs
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (isClosed_tsupport χ) hχL
  have hθL : tsupport θ ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (hθ0 x h))
    hL.isClosed
  set q : M → ℝ := fun x => θ x * w (extChartAt I x₀ x)
  have hq : ContMDiff I 𝓘(ℝ) m q := contMDiff_of_tsupport fun x hx =>
    (θ.contMDiff.of_le (mod_cast le_top)).contMDiffAt.mul (hw.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (hLs (hθL (tsupport_mul_subset_left hx)))))
  refine ⟨q, hq, ?_⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hL hLs (p := 2) ENNReal.ofNat_ne_top
  have hd0 : ∀ x ∉ L, χ x * f x - q x = 0 := fun x hx => by
    simp [q, hθ0 x hx, image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hχL h))]
  have hdm : AEStronglyMeasurable (fun x => χ x * f x - q x) (frameVolume e) :=
    (hχ.continuous.aestronglyMeasurable.mul hf.memLp.1).sub hq.continuous.aestronglyMeasurable
  obtain ⟨-, -, hle⟩ := hC _ hdm hd0
  have hz : chartExtend I x₀ (fun x => χ x * f x - q x) =ᵐ[(finBasis ℝ E).addHaar] 0 := by
    filter_upwards [hwe] with y hy
    by_cases hyT : y ∈ (extChartAt I x₀).target
    · rw [chartExtend_apply _ _ hyT] at hy ⊢
      simp only [q, (extChartAt I x₀).right_inv hyT, hy, Pi.zero_apply]
      by_cases hyK : (extChartAt I x₀).symm y ∈ tsupport χ
      · rw [(hθ1.filter_mono (nhds_le_nhdsSet hyK)).self_of_nhds, one_mul, sub_self]
      · rw [image_eq_zero_of_notMem_tsupport hyK, zero_mul, mul_zero, sub_self]
    · exact indicator_of_notMem hyT _
  rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff hdm two_ne_zero] at hle
  filter_upwards [hle] with x hx using sub_eq_zero.1 hx

/-- **Finite order of differentiability.**  On a closed manifold of dimension `n` with a frame a
function of class `L²_{n+m}` is almost everywhere equal to one of class `C^m`. -/
theorem exists_contMDiff_ae_eq_of_memFrameL2Sobolev {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ)
    {f : M → V} (hf : MemFrameL2Sobolev he (finrank ℝ E + m) f) :
    ∃ f₀ : M → V, ContMDiff I 𝓘(ℝ, V) m f₀ ∧ f =ᵐ[frameVolume e] f₀ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun c : t => (chartAt H c.1).source) (fun c => (chartAt H c.1).open_source)
    (ht.trans_eq (biUnion_eq_iUnion _ _))
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun j => (b.coord j).toContinuousLinearMap
  choose q hq hqe using fun (c : t) j => exists_contMDiff_nat_ae_eq_cutoff he m c.1 (ρ c).contMDiff
    (hρ c) (hf.clm_comp (L j))
  refine ⟨fun x => ∑ c, ∑ j, q c j x • b j, ContMDiff.sum fun c _ => ContMDiff.sum fun j _ =>
    (hq c j).smul contMDiff_const, ?_⟩
  filter_upwards [eventually_all.2 fun c => eventually_all.2 (hqe c)] with x hx
  have h1 : ∑ c, ρ c x = 1 := (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ x))
  simp only [← hx, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, h1, one_smul]
  exact (b.sum_repr (f x)).symm

end FurtherTheory.EmptyLink
