/-
The inequality of Sobolev on compact sets of framed manifolds of dimension four.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The inequality of Sobolev on compact sets

In a chart of a manifold of dimension four it is the inequality of Gagliardo, Nirenberg and Sobolev
in the model space, and a compact set is covered by finitely many charts.

## Main result

* `FurtherProofs.PropertyP.exists_isSobolevPiece_of_isCompact`: compact sets are pieces.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- Compact sets in a chart are pieces. -/
private theorem exists_isSobolevPiece_of_subset_chart (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {L : Set M} (hL : IsCompact L)
    (hsub : L ⊆ (chartAt H x₀).source) : ∃ C : ℝ≥0, IsSobolevPiece I e L C := by
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hL hsub (p := 4)
    ENNReal.ofNat_ne_top
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hL hsub (p := 2)
    ENNReal.ofNat_ne_top
  obtain ⟨C₁, hC₁, hop⟩ := (finBasis ℝ E).exists_opNorm_le (F := ℝ)
  choose c hc hcv using fun j => exists_coordinates he x₀ (finBasis ℝ E j)
  set μ := (finBasis ℝ E).addHaar
  have hT : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target_of_boundaryless x₀
  have hLs : L ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hK : IsCompact (extChartAt I x₀ '' L) :=
    hL.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hLs)
  have hKT : extChartAt I x₀ '' L ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hLs hx)
  -- a bound of the coefficients
  have hB (j : Fin (finrank ℝ E)) (i : ι) :
      ∃ B : ℝ≥0, ∀ y ∈ extChartAt I x₀ '' L, ‖c j i y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((hc j i).continuousOn.mono hKT)
    exact ⟨B.toNNReal, fun y hy => (hB y hy).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hB
  set D : ℝ≥0 := C₁.toNNReal * ∑ j, ∑ i, B j i
  set C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0)
  refine ⟨(C₄ * C₀ * D * C₂ * Fintype.card ι) ^ 4, fun w hw hwc hws => ?_⟩
  -- the function in the chart
  set W := chartExtend I x₀ w
  have hw0 : ∀ x ∉ L, w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hws h)
  have hd0 : ∀ i, ∀ x ∉ L, frameDeriv e i w x = 0 := fun i x hx =>
    frameDeriv_eq_zero_of_notMem_tsupport e i fun h => hx (hws h)
  have hW0 : ∀ y ∉ extChartAt I x₀ '' L, W y = 0 := fun y hy => chartExtend_eq_zero x₀ hw0 hy
  have hWev : ∀ y ∈ (extChartAt I x₀).target, W =ᶠ[𝓝 y] w ∘ (extChartAt I x₀).symm := fun y hy => by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact chartExtend_apply x₀ w hz
  have hWev0 : ∀ y ∉ extChartAt I x₀ '' L, W =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact hW0 z hz
  have hWs : ContDiff ℝ ∞ W := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ (extChartAt I x₀).target
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hWev y hy)
      exact ((hw _).comp y ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        (hT.mem_nhds hy))).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hWev0 y fun h => hy (hKT h))
  have hWc : HasCompactSupport W := HasCompactSupport.intro hK hW0
  have hWd : ∀ j y, fderiv ℝ W y (finBasis ℝ E j) =
      ∑ i, c j i y * chartExtend I x₀ (frameDeriv e i w) y := fun j y => by
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [(hWev y hy).fderiv_eq]
      conv_lhs => rw [← hcv j y hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, fderiv_comp_extChartAt_symm_chartVectorField _ _ hy
        (hw.mdifferentiable (by simp) _), chartExtend_apply x₀ _ hy]
      rfl
    · have hy' : y ∉ extChartAt I x₀ '' L := fun h => hy (hKT h)
      rw [(hWev0 y hy').fderiv_eq]
      simp [fun i => chartExtend_eq_zero x₀ (hd0 i) hy']
  have hWn : ∀ y, ‖fderiv ℝ W y‖ ≤ D * ∑ i, ‖chartExtend I x₀ (frameDeriv e i w) y‖ := fun y => by
    have hle : ∀ j, ‖fderiv ℝ W y (finBasis ℝ E j)‖ ≤
        (∑ j, ∑ i, B j i) * ∑ i, ‖chartExtend I x₀ (frameDeriv e i w) y‖ := fun j => by
      rw [hWd j y]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      by_cases hy : y ∈ extChartAt I x₀ '' L
      · refine mul_le_mul_of_nonneg_right ((hB j i y hy).trans ?_) (norm_nonneg _)
        exact_mod_cast (Finset.single_le_sum (f := fun i => B j i) (fun _ _ => zero_le)
          (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, B j i)
          (fun _ _ => zero_le) (Finset.mem_univ j))
      · simp [chartExtend_eq_zero x₀ (hd0 i) hy]
    refine (hop (by positivity) hle).trans (le_of_eq ?_)
    rw [← mul_assoc]
    simp [D, hC₁.le]
  have hdc (i : ι) : Continuous (frameDeriv e i w) :=
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  have h1 : eLpNorm (fderiv ℝ W) 2 μ ≤
      D * ∑ i, C₂ * eLpNorm (frameDeriv e i w) 2 (frameVolume e) := by
    calc eLpNorm (fderiv ℝ W) 2 μ
        ≤ D * eLpNorm (fun y => ∑ i, ‖chartExtend I x₀ (frameDeriv e i w) y‖) 2 μ := by
          refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
          refine NNReal.coe_le_coe.1 ?_
          push_cast
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
          exact hWn y
      _ ≤ D * ∑ i, eLpNorm (fun y => ‖chartExtend I x₀ (frameDeriv e i w) y‖) 2 μ := by
          gcongr
          have h := eLpNorm_sum_le (μ := μ) (p := 2) (s := Finset.univ)
            (f := fun i y => ‖chartExtend I x₀ (frameDeriv e i w) y‖)
            (fun i _ => ((hC₂ _ (hdc i).aestronglyMeasurable (hd0 i)).1).norm) one_le_two
          refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 μ) (funext fun y => ?_)) h
          rw [Finset.sum_apply]
      _ ≤ _ := by
          gcongr with i
          rw [eLpNorm_norm]
          exact (hC₂ _ (hdc i).aestronglyMeasurable (hd0 i)).2.1
  have h0 : eLpNorm W 4 μ ≤ C₀ * eLpNorm (fderiv ℝ W) 2 μ :=
    eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) μ (p := 2) (p' := 4) (hWs.of_le (by simp)) hWc
      one_le_two (by omega) (by rw [hE]; norm_num)
  have h4 : eLpNorm w 4 (frameVolume e) ≤
      (C₄ * C₀ * D * C₂ * Fintype.card ι : ℝ≥0) * frameEnergy e w ^ (1 / 2 : ℝ) := by
    refine (hC₄ w hw.continuous.aestronglyMeasurable hw0).2.2.trans ?_
    calc (C₄ : ℝ≥0∞) * eLpNorm W 4 μ
        ≤ C₄ * (C₀ * (D * ∑ i, C₂ * frameEnergy e w ^ (1 / 2 : ℝ))) := by
          gcongr
          refine h0.trans ?_
          gcongr
          refine h1.trans ?_
          gcongr with i
          exact eLpNorm_frameDeriv_le w i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          push_cast
          ring
  rw [← eLpNorm_pow_eq_lintegral w (frameVolume e) 4]
  refine (pow_le_pow_left' h4 4).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast (frameEnergy e w ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
  norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The squares of a cut-off with compact support are bounded. -/
theorem exists_sq_le_of_hasCompactSupport (he : IsLocalFrameOn I E ∞ e univ) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ≥0, ∀ x, ‖χ x‖ₑ ^ 2 + ∑ i, ‖frameDeriv e i χ x‖ₑ ^ 2 ≤ B := by
  have hd (i : ι) : Continuous (frameDeriv e i χ) :=
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hχ (by simp)
  obtain ⟨B, hB⟩ := hχ.continuous.bounded_above_of_compact_support hc
  choose B' hB' using fun i => (hd i).bounded_above_of_compact_support
    (hasCompactSupport_frameDeriv e i hc)
  have h {a b : ℝ} (h : ‖a‖ ≤ b) : ‖a‖ₑ ^ 2 ≤ (b.toNNReal ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨B.toNNReal ^ 2 + ∑ i, (B' i).toNNReal ^ 2, fun x => ?_⟩
  rw [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
  exact add_le_add (h (hB x)) (Finset.sum_le_sum fun i _ => h (hB' i x))

/-- **The inequality of Sobolev on compact sets.** -/
theorem exists_isSobolevPiece_of_isCompact [T2Space M] (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, IsSobolevPiece I e K C := by
  set f : (x : M) → SmoothBumpFunction I x := fun x => Classical.arbitrary _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | f x y = 1})
    fun x _ => (f x).eventuallyEq_one
  choose C hC using fun x => exists_isSobolevPiece_of_subset_chart hE he x
    (f x).hasCompactSupport.isCompact (f x).tsupport_subset_chartAt_source
  choose B hB using fun x => exists_sq_le_of_hasCompactSupport he (f x).contMDiff
    (f x).hasCompactSupport
  refine ⟨_, IsSobolevPiece.of_cutoffs (isMeasurableFrame he) (χ := fun x : t => f x)
    (T := fun x : t => tsupport (f x)) (C := ∑ x : t, C x) (K := ∑ x : t, B x)
    (fun x => (f x).contMDiff) (fun x hx => ?_) (fun x => ?_) (fun x => inter_subset_right)
    fun x => (hC x).mono subset_rfl ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨⟨y, hy⟩, hxy⟩
  · rw [tsum_fintype, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun k _ => hB k x
  · exact Finset.single_le_sum (f := fun x : t => C x) (fun _ _ => zero_le) (Finset.mem_univ x)

end FurtherProofs.PropertyP
