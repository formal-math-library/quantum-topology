/-
Frames of a vector space of dimension four which are constant outside a compact set.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Compact
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Frames which are constant outside a compact set

A vector space with a frame which is constant outside a compact set is complete, its structure
functions are bounded, and in dimension four the inequality of Sobolev holds.  So it is a model in
which the analysis of framed four-manifolds with bounded geometry applies to small balls.

## Main definition

* `FurtherProofs.InstantonKnot.IsFlatFrame e b K`: the frame `e` is the basis `b` outside `K`.

## Main results

* `FurtherProofs.InstantonKnot.IsFlatFrame.exists_isExhaustion`: exhaustions.
* `FurtherProofs.InstantonKnot.IsFlatFrame.exists_abs_structureFunction_le`: structure functions.
* `FurtherProofs.InstantonKnot.IsFlatFrame.exists_isSobolevPiece`: the inequality of Sobolev.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The frame `e` of a vector space is equal to the basis `b` outside the compact set `K`. -/
structure IsFlatFrame (e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x) (b : Basis ι ℝ E) (K : Set E) :
    Prop where
  isLocalFrameOn : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ
  isCompact : IsCompact K
  eq_of_notMem {x : E} (i : ι) : x ∉ K → e i x = b i

omit [NormedSpace ℝ E] in
/-- Continuous functions which are constant outside a compact set are bounded. -/
private theorem exists_norm_le_of_eq {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) {K : Set E} (hK : IsCompact K) {c : F} (hc : ∀ x ∉ K, f x = c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B ‖c‖, le_max_of_le_right (norm_nonneg c), fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [hc x hx]
    exact le_max_right _ _

namespace IsFlatFrame

variable {e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x} {b : Basis ι ℝ E} {K : Set E}
  (h : IsFlatFrame e b K)
include h

/-- The fields are continuous functions. -/
theorem continuous (i : ι) : Continuous fun x => (e i x : E) :=
  (contMDiff_vectorSpace_iff_contDiff.1
    (contMDiff_totalSpace_of_isLocalFrameOn h.isLocalFrameOn i)).continuous

/-- The fields are bounded. -/
theorem exists_norm_le [Finite ι] : ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, @norm E _ (e i x) ≤ B := by
  have := Fintype.ofFinite ι
  choose B hB0 hB using fun i => exists_norm_le_of_eq (h.continuous i) h.isCompact
    fun x hx => h.eq_of_notMem i hx
  exact ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun i x => (hB i x).trans
    (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i))⟩

/-- **A vector space with a frame which is constant outside a compact set is complete.** -/
theorem exists_isExhaustion [FiniteDimensional ℝ E] [Finite ι] : ∃ τ : E → ℝ, IsExhaustion e τ := by
  set L := toEuclidean (E := E)
  set F : E → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E))) := fun x => WithLp.toLp 2 (1, L x)
  have hF : ContDiff ℝ ∞ F := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
    (EuclideanSpace ℝ (Fin (finrank ℝ E)))).symm.contDiff.comp (contDiff_const.prodMk L.contDiff)
  have hF0 : ∀ x, F x ≠ 0 := fun x hx => one_ne_zero (congrArg WithLp.fst hx)
  have hFd : ∀ x y, ‖F x - F y‖ = ‖L (x - y)‖ := fun x y => by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [F]
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_le
  refine ⟨fun x => ‖F x‖, (hF.norm ℝ hF0).contMDiff, fun R => ?_, ‖L.toContinuousLinearMap‖ * B,
    fun x i => ?_⟩
  · refine (L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 R)).of_isClosed_subset
      (isClosed_le hF.continuous.norm continuous_const) fun x hx => ?_
    rw [mem_preimage, mem_closedBall_zero_iff]
    exact (WithLp.norm_snd_le _ (F x)).trans hx
  · have h1 : LipschitzWith ‖L.toContinuousLinearMap‖₊ fun x => ‖F x‖ :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        exact (abs_norm_sub_norm_le _ _).trans ((hFd x y).trans_le
          (L.toContinuousLinearMap.le_opNorm _))
    have h2 : frameDeriv e i (fun x => ‖F x‖) x = fderiv ℝ (fun x => ‖F x‖) x (e i x) := by
      rw [frameDeriv, mfderiv_eq_fderiv]
      rfl
    rw [h2, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (fun x => ‖F x‖) x).le_opNorm _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ h1) (hB i x) (norm_nonneg _) (norm_nonneg _))

/-- **The structure functions are bounded.** -/
theorem exists_abs_structureFunction_le [FiniteDimensional ℝ E] [Fintype ι] :
    ∃ N : ℝ, ∀ x i j k, |structureFunction h.isLocalFrameOn i j k x| ≤ N := by
  have := FiniteDimensional.complete ℝ E
  have h0 : ∀ i j k, ∀ x ∉ K, structureFunction h.isLocalFrameOn i j k x = 0 := fun i j k x hx => by
    have hev : ∀ i, e i =ᶠ[𝓝 x] fun _ => b i := fun i => by
      filter_upwards [h.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact h.eq_of_notMem i hy
    have hE : ∀ Z W : (z : E) → TangentSpace 𝓘(ℝ, E) z,
        VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := fun Z W => by
      rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
      exact VectorField.lieBracketWithin_univ
    have h1 : VectorField.lieBracket ℝ (fun _ : E => (b i : E)) (fun _ => b j) x = 0 := by
      simp [VectorField.lieBracket]
    have h2 : VectorField.mlieBracket 𝓘(ℝ, E) (e i) (e j) x = 0 :=
      ((hev i).mlieBracket_vectorField_eq (hev j)).trans ((congrFun (hE _ _) x).trans h1)
    rw [structureFunction, h2, map_zero]
  choose B hB0 hB using fun i j k => exists_norm_le_of_eq
    (contMDiff_structureFunction h.isLocalFrameOn i j k).continuous h.isCompact (h0 i j k)
  refine ⟨∑ i, ∑ j, ∑ k, B i j k, fun x i j k => (hB i j k x).trans ?_⟩
  refine (Finset.single_le_sum (f := B i j) (fun k _ => hB0 i j k) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (f := fun j => ∑ k, B i j k)
      (fun j _ => Finset.sum_nonneg fun k _ => hB0 i j k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, B i j k) (fun i _ =>
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hB0 i j k) (Finset.mem_univ i)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- **The volume of the frame** and Haar measure bound each other. -/
theorem exists_frameVolume_le (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ D : ℝ≥0, frameVolume e ≤ (D : ℝ≥0∞) • μ ∧ μ ≤ (D : ℝ≥0∞) • frameVolume e := by
  classical
  set g : E → ℝ := fun y => |b.det fun i => (e i y : E)|
  have hg : Continuous g := (Continuous.matrix_det (continuous_matrix fun a i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord a)).comp (h.continuous i))).abs
  have hg0 : ∀ y, g y ≠ 0 := fun y => abs_ne_zero.2 (isUnit_iff_ne_zero.1 ((b.is_basis_iff_det).1
    ⟨h.isLocalFrameOn.linearIndependent (mem_univ y),
      top_le_iff.1 (h.isLocalFrameOn.generating (mem_univ y))⟩))
  have hgK : ∀ y ∉ K, g y = 1 := fun y hy => by
    have h1 : (fun i => (e i y : E)) = b := funext fun i => h.eq_of_notMem i hy
    simp only [g, h1, b.det_self, abs_one]
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_norm_le_of_eq hg h.isCompact hgK
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_norm_le_of_eq (hg.inv₀ hg0) h.isCompact (c := 1) fun y hy => by
    rw [Pi.inv_apply, hgK y hy, inv_one]
  set m := μ (parallelepiped b)
  have hm0 : m ≠ 0 := by
    rw [show m = μ b.parallelepiped by rw [Basis.coe_parallelepiped]]
    exact (Measure.measure_pos_of_nonempty_interior _ b.parallelepiped.interior_nonempty).ne'
  have hm : m ≠ ⊤ := by
    rw [show m = μ b.parallelepiped by rw [Basis.coe_parallelepiped]]
    exact b.parallelepiped.isCompact.measure_lt_top.ne
  set ρ : E → ℝ≥0∞ := fun y => (μ (parallelepiped fun i => (e i y : E)))⁻¹
  have hρ : ∀ y, ρ y = (ENNReal.ofReal (g y) * m)⁻¹ := fun y =>
    congrArg Inv.inv (addHaar_parallelepiped_eq_mul μ b _)
  have hv : frameVolume e = μ.withDensity ρ := frameVolume_vectorSpace μ e
  have h1 : ∀ y, ρ y ≤ ENNReal.ofReal B₂ * m⁻¹ := fun y => by
    rw [hρ, ENNReal.mul_inv (.inr hm) (.inr hm0), ← ENNReal.ofReal_inv_of_pos
      ((abs_nonneg _).lt_of_ne' (hg0 y))]
    gcongr
    exact (le_abs_self _).trans (hB₂ y)
  have h2 : ∀ y, 1 ≤ ENNReal.ofReal B₁ * m * ρ y := fun y => by
    have h3 : ENNReal.ofReal (g y) * m ≤ ENNReal.ofReal B₁ * m := by
      gcongr
      exact (le_abs_self _).trans (hB₁ y)
    rw [hρ]
    refine le_of_eq_of_le (ENNReal.mul_inv_cancel (mul_ne_zero ?_ hm0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)).symm (mul_le_mul_left h3 _)
    exact (ENNReal.ofReal_pos.2 ((abs_nonneg _).lt_of_ne' (hg0 y))).ne'
  set c := ENNReal.ofReal B₂ * m⁻¹ + ENNReal.ofReal B₁ * m
  have hc : c ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 hm0), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm⟩
  refine ⟨c.toNNReal, ?_, ?_⟩
  · rw [ENNReal.coe_toNNReal hc, hv, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun y => (h1 y).trans le_self_add)
  · rw [ENNReal.coe_toNNReal hc, hv, ← withDensity_smul' _ _ hc]
    refine le_of_eq_of_le withDensity_one.symm (withDensity_mono (ae_of_all _ fun y => ?_))
    exact (h2 y).trans (mul_le_mul_left le_add_self _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a function is bounded by those along the fields. -/
private theorem exists_norm_fderiv_le : ∃ D : ℝ≥0, ∀ (w : E → ℝ) (y : E),
    DifferentiableAt ℝ w y → ‖fderiv ℝ w y‖ ≤ D * ∑ i, ‖frameDeriv e i w y‖ := by
  obtain ⟨C, hC0, hC⟩ := b.exists_opNorm_le (F := ℝ)
  choose c hc hcv using fun j => SobolevEmbedding.exists_coordinates h.isLocalFrameOn (0 : E) (b j)
  have hT : ∀ y : E, y ∈ (extChartAt 𝓘(ℝ, E) (0 : E)).target := fun y => by
    rw [extChartAt_model_space_eq_id]
    exact mem_univ y
  have hB (j i : ι) : ∃ B : ℝ≥0, ∀ y ∈ K, ‖c j i y‖ ≤ B := by
    obtain ⟨B, hB⟩ := h.isCompact.exists_bound_of_continuousOn
      ((hc j i).continuousOn.mono fun y _ => hT y)
    exact ⟨B.toNNReal, fun y hy => (hB y hy).trans (Real.le_coe_toNNReal B)⟩
  choose B hB using hB
  refine ⟨C.toNNReal * (1 + ∑ j, ∑ i, B j i), fun w y hw => ?_⟩
  have hd : ∀ i, frameDeriv e i w y = fderiv ℝ w y (e i y) := fun i => by
    rw [frameDeriv, mfderiv_eq_fderiv]
    rfl
  have key : ∀ j, ‖fderiv ℝ w y (b j)‖ ≤
      (1 + ∑ j, ∑ i, B j i : ℝ≥0) * ∑ i, ‖frameDeriv e i w y‖ := fun j => by
    by_cases hy : y ∈ K
    · have h1 : fderiv ℝ w y (b j) = ∑ i, c j i y * frameDeriv e i w y := by
        conv_lhs => rw [← hcv j y (hT y)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        exact congrArg (c j i y * ·) (fderiv_comp_extChartAt_symm_chartVectorField (e i) (0 : E)
          (hT y) hw.mdifferentiableAt)
      rw [h1, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((hB j i y hy).trans ?_) (norm_nonneg _)
      exact_mod_cast ((Finset.single_le_sum (f := fun i => B j i) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, B j i)
          (fun _ _ => zero_le) (Finset.mem_univ j))).trans le_add_self
    · rw [← h.eq_of_notMem j hy, ← hd j]
      refine (Finset.single_le_sum (f := fun i => ‖frameDeriv e i w y‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (le_mul_of_one_le_left (by positivity) ?_)
      exact_mod_cast le_self_add
  refine (hC (by positivity) key).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal C hC0.le, mul_assoc]

/-- **The inequality of Sobolev** in dimension four. -/
theorem exists_isSobolevPiece (hE : finrank ℝ E = 4) :
    ∃ C : ℝ≥0, IsSobolevPiece 𝓘(ℝ, E) e univ C := by
  set μ := (finBasis ℝ E).addHaar
  obtain ⟨D, hD₁, hD₂⟩ := h.exists_frameVolume_le μ
  obtain ⟨B, hB⟩ := h.exists_norm_fderiv_le
  set C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0)
  set D₄ : ℝ≥0 := D ^ (1 / 4 : ℝ)
  set D₂ : ℝ≥0 := D ^ (1 / 2 : ℝ)
  refine ⟨(D₄ * C₀ * D₂ * B * Fintype.card ι) ^ 4, fun w hw hwc _ => ?_⟩
  have hws : ContDiff ℝ ∞ w := hw.contDiff
  have hd (i : ι) : Continuous (frameDeriv e i w) :=
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn h.isLocalFrameOn i).continuous hw
      (by simp)
  have h0 : eLpNorm w 4 μ ≤ C₀ * eLpNorm (fderiv ℝ w) 2 μ :=
    eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) μ (p := 2) (p' := 4) (hws.of_le (by simp)) hwc
      one_le_two (by omega) (by rw [hE]; norm_num)
  have h1 : eLpNorm w 4 (frameVolume e) ≤ D₄ * eLpNorm w 4 μ := by
    refine (eLpNorm_le_of_measure_le_smul hD₁).trans_eq ?_
    rw [smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    norm_num
  have h2 : eLpNorm (fderiv ℝ w) 2 μ ≤ D₂ * eLpNorm (fderiv ℝ w) 2 (frameVolume e) := by
    refine (eLpNorm_le_of_measure_le_smul hD₂).trans_eq ?_
    rw [smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    norm_num
  have h3 : eLpNorm (fderiv ℝ w) 2 (frameVolume e) ≤
      B * ∑ i, eLpNorm (frameDeriv e i w) 2 (frameVolume e) := by
    calc eLpNorm (fderiv ℝ w) 2 (frameVolume e)
        ≤ B * eLpNorm (fun y => ∑ i, ‖frameDeriv e i w y‖) 2 (frameVolume e) := by
          refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
          refine NNReal.coe_le_coe.1 ?_
          push_cast
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
          exact hB w y (hws.differentiable (by simp) y)
      _ ≤ _ := by
          gcongr
          have h := eLpNorm_sum_le (μ := frameVolume e) (p := 2) (s := Finset.univ)
            (f := fun i y => ‖frameDeriv e i w y‖) (fun i _ => (hd i).norm.aestronglyMeasurable)
            one_le_two
          refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 _) (funext fun y => ?_))
            (h.trans_eq (Finset.sum_congr rfl fun i _ => eLpNorm_norm _))
          rw [Finset.sum_apply]
  have h4 : eLpNorm w 4 (frameVolume e) ≤
      (D₄ * C₀ * D₂ * B * Fintype.card ι : ℝ≥0) * frameEnergy e w ^ (1 / 2 : ℝ) := by
    calc eLpNorm w 4 (frameVolume e)
        ≤ D₄ * (C₀ * (D₂ * (B * ∑ i : ι, frameEnergy e w ^ (1 / 2 : ℝ)))) := by
          refine h1.trans ?_
          gcongr
          refine h0.trans ?_
          gcongr
          refine h2.trans ?_
          gcongr
          refine h3.trans ?_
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

end IsFlatFrame

end FurtherProofs.InstantonKnot
