/-
Integrals along families of maps which sweep out a framed manifold.
-/
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Families of maps which sweep a manifold

Let `Φ r : F → M` be a family of maps with bijective differentials, for `r` in a normed space.  Over
a compact set of parameters the integral of a function along `Φ r` is bounded by its integral over
the manifold, with a constant which depends neither on the function nor on `r`.

## Main results

* `FurtherProofs.PropertyP.exists_setLIntegral_comp_le`: the estimate.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {R F E : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maps of a strictly differentiable family with injective differential have Lipschitz
inverses, uniformly in the parameter. -/
theorem exists_norm_sub_le_of_hasStrictFDerivAt {g : R × F → E} {L : R × F →L[ℝ] E} {p : R × F}
    (hg : HasStrictFDerivAt g L p) (hL : Function.Injective fun z : F => L (0, z)) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 p, ∀ (r : R) (z z' : F), (r, z) ∈ U → (r, z') ∈ U →
      ‖z - z'‖ ≤ C * ‖g (r, z) - g (r, z')‖ := by
  obtain ⟨K, hK, hLK⟩ := LinearMap.exists_antilipschitzWith
    ((L : R × F →ₗ[ℝ] E) ∘ₗ LinearMap.inr ℝ R F) (LinearMap.ker_eq_bot.2 hL)
  obtain ⟨U, hU, h⟩ := hg.approximates_deriv_on_nhds (c := (2 * K)⁻¹) (Or.inr (by positivity))
  refine ⟨2 * K, U, hU, fun r z z' hz hz' => ?_⟩
  have h1 := h (r, z) hz (r, z') hz'
  have h2 : ‖z - z'‖ ≤ K * ‖L (0, z - z')‖ := by
    simpa [dist_eq_norm, ← map_sub] using hLK.le_mul_dist (z - z') 0
  have hK' : (0 : ℝ) < K := hK
  have h3 : ‖L (0, z - z')‖ ≤ ‖g (r, z) - g (r, z')‖ + (2 * K : ℝ)⁻¹ * ‖z - z'‖ := by
    have h4 : ‖((r, z) : R × F) - (r, z')‖ = ‖z - z'‖ := by simp [Prod.norm_def]
    have h5 : L ((r, z) - (r, z')) = L (0, z - z') := by simp
    rw [h4, h5] at h1
    rw [norm_sub_rev] at h1
    have h6 := norm_sub_norm_le (L (0, z - z')) (g (r, z) - g (r, z'))
    push_cast at h1
    linarith
  have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 hK'.le)
  have h7 : (K : ℝ) * ((2 * K : ℝ)⁻¹ * ‖z - z'‖) = ‖z - z'‖ / 2 := by
    field_simp
  push_cast
  linarith

/-- A set is at most as large as its image under a map with a Lipschitz inverse, up to a factor. -/
theorem exists_measure_le_mul_image [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure F) [μ.IsAddHaarMeasure] (ν : Measure E)
    [ν.IsAddHaarMeasure] (hd : finrank ℝ F = finrank ℝ E) (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ (g : F → E) (s : Set F),
      (∀ z ∈ s, ∀ z' ∈ s, ‖z - z'‖ ≤ C * ‖g z - g z'‖) → μ s ≤ C' * ν (g '' s) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, μ = a • μH[finrank ℝ F] :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μ μH[finrank ℝ F]⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, μH[finrank ℝ E] = b • ν :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μH[finrank ℝ E] ν⟩
  refine ⟨a * (C ^ finrank ℝ F * b), fun g s h => ?_⟩
  have hinj : InjOn g s := fun z hz z' hz' hg => by
    have h1 := h z hz z' hz'
    rw [hg, sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hlip : LipschitzOnWith C (Function.invFunOn g s) (g '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    rw [hinj.leftInvOn_invFunOn hz, hinj.leftInvOn_invFunOn hz', dist_eq_norm, dist_eq_norm]
    exact h z hz z' hz'
  have himage : Function.invFunOn g s '' (g '' s) = s := by
    rw [hinj.leftInvOn_invFunOn.image_image]
  have h1 := hlip.hausdorffMeasure_image_le (d := finrank ℝ F) (by positivity)
  rw [himage, ENNReal.rpow_natCast] at h1
  have h2 : μH[finrank ℝ F] (g '' s) = b * ν (g '' s) := by
    rw [hd, hb]
    rfl
  calc μ s = a * μH[finrank ℝ F] s := by
        conv_lhs => rw [ha]
        rfl
    _ ≤ a * (C ^ finrank ℝ F * (b * ν (g '' s))) := by
        rw [← h2]
        gcongr
    _ = _ := by
        push_cast
        ring

variable [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- Near a point of a manifold the volume of a frame is bounded below by Lebesgue measure in the
chart. -/
theorem exists_volume_preimage_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) :
    ∃ C : ℝ≥0, ∃ W ∈ 𝓝 (extChartAt I x₀ x₀), ∀ t : Set M, MeasurableSet t →
      (finBasis ℝ E).addHaar (W ∩ ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' t)) ≤
        C * frameVolume e t := by
  have hy := mem_extChartAt_target (I := I) x₀
  have hpos := toReal_chartDensity_pos he x₀ hy
  set ρ : E → ℝ := fun y => (chartDensity e x₀ y).toReal
  have hρ : ContinuousOn ρ (extChartAt I x₀).target :=
    (contDiffOn_toReal_chartDensity he x₀).continuousOn
  have hW := hρ.isOpen_inter_preimage (isOpen_extChartAt_target_of_boundaryless x₀)
    (isOpen_Ioi (a := ρ (extChartAt I x₀ x₀) / 2))
  refine ⟨(ρ (extChartAt I x₀ x₀) / 2).toNNReal⁻¹, _, hW.mem_nhds ⟨hy, half_lt_self hpos⟩,
    fun t ht => ?_⟩
  set c := (ρ (extChartAt I x₀ x₀) / 2).toNNReal
  have hc : c ≠ 0 := (Real.toNNReal_pos.2 (half_pos hpos)).ne'
  refine le_trans ?_ (mul_le_mul_right (le_iSup (chartVolume e) x₀ t) _)
  have hS := measurableSet_extChartAt_target_inter_preimage (I := I) x₀ ht
  rw [chartVolume_apply e x₀ ht, ← setLIntegral_one, ENNReal.coe_inv hc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa)) (Or.inl ENNReal.coe_ne_top), setLIntegral_one,
    mul_comm, ← setLIntegral_const]
  refine (setLIntegral_mono' (hW.measurableSet.inter hS) fun y hy => ?_).trans
    (lintegral_mono_set inter_subset_right)
  rw [← ENNReal.ofReal_toReal (chartDensity_ne_top he x₀ hy.2.1)]
  exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hy.1.2.le)

/-- The estimate near a point. -/
theorem exists_setLIntegral_comp_le_nhds (μ : Measure F) [μ.IsAddHaarMeasure]
    (he : IsLocalFrameOn I E ∞ e univ) {Φ : R × F → M} {p : R × F}
    (hΦ : ContMDiffAt 𝓘(ℝ, R × F) I 1 Φ p)
    (hd : Function.Bijective fun v : F => mfderiv 𝓘(ℝ, R × F) I Φ p (0, v)) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 p, ∀ (r : R) (f : M → ℝ≥0∞), Measurable f →
      ∫⁻ z in {z | (r, z) ∈ U}, f (Φ (r, z)) ∂μ ≤ C * ∫⁻ x, f x ∂frameVolume e := by
  have hdim : finrank ℝ F = finrank ℝ E := (LinearEquiv.ofBijective
    ((show R × F →L[ℝ] E from mfderiv 𝓘(ℝ, R × F) I Φ p : R × F →ₗ[ℝ] E) ∘ₗ LinearMap.inr ℝ R F)
    hd).finrank_eq
  have hg : HasStrictFDerivAt (fun q => extChartAt I (Φ p) (Φ q))
      (show R × F →L[ℝ] E from mfderiv 𝓘(ℝ, R × F) I Φ p) p := by
    have h1 := (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id] at h1
    exact ContDiffAt.hasStrictFDerivAt' (contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt (n := 1)).comp p hΦ)) (hasFDerivWithinAt_univ.1 h1) one_ne_zero
  obtain ⟨C₁, U₁, hU₁, h₁⟩ := exists_norm_sub_le_of_hasStrictFDerivAt hg hd.injective
  obtain ⟨C₂, h₂⟩ := exists_measure_le_mul_image μ (finBasis ℝ E).addHaar hdim C₁
  obtain ⟨C₃, W, hW, h₃⟩ := exists_volume_preimage_le he (Φ p)
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ U₁ ∧ ContinuousAt Φ q ∧ Φ q ∈ (extChartAt I (Φ p)).source ∧
      extChartAt I (Φ p) (Φ q) ∈ W := by
    filter_upwards [hU₁, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hΦ,
      hΦ.continuousAt.eventually (extChartAt_source_mem_nhds (I := I) (Φ p)),
      hg.continuousAt.eventually hW] with q h1 h2 h3 h4
    exact ⟨h1, h2.continuousAt, h3, h4⟩
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hnear
  refine ⟨C₂ * C₃, U, hUo.mem_nhds hpU, fun r f hf => ?_⟩
  set V : Set F := {z | (r, z) ∈ U}
  have hV : IsOpen V := hUo.preimage (by fun_prop)
  have hc : AEMeasurable (fun z => Φ (r, z)) (μ.restrict V) :=
    ContinuousOn.aemeasurable (fun z hz => ((hU _ hz).2.1.comp (f := fun z => (r, z))
      (by fun_prop)).continuousWithinAt) hV.measurableSet
  have hle : (μ.restrict V).map (fun z => Φ (r, z)) ≤ (C₂ * C₃) • frameVolume e := by
    refine Measure.le_iff.2 fun t ht => ?_
    rw [Measure.map_apply_of_aemeasurable hc ht, Measure.restrict_apply' hV.measurableSet]
    refine (h₂ (fun z => extChartAt I (Φ p) (Φ (r, z))) _ fun z hz z' hz' =>
      h₁ r z z' (hU _ hz.2).1 (hU _ hz'.2).1).trans ?_
    refine (mul_le_mul_right ((measure_mono ?_).trans (h₃ t ht)) _).trans_eq ?_
    · rintro _ ⟨z, hz, rfl⟩
      have h := hU _ hz.2
      refine ⟨h.2.2.2, (extChartAt I (Φ p)).map_source h.2.2.1, ?_⟩
      rw [mem_preimage, (extChartAt I (Φ p)).left_inv h.2.2.1]
      exact hz.1
    · rw [← mul_assoc]
      rfl
  calc ∫⁻ z in V, f (Φ (r, z)) ∂μ = ∫⁻ x, f x ∂(μ.restrict V).map fun z => Φ (r, z) :=
        (lintegral_map' hf.aemeasurable hc).symm
    _ ≤ ∫⁻ x, f x ∂((C₂ * C₃) • frameVolume e) := lintegral_mono' hle le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- **Families of maps which sweep the manifold**: integrals along the maps are bounded by integrals
over the manifold. -/
theorem exists_setLIntegral_comp_le (μ : Measure F) [μ.IsAddHaarMeasure]
    (he : IsLocalFrameOn I E ∞ e univ) {Φ : R × F → M} {K : Set (R × F)} (hK : IsCompact K)
    (hΦ : ∀ p ∈ K, ContMDiffAt 𝓘(ℝ, R × F) I 1 Φ p)
    (hd : ∀ p ∈ K, Function.Bijective fun v : F => mfderiv 𝓘(ℝ, R × F) I Φ p (0, v)) :
    ∃ C : ℝ≥0, ∀ (r : R) (f : M → ℝ≥0∞), Measurable f →
      ∫⁻ z in {z | (r, z) ∈ K}, f (Φ (r, z)) ∂μ ≤ C * ∫⁻ x, f x ∂frameVolume e := by
  refine hK.induction_on (p := fun T => ∃ C : ℝ≥0, ∀ (r : R) (f : M → ℝ≥0∞), Measurable f →
    ∫⁻ z in {z | (r, z) ∈ T}, f (Φ (r, z)) ∂μ ≤ C * ∫⁻ x, f x ∂frameVolume e) ?_ ?_ ?_
    fun p hp => ?_
  · exact ⟨0, fun r f _ => by simp⟩
  · rintro T T' hT ⟨C, hC⟩
    exact ⟨C, fun r f hf => (lintegral_mono_set (preimage_mono hT)).trans (hC r f hf)⟩
  · rintro T T' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun r f hf =>
      (lintegral_union_le _ {z | (r, z) ∈ T} {z | (r, z) ∈ T'}).trans ?_⟩
    rw [ENNReal.coe_add, add_mul]
    exact add_le_add (hC r f hf) (hC' r f hf)
  · obtain ⟨C, U, hU, h⟩ := exists_setLIntegral_comp_le_nhds μ he (hΦ p hp) (hd p hp)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, C, h⟩

end FurtherProofs.PropertyP
