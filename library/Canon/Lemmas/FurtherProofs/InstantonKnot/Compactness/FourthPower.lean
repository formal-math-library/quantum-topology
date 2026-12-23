/-
Connections with small energy are bounded in L⁴ near a point of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FourthPower

/-!
# The fourth power of the curvature

Near a point of a four-manifold let the energy of a connection be small, and let its self-dual
curvature be bounded up to a small multiple of the curvature.  Then the curvature is bounded in `L⁴`
near the point.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_eLpNorm_energyDensity_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP (FormSpace exists_chart_eLpNorm_energyDensity_le exists_isFrameChart)

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4}

/-- **Small curvature is bounded in `L⁴`** near a point. -/
theorem exists_eLpNorm_energyDensity_le (F : QuaternionBundle T) (x : M) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (Λ : ℝ) {N : Set M}, N ∈ 𝓝 x → ∃ V ∈ 𝓝 x, ∃ K : ℝ≥0, ∀ A : M → FormSpace,
      F.IsConnection A →
      ∫⁻ y in N, ENNReal.ofReal (F.energyDensity A y) ∂T.volume ≤ ENNReal.ofReal ε₀ →
      (∀ y ∈ N, ∀ i, ‖F.selfDualCurvature A i y‖ ≤ Λ + ε₀ * √(F.energyDensity A y)) →
      eLpNorm (fun y => √(F.energyDensity A y)) 4 (T.volume.restrict V) ≤ K := by
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  set z : T.piece k := ⟨x, T.mem_source_index x⟩
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  have ho : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  obtain ⟨θ₀, ε₀, hθ₀, hε₀, h⟩ := exists_chart_eLpNorm_energyDensity_le (M := T.piece k) he
  refine ⟨ε₀ / 2, half_pos hε₀, fun Λ N hN => ?_⟩
  obtain ⟨V, hVN, hVo, hxV⟩ := mem_nhds_iff.1 hN
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he z
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)) hθ₀
  set R := R₀ / 2 with hR
  have hR0 : 0 < R := half_pos hp.pos
  have hRR : R < R₀ := half_lt_self hp.pos
  obtain ⟨K, hK⟩ := h p r R₀ R (2 * Λ) hp hR0 hRR
  have hbV (y : E₄) (hy : y ∈ ball (0 : E₄) R) : (p y : M) ∈ V :=
    hpV (mem_image_of_mem p (ball_subset_ball hRR.le hy))
  have hpb : p '' ball 0 R ⊆ Subtype.val ⁻¹' V := image_subset_iff.2 hbV
  have hR2 : p '' ball 0 (R / 2) ∈ 𝓝 z := hpx ▸ (hp.mono (half_pos hR0) (by linarith)
    |>.isOpen_image.mem_nhds (mem_image_of_mem p (mem_ball_self (half_pos hR0))))
  have hU : IsOpen (Subtype.val '' (p '' ball 0 (R / 2)) : Set M) :=
    ho.isOpenMap _ (hp.mono (half_pos hR0) (by linarith)).isOpen_image
  refine ⟨Subtype.val '' (p '' ball 0 (R / 2)), ho.image_mem_nhds.2 hR2, K, fun A hA hE hΛ => ?_⟩
  have hB (i : Fin 4) := isConnection_iff.1 hA k i
  have h1 := hK (F.localForm k A) (fun i => (hB i).1) (fun i => (hB i).2.1)
    ((lintegral_mono_set hpb).trans ((le_of_eq (setLIntegral_energyDensity_localForm hA k
      hVo.measurableSet)).trans ((lintegral_mono_set fun y hy => hVN hy.1).trans (hE.trans
        (ENNReal.ofReal_le_ofReal (by linarith)))))) fun y hy i => ?_
  · refine le_trans (le_of_eq ?_) h1
    have h2 := eLpNorm_comp_val_piece T k (fun y => √(F.energyDensity A y)) 4 hU.measurableSet
    rw [preimage_image_eq _ Subtype.val_injective, inter_eq_left.2
      (image_subset_iff.2 fun y _ => y.2)] at h2
    rw [← h2]
    refine congrArg (fun f => eLpNorm f 4 _) (funext fun y => ?_)
    rw [energyDensity_localForm (hA.1.isDiffAt _)]
  · have h2 := hΛ y (hVN (hpb hy))
    have h3 := sum_norm_selfDualCurvature_localForm_sq hA (k := k) y
    rw [energyDensity_localForm (hA.1.isDiffAt _)]
    set e := √(F.energyDensity A y)
    have h4 : 0 ≤ Λ + ε₀ / 2 * e := (norm_nonneg _).trans (h2 0)
    refine le_of_sq_le_sq ?_ (by linarith)
    refine (Finset.single_le_sum (f := fun i => ‖PropertyP.selfDualCurvature he (F.localForm k A) i
      y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h3.trans_le ?_)
    rw [Fin.sum_univ_three]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h2 0) 2, pow_le_pow_left₀ (norm_nonneg _) (h2 1) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h2 2) 2]

end FurtherProofs.InstantonKnot.QuaternionBundle
