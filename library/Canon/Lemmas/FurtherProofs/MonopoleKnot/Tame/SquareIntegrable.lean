/-
Smoothing operators on square integrable functions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Smoothing

/-!
# Smoothing operators on square integrable functions

Smoothing operators of order one on a closed three-manifold extend to bounded operators from `L²` to
`L⁴`.

## Main result

* `FurtherProofs.MonopoleKnot.IsSmoothing.exists_clm`: the extension.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open MeasureTheory Set Manifold
open FarTopology.InstantonClosed (FrameFields memLp_two_of_continuous)

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsSmoothing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {A : (Y → F) → Y → ℝ}

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Smoothing operators extend** to square integrable functions. -/
theorem exists_clm (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hA : IsSmoothing e A) :
    ∃ T : Lp F 2 (frameVolume e) →L[ℝ] Lp ℝ 4 (frameVolume e), ∀ v : Y → F,
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ v → ∀ w : Lp F 2 (frameVolume e), w =ᵐ[frameVolume e] v →
        T w =ᵐ[frameVolume e] A v := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hm (v : FrameFields he F) : MemLp (A v) 4 (frameVolume e) :=
    (hA.contMDiff he v.contMDiff).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 (r : ℝ) (v w : FrameFields he F) : A ⇑(v + r • w) = A v + r • A w :=
    hA.map_add_smul he v.contMDiff w.contMDiff r
  let i : FrameFields he F →ₗ[ℝ] Lp F 2 (frameVolume e) :=
    { toFun v := v.toLp
      map_add' _ _ := MemLp.toLp_add _ _
      map_smul' _ _ := MemLp.toLp_const_smul _ _ }
  let S : FrameFields he F →ₗ[ℝ] Lp ℝ 4 (frameVolume e) :=
    { toFun v := (hm v).toLp
      map_add' v w := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (by simpa using h0 1 v w))
      map_smul' r v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        have h1 : A 0 = 0 := by simpa using h0 (-1) 0 0
        exact MemLp.toLp_congr _ _ (.of_eq (by simpa [h1] using h0 r 0 v)) }
  have hi : DenseRange i := by
    have h : (LinearMap.range i)ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun d hd =>
      eq_zero_of_forall_inner_toLp (he := he) fun v => by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).1 hd _ (LinearMap.mem_range_self _ v)
    exact Submodule.dense_iff_topologicalClosure_eq_top.2
      ((Submodule.topologicalClosure_eq_top_iff).2 h)
  obtain ⟨C, hC⟩ := hA.exists_pow_le he
  have h1 : ∃ C : ℝ, ∀ v, ‖S v‖ ≤ C * ‖i v‖ := by
    refine ⟨C + 1, fun v =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) four_ne_zero).1 ?_⟩
    have h2 : ‖S v‖ₑ ^ 4 ≤ C * ‖i v‖ₑ ^ 4 := by
      have h3 := eLpNorm_nnreal_pow_eq_lintegral (f := A v) (μ := frameVolume e) (p := 4) (by simp)
      have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := frameVolume e) (p := 2) (by simp)
      have h5 := (hC v v.contMDiff).2
      simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h3 h4
      rw [← h3, ← h4, ← pow_mul] at h5
      rwa [← Lp.enorm_toLp (hm v),
        ← Lp.enorm_toLp (memLp_two_of_continuous he v.contMDiff.continuous)] at h5
    simp only [enorm_eq_nnnorm] at h2
    have h3 : ‖S v‖₊ ^ 4 ≤ C * ‖i v‖₊ ^ 4 := by exact_mod_cast h2
    have h4 : (C : ℝ) ≤ (C + 1) ^ 4 := by nlinarith [C.2, sq_nonneg (C : ℝ)]
    rw [mul_pow]
    exact (by exact_mod_cast h3 : ‖S v‖ ^ 4 ≤ C * ‖i v‖ ^ 4).trans (by gcongr)
  refine ⟨S.extendOfNorm i, fun v hv w hw => ?_⟩
  have h2 : w = i (.mk he v hv) := Lp.ext (hw.trans (coeFn_toLp (.mk he v hv)).symm)
  rw [h2, LinearMap.extendOfNorm_eq hi h1]
  exact (hm (.mk he v hv)).coeFn_toLp

end FurtherProofs.MonopoleKnot.IsSmoothing
