/-
Limits of functions which are bounded in a Sobolev class.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Limits of bounded sequences in Sobolev classes

If the derivatives up to the order `m` of smooth functions along a frame are bounded in square mean
and the functions converge in square mean, then the limit is of class `L²_m`: its derivatives are
weak limits of those of the functions.

## Main result

* `FurtherProofs.PropertyP.memFrameL2Sobolev_of_tendsto`: the limit.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A bounded family in a Hilbert space has a weak limit along an ultrafilter. -/
private theorem exists_tendsto_inner {α F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (l : Ultrafilter α) {v : α → F} {C : ℝ} (hv : ∀ n, ‖v n‖ ≤ C) :
    ∃ u : F, ∀ y, Tendsto (fun n => ⟪v n, y⟫) l (𝓝 ⟪u, y⟫) := by
  set w : α → WeakDual ℝ F := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ F (v n))
  obtain ⟨a, -, ha⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := F) 0 C).ultrafilter_le_nhds
    (l.map w) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun n => by
      simpa [w, Metric.mem_closedBall, dist_zero_right] using hv n)))
  refine ⟨(InnerProductSpace.toDual ℝ F).symm (WeakDual.toStrongDual a), fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous y).tendsto a).comp ha

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A family of functions which is bounded in square mean has a weak limit along an
ultrafilter. -/
private theorem exists_tendsto_integral_inner [CompleteSpace V] {α M : Type*} [MeasurableSpace M]
    {μ : Measure M} (l : Ultrafilter α) {v : α → M → V} (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    {C : ℝ≥0} (hC : ∀ n, eLpNorm (v n) 2 μ ≤ C) :
    ∃ g : M → V, MemLp g 2 μ ∧ ∀ φ : M → V, MemLp φ 2 μ →
      Tendsto (fun n => ∫ x, ⟪v n x, φ x⟫ ∂μ) l (𝓝 (∫ x, ⟪g x, φ x⟫ ∂μ)) := by
  have hm (n : α) : MemLp (v n) 2 μ := ⟨hv n, (hC n).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨u, hu⟩ := exists_tendsto_inner l (v := fun n => (hm n).toLp (v n)) (C := C) fun n => by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_coe_of_le_coe (hC n)
  refine ⟨u, Lp.memLp u, fun φ hφ => ?_⟩
  have h := hu (hφ.toLp φ)
  simp only [L2.inner_def] at h
  refine (h.congr fun n => integral_congr_ae ?_).trans_eq (congrArg 𝓝 (integral_congr_ae ?_))
  · filter_upwards [(hm n).coeFn_toLp, hφ.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hφ.coeFn_toLp] with x h2
    rw [h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} [FiniteDimensional ℝ V]

private theorem memFrameL2Sobolev_of_tendsto_inner {α : Type*} (he : IsLocalFrameOn I E ∞ e univ)
    (m : ℕ) {l : Ultrafilter α} {v : α → M → V} (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
    (hb : ∀ w : List ι, w.length ≤ m → ∃ C : ℝ≥0, ∀ n,
      eLpNorm (w.foldr (frameDeriv e) (v n)) 2 (frameVolume e) ≤ C)
    {f : M → V} (hf : MemLp f 2 (frameVolume e))
    (hlim : ∀ φ : M → V, MemLp φ 2 (frameVolume e) →
      Tendsto (fun n => ∫ x, ⟪v n x, φ x⟫ ∂frameVolume e) l
        (𝓝 (∫ x, ⟪f x, φ x⟫ ∂frameVolume e))) : MemFrameL2Sobolev he m f := by
  induction m generalizing v f with
  | zero => exact hf
  | succ m ih =>
    have := isLocallyFiniteMeasure_frameVolume he
    have hd (i : ι) (n : α) : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i (v n)) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hv n)
    have hg (i : ι) : ∃ g : M → V, MemLp g 2 (frameVolume e) ∧
        ∀ φ : M → V, MemLp φ 2 (frameVolume e) →
          Tendsto (fun n => ∫ x, ⟪frameDeriv e i (v n) x, φ x⟫ ∂frameVolume e) l
            (𝓝 (∫ x, ⟪g x, φ x⟫ ∂frameVolume e)) := by
      obtain ⟨C, hC⟩ := hb [i] (by simp)
      exact exists_tendsto_integral_inner l (fun n => (hd i n).continuous.aestronglyMeasurable) hC
    choose g hg hglim using hg
    refine ⟨hf, g, fun i => ⟨fun w hw hwc => ?_, ih (hd i) (fun w hw => ?_) (hg i) (hglim i)⟩⟩
    · have hD : Continuous fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
        (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw
          (by simp)).add ((continuous_frameDivergence he i).mul hw.continuous)
      have hDc : HasCompactSupport fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
        (hasCompactSupport_frameDeriv e i hwc).add hwc.mul_left
      have hi1 : Integrable (fun x => w x • g i x) (frameVolume e) :=
        ((hg i).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
          hw.continuous hwc
      have hi2 : Integrable (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f x)
          (frameVolume e) :=
        (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hD hDc
      refine ⟨hi1, hi2, ext_inner_left ℝ fun c => ?_⟩
      have h1 := hglim i (fun x => w x • c)
        ((hw.continuous.smul continuous_const).memLp_of_hasCompactSupport hwc.smul_right)
      have h2 := hlim (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • c)
        ((hD.smul continuous_const).memLp_of_hasCompactSupport hDc.smul_right)
      have h3 {a : M → ℝ} {u : M → V} (h : Integrable (fun x => a x • u x) (frameVolume e)) :
          ⟪c, ∫ x, a x • u x ∂frameVolume e⟫ = ∫ x, ⟪u x, a x • c⟫ ∂frameVolume e := by
        rw [← integral_inner h]
        simp only [real_inner_smul_right, real_inner_comm]
      rw [inner_neg_right, h3 hi1, h3 hi2]
      refine tendsto_nhds_unique h1 (h2.neg.congr fun n => ?_)
      obtain ⟨h4, h5, h6⟩ := isWeakFrameDeriv_frameDeriv he i ((hv n).of_le (by simp)) w hw hwc
      rw [← h3 h4, ← h3 h5, h6, inner_neg_right]
    · obtain ⟨C, hC⟩ := hb (w ++ [i]) (by simpa using hw)
      exact ⟨C, fun n => by simpa using hC n⟩

/-- **Limits of bounded sequences**: if the derivatives up to the order `m` of smooth functions are
bounded in square mean, then their limit in square mean is of class `L²_m`. -/
theorem memFrameL2Sobolev_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) {v : ℕ → M → V}
    (hv : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (v n))
    (hb : ∀ w : List ι, w.length ≤ m → ∃ C : ℝ≥0, ∀ n,
      eLpNorm (w.foldr (frameDeriv e) (v n)) 2 (frameVolume e) ≤ C)
    {f : M → V} (hf : AEStronglyMeasurable f (frameVolume e))
    (hlim : Tendsto (fun n => eLpNorm (v n - f) 2 (frameVolume e)) atTop (𝓝 0)) :
    MemFrameL2Sobolev he m f := by
  obtain ⟨C, hC⟩ := hb [] (Nat.zero_le m)
  have hvm (n : ℕ) : MemLp (v n) 2 (frameVolume e) :=
    ⟨(hv n).continuous.aestronglyMeasurable, (hC n).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  have hfm : MemLp f 2 (frameVolume e) := by
    have h : MemLp (v n₀ - f) 2 (frameVolume e) :=
      ⟨(hvm n₀).1.sub hf, hn₀.trans ENNReal.one_lt_top⟩
    simpa using (hvm n₀).sub h
  refine memFrameL2Sobolev_of_tendsto_inner he m (l := Ultrafilter.of atTop) hv hb hfm
    fun φ hφ => ?_
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
  have h1 : Tendsto (fun n => (hvm n).toLp (v n)) atTop (𝓝 (hfm.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hvm _ hfm).2 hlim
  have h2 := Filter.Tendsto.inner (𝕜 := ℝ) h1 (tendsto_const_nhds (x := hφ.toLp φ))
  simp only [L2.inner_def] at h2
  refine (h2.congr fun n => integral_congr_ae ?_).trans_eq (congrArg 𝓝 (integral_congr_ae ?_))
  · filter_upwards [(hvm n).coeFn_toLp, hφ.coeFn_toLp] with x h3 h4
    rw [h3, h4]
  · filter_upwards [hfm.coeFn_toLp, hφ.coeFn_toLp] with x h3 h4
    rw [h3, h4]

end FurtherProofs.PropertyP
