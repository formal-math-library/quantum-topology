/-
Functions which are zero near a point, one outside a small set, and nearly constant in the mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillPerturbation

/-!
# Small cut-offs

On a four-manifold there are functions which are zero near a given point, one outside a small set,
and whose derivative is small in the mean: points have capacity zero.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_small_cutoff`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Metric MeasureTheory Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] (T : MetricFrame I M 4)

/-- **Small cut-offs** near a point. -/
theorem exists_small_cutoff {x : M} {N : Set M} (hN : N ∈ 𝓝 x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (Y : M → ℝ) (S : Set M) (c : ℝ), ContMDiff I 𝓘(ℝ) ∞ Y ∧ Y =ᶠ[𝓝 x] 0 ∧ MeasurableSet S ∧
      S ⊆ N ∧ (∀ y ∉ S, Y y = 1) ∧ 1 ≤ c ∧
      (∀ y i, |frameDeriv T.frame i Y y| ≤ S.indicator (fun _ => c) y) ∧
      ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (S.indicator fun _ => c) p T.volume ≤ ε := by
  set k := T.index x
  have ho : IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have ht := isTwist_trivialGroup (T.gaugeFrame k)
  obtain ⟨C, hC, hcut⟩ := PropertyP.exists_invariant_cutoff I (T.piece k)
  obtain ⟨C', hC', hconst⟩ := PropertyP.exists_eLpNorm_const_translates_le (I := I)
    (M := T.piece k) (G := TrivialGroup (T.piece k))
  obtain ⟨p, r, R, hp, hp0, hpN⟩ := PropertyP.exists_isFrameChart he ⟨x, T.mem_source_index x⟩
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) (θ := 1 / 8) (by norm_num)
  -- the radius
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hρR, hρε⟩ : ∃ ρ : ℝ, ρ ∈ Ioo 0 1 ∧ 2 * ρ < R ∧
      ENNReal.ofReal (C' * (C + 1) * ρ ^ (2 / 3 : ℝ)) ≤ ε := by
    have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (C' * (C + 1) * ρ ^ (2 / 3 : ℝ))) (𝓝[>] 0)
        (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (2 / 3) (.inr (by norm_num))).tendsto.const_mul
        (C' * (C + 1))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      simpa using ENNReal.tendsto_ofReal h
    have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ∈ Ioo 0 (R / 2) := Ioo_mem_nhdsGT (half_pos hp.pos)
    obtain ⟨ρ, h3, h4, h5⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
      (h2.and (h1.eventually (ge_mem_nhds hε)))).exists
    exact ⟨ρ, h3, by linarith [h4.2], h5⟩
  obtain ⟨Y, hY, -, hY0, hY1, hYd⟩ :=
    hcut hp le_rfl ht (fun g y _ _ => Subsingleton.elim _ _) hρ hρR
  set B := p '' ball 0 (2 * ρ) with hB
  have hBo : IsOpen B := (hp.mono (by positivity) hρR.le).isOpen_image
  have hY1' (y : T.piece k) (hy : y ∉ B) : Y y = 1 :=
    (hY1 y fun g => by rwa [smul_trivialGroup]).1
  set Y' : M → ℝ := Function.extend Subtype.val Y 1 with hY'
  have hYk (y : T.piece k) : Y' y = Y y := Subtype.val_injective.extend_apply _ _ y
  have hone (y : M) (hy : y ∉ Subtype.val '' B) : Y' y = 1 := by
    by_cases h : y ∈ T.source k
    · exact (hYk ⟨y, h⟩).trans (hY1' _ fun h' => hy ⟨_, h', rfl⟩)
    · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => h (hz ▸ z.2)
  have hev (y : M) (hy : y ∉ T.source k) : Y' =ᶠ[𝓝 y] fun _ => 1 := by
    have hK : IsCompact (Subtype.val '' (p '' closedBall 0 (2 * ρ))) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono
        (closedBall_subset_ball hρR))).image continuous_subtype_val
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hy (hz ▸ z.2)] with z hz
    exact hone z fun h' => hz (image_mono (image_mono ball_subset_closedBall) h')
  have hs : ContMDiff I 𝓘(ℝ) ∞ Y' := fun y => by
    by_cases h : y ∈ T.source k
    · have h1 : (fun z : T.piece k => Y' z) = Y := funext hYk
      exact (contMDiffAt_subtype_iff (x := (⟨y, h⟩ : T.piece k))).1 (h1 ▸ hY _)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hev y h)
  refine ⟨Y', Subtype.val '' B, (C + 1) / ρ, hs, ?_, (ho.isOpenMap _ hBo).measurableSet, ?_, hone,
    (one_le_div hρ).2 (by linarith), fun y i => ?_, fun q hq => ?_⟩
  · have h1 : p '' ball 0 ρ ∈ 𝓝 (p 0) :=
      (hp.mono hρ (by linarith)).isOpen_image.mem_nhds (mem_image_of_mem p (mem_ball_self hρ))
    rw [hp0] at h1
    filter_upwards [ho.image_mem_nhds.2 h1]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hYk, hY0 z (mem_ball_zero_iff.1 hz).le, Pi.zero_apply]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hpN ⟨z, ball_subset_ball hρR.le hz, rfl⟩
  · by_cases h : y ∈ T.source k
    · have h1 := T.norm_frameDeriv_le (x := (⟨y, h⟩ : T.piece k))
        (hs.mdifferentiable (by simp) _) i
      simp only [hYk, Real.norm_eq_abs] at h1
      refine h1.trans ?_
      by_cases h2 : (⟨y, h⟩ : T.piece k) ∈ B
      · have h3 : y ∈ Subtype.val '' B := ⟨_, h2, rfl⟩
        rw [indicator_of_mem h3]
        exact (hYd _).trans (by gcongr; linarith)
      · simp only [(hY1 _ fun g => by rwa [smul_trivialGroup]).2, abs_zero, Finset.sum_const_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
    · have h1 : frameDeriv T.frame i Y' y = 0 := by
        unfold frameDeriv
        rw [(hev y h).mfderiv_eq, mfderiv_const]
        rfl
      rw [h1, abs_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  · have hq' : 1 ≤ q ∧ q ≠ ⊤ ∧ 2 / 3 ≤ 4 / q.toReal - 1 := by
      rcases hq with rfl | rfl
      · exact ⟨one_le_two, by simp, by norm_num⟩
      · refine ⟨(ENNReal.toReal_le_toReal (by simp) (by finiteness)).1 ?_, by finiteness, ?_⟩ <;>
          norm_num [ENNReal.toReal_div]
    rw [← T.eLpNorm_comp_val (k := k) fun y hy => ?_]
    · have h1 := hconst hp ht hρ hρR hq'.1 hq'.2.1 measurableSet_ball subset_rfl hBo.measurableSet
        ((C + 1) / ρ)
      have h2 : ⋃ g : TrivialGroup (T.piece k), (fun x => g • x) '' (p '' ball 0 (2 * ρ)) = B := by
        simp only [smul_trivialGroup, image_id', iUnion_const, hB]
      have h3 : (fun y : T.piece k => (Subtype.val '' B).indicator (fun _ => (C + 1) / ρ) (y : M)) =
          B.indicator fun _ => (C + 1) / ρ := funext fun y => by
        by_cases hy : y ∈ B <;> simp [hy, Subtype.val_injective.mem_set_image]
      rw [h3, ← h2]
      refine h1.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hρε)
      rw [abs_of_nonneg (by positivity), mul_assoc, mul_assoc, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub_one hρ.ne']
      gcongr _ * (_ * ?_)
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hq'.2.2
    · obtain ⟨z, _, rfl⟩ := mem_of_indicator_ne_zero hy
      exact z.2

end FurtherProofs.InstantonKnot.MetricFrame
