/-
Connections which no gauge transformation carries to each other are separated.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalRellich
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# The distance of two classes of connections

On a compact framed manifold, bounded functions which nearly solve the equations `∂ᵢ g = Lᵢ g` in
square mean have a subsequence which converges to a solution.  So, if a connection is not a
transform of another one, its transforms keep a distance from the other one.

## Main results

* `FurtherProofs.PropertyP.exists_subseq_tendsto_of_frameDeriv`: the limit.
* `FurtherProofs.PropertyP.exists_lt_eLpNorm_gaugeTransform_sub`: the distance in square mean.
* `FurtherProofs.PropertyP.exists_lt_norm_gaugeTransform_sub`: the largest distance.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {ι : Type*} [Fintype ι] {f : ι → (x : N) → TangentSpace I x}

/-- **Bounded functions with nearly prescribed derivatives** have a subsequence which converges to
a function with these derivatives. -/
theorem exists_subseq_tendsto_of_frameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hf : IsLocalFrameOn I E ∞ f univ) {L : ι → N → V →L[ℝ] V}
    (hL : ∀ i, ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (L i)) {g : ℕ → N → V}
    (hg : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (g n)) {C : ℝ} (hC : ∀ n y, ‖g n y‖ ≤ C)
    (hd : ∀ i, Tendsto (fun n => eLpNorm (fun y => frameDeriv f i (g n) y - L i y (g n y)) 2
      (frameVolume f)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : N → V), StrictMono φ ∧ ContMDiff I 𝓘(ℝ, V) ∞ w ∧
      (∀ i y, frameDeriv f i w y = L i y (w y)) ∧
        ∀ᵐ y ∂frameVolume f, Tendsto (fun n => g (φ n) y) atTop (𝓝 (w y)) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  set μ := frameVolume f
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hcont : ∀ n i, Continuous (frameDeriv f i (g n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i).continuous (hg n) (by simp)
  have hcontL : ∀ n i, Continuous fun y => L i y (g n y) := fun n i =>
    (hL i).continuous.clm_apply (hg n).continuous
  have hmem : ∀ {h : N → V}, Continuous h → MemLp h 2 μ := fun hh =>
    hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjet : ∀ n, IsLocalJet hf (g n) fun i => frameDeriv f i (g n) := fun n =>
    ⟨fun K _ => (hmem (hg n).continuous).restrict K, fun i K _ => (hmem (hcont n i)).restrict K,
      fun i => isWeakFrameDeriv_frameDeriv hf i ((hg n).of_le (by simp))⟩
  choose a ha using fun i => isCompact_univ.exists_bound_of_continuousOn (f := L i)
    (hL i).continuous.continuousOn
  have hLb : ∀ n i y, ‖L i y (g n y)‖ ≤ (∑ i, |a i|) * C := fun n i y => by
    have h1 : ‖L i y‖ ≤ ∑ i, |a i| := (ha i y (mem_univ y)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    exact ((L i y).le_opNorm _).trans
      (mul_le_mul h1 (hC n y) (norm_nonneg _) ((norm_nonneg _).trans h1))
  have hb : ∀ i, ∃ b : ℝ≥0, ∀ n, eLpNorm (frameDeriv f i (g n)) 2 μ ≤ b := fun i => by
    obtain ⟨b, hb⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp (hd i)).bddAbove_range
    refine ⟨b + (eLpNorm (fun _ : N => (∑ i, |a i|) * C) 2 μ).toNNReal, fun n => ?_⟩
    have h1 := eLpNorm_add_le (μ := μ) (p := 2) ((hcont n i).sub (hcontL n i)).aestronglyMeasurable
      (hcontL n i).aestronglyMeasurable one_le_two
    rw [sub_add_cancel] at h1
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (memLp_const _).eLpNorm_ne_top]
    refine h1.trans (add_le_add ?_ (eLpNorm_mono fun y => (hLb n i y).trans (le_abs_self _)))
    rw [← ENNReal.coe_toNNReal (hmem ((hcont n i).sub (hcontL n i))).eLpNorm_ne_top]
    exact ENNReal.coe_le_coe.2 (hb (mem_range_self n))
  choose b hb using hb
  obtain ⟨φ, v, hφ, hv, hae⟩ := exists_subseq_convergesLocally hjet fun K _ => by
    refine ⟨max (eLpNorm (fun _ : N => C) 2 μ).toNNReal (∑ i, b i), fun n => ?_⟩
    rw [ENNReal.coe_max, ENNReal.coe_toNNReal (memLp_const _).eLpNorm_ne_top]
    exact ⟨((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_mono fun y => (hC n y).trans (le_abs_self _))).trans (le_max_left _ _), fun i =>
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hb i n).trans
          (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := b) (fun _ _ => zero_le)
            (Finset.mem_univ i))))).trans (le_max_right _ _)⟩
  have hvL : IsLocalJet hf v fun i y => L i y (v y) := ⟨fun K hK => (hv K hK).2.1, fun i K hK =>
    (convergesInMean_field (hL i).continuous hK ENNReal.ofNat_ne_top (hv K hK)).2.1, fun i => by
    refine isWeakFrameDeriv_of_convergesLocally (F := fun n => g (φ n))
      (fun n => (hjet (φ n)).isWeakFrameDeriv i) (ConvergesLocally.of_two hv)
      (ConvergesLocally.of_two fun K hK => ?_)
    have h1 : ConvergesInMean 2 (μ.restrict K)
        (fun n y => frameDeriv f i (g (φ n)) y - L i y (g (φ n) y)) 0 := by
      refine ⟨fun n => (hmem ((hcont _ i).sub (hcontL _ i))).restrict K, MemLp.zero, ?_⟩
      simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hd i).comp hφ.tendsto_atTop) (fun _ => zero_le)
          fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    exact (h1.add (convergesInMean_field (hL i).continuous hK ENNReal.ofNat_ne_top (hv K hK))
      ).congr (fun n => ae_of_all _ fun y => sub_add_cancel _ _) (ae_of_all _ fun y => zero_add _)⟩
  obtain ⟨w, hw, hvw, hwd⟩ := hvL.exists_contMDiff hL
  refine ⟨φ, w, hφ, hw, hwd, ?_⟩
  filter_upwards [hae, hvw] with y h1 h2
  rwa [h2] at h1

variable {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {X Y : ι → N → ℍ[ℝ]}

/-- **Connections which are not equivalent keep a distance** in square mean from each other,
whatever gauge transformation is applied. -/
theorem exists_lt_eLpNorm_gaugeTransform_sub (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hX : IsConnection I q X) (hY : IsConnection I q Y) (hXY : ¬IsGaugeEquivalent f q X Y) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ u ∈ gaugeGroup I q, ∃ i,
      ε < eLpNorm (gaugeTransform f u X i - Y i) 2 (frameVolume f) := by
  by_contra! h
  choose u hu hd using fun n : ℕ => h (1 / ((n : ℝ≥0) + 1)) (by positivity)
  set L : ι → N → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun i y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (Y i y) -
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (X i y) with hLdef
  have hL : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (L i) := fun i =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contMDiff.comp (hY i).1).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contMDiff.comp (hX i).1)
  have hdef : ∀ (g : N → ℍ[ℝ]) i y, defect f X Y g i y = frameDeriv f i g y - L i y (g y) :=
    fun g i y => by
      simp only [defect, hLdef, sub_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply']
      abel
  have := isOpenPosMeasure_frameVolume hf
  obtain ⟨φ, w, -, hw, hwd, hlim⟩ := exists_subseq_tendsto_of_frameDeriv hf hL (fun n => (hu n).1)
    (fun n y => ((hu n).2.1 y).le) fun i => by
      have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
        ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun n => (eLpNorm_congr_norm_ae (ae_of_all _ fun y => ?_)).trans_le (hd n i)
      rw [← hdef, ← norm_gaugeTransform_sub ((hu n).2.1 y)]
      rfl
  have h1 : ∀ y, ‖w y‖ = 1 := congrFun ((Continuous.ae_eq_iff_eq (frameVolume f)
    hw.continuous.norm continuous_const).1 <| hlim.mono fun y hy =>
      tendsto_nhds_unique hy.norm (tendsto_const_nhds.congr fun n => ((hu (φ n)).2.1 y).symm))
  refine hXY ⟨w, ⟨hw, h1, fun γ => congrFun ((Continuous.ae_eq_iff_eq (frameVolume f)
    ((hw.continuous.comp (ht.contMDiff_smul γ).continuous).mul continuous_const)
    (continuous_const.mul hw.continuous)).1 ?_)⟩, funext₂ fun i y => ?_⟩
  · filter_upwards [hlim, (ht.measurePreserving γ).quasiMeasurePreserving.ae hlim] with y hy hγ
    exact tendsto_nhds_unique (hγ.mul_const _) ((hy.const_mul _).congr fun n =>
      ((hu (φ n)).2.2 γ y).symm)
  · rw [← sub_eq_zero, gaugeTransform_sub (norm_ne_zero_iff.1 (by simp [h1])), hdef, hwd, sub_self,
      mul_zero]

/-- Connections which are not equivalent keep a distance from each other at some point. -/
theorem exists_lt_norm_gaugeTransform_sub (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hX : IsConnection I q X) (hY : IsConnection I q Y) (hXY : ¬IsGaugeEquivalent f q X Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ gaugeGroup I q, ∃ i y, ε < ‖gaugeTransform f u X i y - Y i y‖ := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨ε, hε, h⟩ := exists_lt_eLpNorm_gaugeTransform_sub hf ht hX hY hXY
  set V := ((frameVolume f) univ ^ (2 : ℝ≥0∞).toReal⁻¹).toNNReal
  have hV : (frameVolume f) univ ^ (2 : ℝ≥0∞).toReal⁻¹ = V := (ENNReal.coe_toNNReal
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))).symm
  refine ⟨ε / (V + 1), by positivity, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := h u hu
  by_contra! h1
  refine hi.not_ge ((eLpNorm_le_of_ae_bound (ae_of_all _ (h1 i))).trans ?_)
  rw [hV, show (ε / (V + 1) : ℝ) = ((ε / (V + 1) : ℝ≥0) : ℝ) by push_cast; rfl,
    ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc']
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm]
  gcongr
  exact le_self_add

end FurtherProofs.PropertyP
