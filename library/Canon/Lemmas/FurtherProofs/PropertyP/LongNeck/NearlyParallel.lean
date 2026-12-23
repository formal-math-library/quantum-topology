/-
Gauge transformations which nearly preserve a connection without parallel functions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Nearly parallel functions

Let a connection on a compact framed manifold have no parallel twisted functions with imaginary
values.  Then the supremum of a twisted function with imaginary values is bounded by that of its
covariant derivatives.  So a gauge transformation which carries the connection to a nearby one is
close to `1` or to `-1` at each point.

## Main results

* `FurtherProofs.PropertyP.exists_norm_le_of_covDeriv`: the bound.
* `FurtherProofs.PropertyP.exists_norm_sub_one_le`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {f : ι → (x : N) → TangentSpace I x} {A : ι → N → ℍ[ℝ]}

/-- The norm of a function changes slowly if its covariant derivatives are small. -/
theorem abs_frameDeriv_sq_norm_le {h : N → ℍ[ℝ]} {y : N} {i : ι} (hA : (A i y).re = 0)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) h y) :
    |frameDeriv f i (fun z => ‖h z‖ ^ 2) y| ≤ 2 * (‖h y‖ * ‖covDeriv f A h i y‖) := by
  have h1 : (fun z => ‖h z‖ ^ 2) = fun z => ⟪h z, h z⟫ :=
    funext fun z => (real_inner_self_eq_norm_sq _).symm
  rw [h1, frameDeriv_fun_inner hA hh hh, real_inner_comm, ← two_mul, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two

/-- The covariant derivatives of the imaginary part. -/
theorem covDeriv_im_eq {u : N → ℍ[ℝ]} {y : N} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u y) (i : ι) :
    covDeriv f A (fun z => (u z).im) i y = (defect f A A u i y).im := by
  have h1 : frameDeriv f i (fun z => (u z).im) y = (frameDeriv f i u y).im :=
    frameDeriv_clm_apply f i imaginaryPart hu
  have h2 : (⁅A i y, u y⁆).im = ⁅A i y, (u y).im⁆ := by
    rw [Ring.lie_def, Ring.lie_def]
    ext <;> simp <;> ring
  rw [covDeriv, h1, ← h2, defect, add_sub_assoc, ← Ring.lie_def, Quaternion.im_add]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [I.Boundaryless] [T2Space N] [CompactSpace N] [Fintype ι]
  [Nonempty ι] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- **Twisted functions are bounded by their covariant derivatives**, if no such function is
parallel. -/
theorem exists_norm_le_of_covDeriv (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hA : IsConnection I q A)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f A h i y = 0) → h = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) →
      IsTwisted q h → ∀ B : ℝ, (∀ i y, ‖covDeriv f A h i y‖ ≤ B) → ∀ y, ‖h y‖ ≤ C * B := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isOpenPosMeasure_frameVolume hf
  set μ := frameVolume f
  by_contra! hc
  -- functions of norm one with small derivatives
  have hg : ∀ n : ℕ, ∃ g : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ y, (g y).re = 0) ∧
      IsTwisted q g ∧ (∀ y, ‖g y‖ ≤ 1) ∧ (∃ y, ‖g y‖ = 1) ∧
        ∀ i y, ‖covDeriv f A g i y‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨h, hs, hre, hq, B, hB, y, hy⟩ := hc (n + 1) (by positivity)
    obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMaxOn ⟨y, mem_univ y⟩
      hs.continuous.norm.continuousOn
    have hmax : ∀ z, ‖h z‖ ≤ ‖h y₁‖ := fun z => hy₁ (mem_univ z)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (Classical.arbitrary ι) y)
    have hS : (n + 1) * B < ‖h y₁‖ := hy.trans_le (hmax y)
    have hS0 : 0 < ‖h y₁‖ := lt_of_le_of_lt (by positivity) hS
    refine ⟨fun z => ‖h y₁‖⁻¹ • h z, (contDiff_const_smul _).comp_contMDiff hs,
      fun z => by simp [hre], fun g z => by simp only [hq g z, mul_smul_comm, smul_mul_assoc],
      fun z => ?_, ⟨y₁, ?_⟩, fun i z => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_le_one₀ hS0]
      exact hmax z
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hS0.ne']
    · rw [covDeriv_fun_smul A mdifferentiableAt_const (hs.mdifferentiableAt (by simp)),
        frameDeriv_fun_const, zero_smul, add_zero, norm_smul, norm_inv, norm_norm,
        inv_mul_le_iff₀ hS0, mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith [hB i z]
  choose g hgs hgre hgq hg1 hgmax hgd using hg
  have hgm : ∀ n y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (g n) y := fun n y =>
    (hgs n).mdifferentiableAt (by simp)
  -- a subsequence converges to a parallel function
  set L : ι → N → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun i y => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A i y) -
    ContinuousLinearMap.mul ℝ ℍ[ℝ] (A i y) with hLdef
  have hL : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (L i) := fun i =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contMDiff.comp (hA i).1).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contMDiff.comp (hA i).1)
  have hLcov : ∀ (h : N → ℍ[ℝ]) i y, frameDeriv f i h y = covDeriv f A h i y + L i y (h y) :=
    fun h i y => by
      simp only [covDeriv, hLdef, Ring.lie_def, sub_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply']
      abel
  have hcont : ∀ n i, Continuous (frameDeriv f i (g n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf i).continuous (hgs n) (by simp)
  have hmem : ∀ {h : N → ℍ[ℝ]}, Continuous h → MemLp h 2 μ := fun hh =>
    hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjet : ∀ n, IsLocalJet hf (g n) fun i => frameDeriv f i (g n) := fun n =>
    ⟨fun K _ => (hmem (hgs n).continuous).restrict K, fun i K _ => (hmem (hcont n i)).restrict K,
      fun i => isWeakFrameDeriv_frameDeriv hf i ((hgs n).of_le (by simp))⟩
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ i y, ‖L i y‖ ≤ a := by
    choose b hb using fun i => isCompact_univ.exists_bound_of_continuousOn (f := L i)
      (hL i).continuous.continuousOn
    exact ⟨∑ i, |b i|, fun i y => (hb i y (mem_univ y)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  have hbd : ∀ n i y, ‖frameDeriv f i (g n) y‖ ≤ 1 + a := fun n i y => by
    rw [hLcov]
    refine norm_add_le_of_le ((hgd n i y).trans ?_) (((L i y).le_of_opNorm_le (ha i y) _).trans ?_)
    · rw [div_le_one (by positivity)]
      simp
    · exact mul_le_of_le_one_right ((norm_nonneg (L i y)).trans (ha i y)) (hg1 n y)
  obtain ⟨φ, v, hφ, hv, hae⟩ := exists_subseq_convergesLocally hjet fun K _ => by
    have h1 : ∀ {h : N → ℍ[ℝ]} {c : ℝ}, (∀ y, ‖h y‖ ≤ c) →
        eLpNorm h 2 (μ.restrict K) ≤ eLpNorm (fun _ : N => c) 2 μ := fun hc =>
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_mono fun y => (hc y).trans (le_abs_self _))
    refine ⟨(eLpNorm (fun _ : N => 1 + |a|) 2 μ).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal (memLp_const _).eLpNorm_ne_top]
    exact ⟨h1 fun y => (hg1 n y).trans (by simp), fun i => h1 fun y => (hbd n i y).trans
      (add_le_add_right (le_abs_self a) 1)⟩
  have hε : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hvL : IsLocalJet hf v fun i y => L i y (v y) := ⟨fun K hK => (hv K hK).2.1, fun i K hK =>
    (convergesInMean_field (hL i).continuous hK ENNReal.ofNat_ne_top (hv K hK)).2.1, fun i => by
    refine isWeakFrameDeriv_of_convergesLocally (F := fun n => g (φ n))
      (fun n => (hjet (φ n)).isWeakFrameDeriv i) (ConvergesLocally.of_two hv)
      (ConvergesLocally.of_two fun K hK => ?_)
    have h1 : ConvergesInMean 2 (μ.restrict K) (fun n => covDeriv f A (g (φ n)) i) 0 := by
      refine ⟨fun n => (hmem (contMDiff_covDeriv hf (fun i => (hA i).1) (hgs _) i).continuous
        ).restrict K, MemLp.zero, ?_⟩
      simp only [sub_zero]
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hε)
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num : 0 ≤ (2 : ℝ≥0∞).toReal⁻¹)
          (measure_ne_top (μ.restrict K) univ)))
      rw [ENNReal.ofReal_zero, mul_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => eLpNorm_le_of_ae_bound (ae_of_all _ (hgd (φ n) i))
    exact (h1.add (convergesInMean_field (hL i).continuous hK ENNReal.ofNat_ne_top (hv K hK))
      ).congr (fun n => ae_of_all _ fun y => (hLcov _ i y).symm) (ae_of_all _ fun y => zero_add _)⟩
  obtain ⟨w, hw, hvw, hwd⟩ := hvL.exists_contMDiff hL
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun n => g (φ n) y) atTop (𝓝 (w y)) := by
    filter_upwards [hae, hvw] with y h1 h2
    rwa [h2] at h1
  have hw0 : w = 0 := by
    refine h0 w hw (congrFun ((Continuous.ae_eq_iff_eq μ
      (realPart.continuous.comp hw.continuous) continuous_const).1 ?_)) (fun γ => congrFun
        ((Continuous.ae_eq_iff_eq μ (hw.continuous.comp (ht.contMDiff_smul γ).continuous)
          ((twistValue q γ).continuous.comp hw.continuous)).1 ?_)) fun i y => ?_
    · filter_upwards [hlim] with y hy
      exact tendsto_nhds_unique ((realPart.continuous.tendsto _).comp hy)
        (tendsto_const_nhds.congr fun n => (hgre (φ n) y).symm)
    · filter_upwards [hlim, (ht.measurePreserving γ).quasiMeasurePreserving.ae hlim] with y hy hγ
      exact tendsto_nhds_unique hγ ((((twistValue q γ).continuous.tendsto _).comp hy).congr
        fun n => (hgq (φ n) γ y).symm)
    · have h1 := hLcov w i y
      rwa [hwd, right_eq_add] at h1
  -- so the norms tend to zero uniformly
  have hunif : TendstoUniformly (fun n y => ‖g (φ n) y‖ ^ 2) 0 atTop := by
    rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
      Metric.tendstoLocallyUniformly_iff]
    intro δ hδ z
    obtain ⟨V, K, C, hVo, hzV, -, -, -, -, hC⟩ :=
      exists_norm_sub_le_of_frameDeriv hf isOpen_univ (mem_univ z)
    obtain ⟨p, hp, hpV⟩ := (Measure.dense_of_ae hlim).exists_mem_open hVo ⟨z, hzV⟩
    have h1 : ∀ n, ∀ y ∈ V, ‖g (φ n) y‖ ^ 2 ≤ ‖g (φ n) p‖ ^ 2 + C * (2 * (1 / ((φ n : ℝ) + 1))) :=
      fun n y hy => by
        have h2 := hC (fun y => ‖g (φ n) y‖ ^ 2) (2 * (1 / ((φ n : ℝ) + 1))) (by positivity)
          (fun y _ => ((contDiff_norm_sq ℝ).comp_contMDiff (hgs _)).mdifferentiableAt (by simp))
          (fun y _ i => (abs_frameDeriv_sq_norm_le ((hA i).2.1 y) (hgm _ y)).trans
            (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hg1 _ y)).trans
              (hgd _ i y)) zero_le_two)) y hy p hpV
        rw [Real.norm_eq_abs] at h2
        linarith [le_abs_self (‖g (φ n) y‖ ^ 2 - ‖g (φ n) p‖ ^ 2)]
    have h2 : Tendsto (fun n => ‖g (φ n) p‖ ^ 2 + C * (2 * (1 / ((φ n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => g (φ n) p) atTop (𝓝 (w p)) := hp
      simpa [hw0] using (h3.norm.pow 2).add ((hε.const_mul 2).const_mul C)
    refine ⟨V, hVo.mem_nhds hzV, ?_⟩
    filter_upwards [h2.eventually_lt_const hδ] with n hn y hy
    rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)]
    exact (h1 n y hy).trans_lt hn
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hunif 1 one_pos).exists
  obtain ⟨y, hy⟩ := hgmax (φ n)
  have h1 := hn y
  simp [hy] at h1

/-- **Gauge transformations which nearly preserve the connection** are close to `1` or to `-1` at
each point. -/
theorem exists_norm_sub_one_le (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist f q)
    (hA : IsConnection I q A)
    (h0 : ∀ h : N → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h → (∀ y, (h y).re = 0) → IsTwisted q h →
      (∀ i y, covDeriv f A h i y = 0) → h = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ gaugeGroup I q, ∀ B : ℝ, (∀ i y, ‖defect f A A u i y‖ ≤ B) →
      ∀ y, ‖u y - 1‖ ≤ C * B ∨ ‖u y + 1‖ ≤ C * B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_covDeriv hf ht hA h0
  refine ⟨2 * C, by positivity, fun u hu B hB y => ?_⟩
  have hq : IsTwisted q u := fun g y => by
    rw [← hu.2.2, mul_assoc, mul_inv_cancel₀ (ht.ne_zero g), mul_one]
  have h1 : ‖(u y).im‖ ≤ C * B :=
    hC (fun z => (u z).im) (imaginaryPart.contDiff.comp_contMDiff hu.1) (fun z => re_im _)
      (hq.im ht.ne_zero) B (fun i z => by
        rw [covDeriv_im_eq (hu.1.mdifferentiableAt (by simp))]
        exact (norm_im_le _).trans (hB i z)) y
  have h2 := sq_re_add_sq_norm_im (u y)
  have h3 := sq_re_add_sq_norm_im (u y - 1)
  have h4 := sq_re_add_sq_norm_im (u y + 1)
  have h5 : ‖u y‖ = 1 := hu.2.1 y
  rw [h5] at h2
  simp only [Quaternion.re_sub, Quaternion.re_add, Quaternion.re_one, Quaternion.im_sub,
    Quaternion.im_add, Quaternion.im_one, sub_zero, add_zero] at h3 h4
  have h6 := norm_nonneg (u y).im
  rcases le_total 0 (u y).re with h | h
  · refine Or.inl (abs_le_of_sq_le_sq' ?_ ?_).2 <;> nlinarith
  · refine Or.inr (abs_le_of_sq_le_sq' ?_ ?_).2 <;> nlinarith

end FurtherProofs.PropertyP
