/-
Connections which are not gauge equivalent differ on a compact set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Separation of connections on a compact set

Let `A` and `B` be smooth forms on a twisted framed four-manifold which are not gauge equivalent.
Then there is a compact set on which no gauge transformation brings `A` close to `B` in the mean,
not even one which is defined only near that set.  So gauge transformations of a manifold with a
long neck separate the limits on its halves.

## Main results

* `FurtherProofs.PropertyP.exists_subseq_tendsto_gauge`,
  `FurtherProofs.PropertyP.isGaugeEquivalent_of_tendsto`: local gauge transformations which carry
  `A` to forms with limit `B` have a limit which carries `A` to `B`.
* `FurtherProofs.PropertyP.exists_le_eLpNorm_gaugeTransform_sub`: separation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}

variable (I) in
/-- The function `u` is a gauge transformation near the set `K`. -/
def IsGaugeOn (q : G → ℍ[ℝ]) (K : Set M) (u : M → ℍ[ℝ]) : Prop :=
  ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) 1 u x ∧ ‖u x‖ = 1 ∧
    ∀ g : G, g • x ∈ K → u (g • x) * q g = q g * u x

/-- **Limits of local gauge transformations.** -/
theorem exists_subseq_tendsto_gauge (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (K : CompactExhaustion M) {u : ℕ → M → ℍ[ℝ]} (hu : ∀ n, IsGaugeOn I q (K (n + 1)) (u n))
    (hlim : ∀ m, Tendsto (fun n => eLpNorm (toForm (gaugeTransform e (u n) A - B)) 2
      ((frameVolume e).restrict (K m))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (v : M → ℍ[ℝ]), StrictMono φ ∧ v ∈ gaugeGroup I q ∧ gaugeTransform e v A = B ∧
      ∀ᵐ x ∂frameVolume e, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  -- cut off the gauge transformations
  have hθ : ∀ n, ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧ tsupport θ ⊆ K (n + 1) ∧
      (∀ x ∈ K n, θ =ᶠ[𝓝 x] fun _ => 1) ∧ ∀ x, |θ x| ≤ 1 := fun n => by
    obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
      (n := (⊤ : ℕ∞)) (K.isCompact n).isClosed (K.subset_interior_succ n)
    refine ⟨θ, θ.contMDiff, closure_minimal (fun x hx => by_contra fun h => hx (hθ0 x h))
      (K.isCompact _).isClosed, fun x hx => hθ1.filter_mono (nhds_le_nhdsSet hx), fun x => ?_⟩
    exact abs_le.2 ⟨by linarith [(hθI x).1], (hθI x).2⟩
  choose θ hθs hθt hθ1 hθb using hθ
  set F : ℕ → M → ℍ[ℝ] := fun n x => θ n x • u n x with hF
  have hFs : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 (F n) := fun n => contMDiff_of_tsupport fun x hx =>
    ((hθs n).contMDiffAt.of_le (by simp)).smul
      (hu n x (hθt n (tsupport_smul_subset_left _ _ hx))).1
  have hFu : ∀ {n m}, m ≤ n → ∀ x ∈ K m, F n =ᶠ[𝓝 x] u n := fun hmn x hx => by
    filter_upwards [hθ1 _ x (K.subset hmn hx)] with y hy
    rw [hF]
    simp only [hy, one_smul]
  have hF1 : ∀ n x, ‖F n x‖ ≤ 1 := fun n x => by
    rw [hF]
    simp only [norm_smul, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (θ n)
    · rw [(hu n x (hθt n hx)).2.1, mul_one]
      exact hθb n x
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  -- the error of the equation for the derivatives
  set D : ℕ → Fin 4 → M → ℍ[ℝ] := fun n i x =>
    frameDeriv e i (F n) x - (F n x * B i x - A i x * F n x) with hD
  have hDx : ∀ {n m}, m ≤ n → ∀ x ∈ K m, ∀ i,
      ‖D n i x‖ ≤ ‖toForm (gaugeTransform e (u n) A - B) x‖ := fun {n m} hmn x hx i => by
    have h1 := (hu n x (K.subset (hmn.trans (Nat.le_succ n)) hx)).2.1
    have h0 : u n x ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
    have h2 : D n i x = u n x * (gaugeTransform e (u n) A i x - B i x) := by
      have h3 : frameDeriv e i (F n) x = frameDeriv e i (u n) x := by
        unfold frameDeriv
        rw [(hFu hmn x hx).mfderiv_eq]
        rfl
      rw [hD]
      simp only [h3, (hFu hmn x hx).self_of_nhds, gaugeTransform, mul_sub, mul_add]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, ← mul_assoc,
        mul_inv_cancel₀ h0, one_mul]
      abel
    rw [h2, norm_mul, h1, one_mul]
    exact PiLp.norm_apply_le (toForm (gaugeTransform e (u n) A - B) x) i
  have hDc : ∀ n i, Continuous (D n i) := fun n i =>
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hFs n)
      le_rfl).sub (((hFs n).continuous.mul (hB i).continuous).sub
        ((hA i).continuous.mul (hFs n).continuous))
  have hmem : ∀ {f : M → ℍ[ℝ]}, Continuous f → ∀ L : Set M, IsCompact L →
      MemLp f 2 (μ.restrict L) := fun {f} hf L hL => by
    have : IsFiniteMeasure (μ.restrict L) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hL.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hL.measurableSet).mono hC)
  have hD0 : ∀ i, ConvergesLocally 2 μ (fun n => D n i) 0 := fun i L hL => by
    refine ⟨fun n => hmem (hDc n i) L hL, MemLp.zero, ?_⟩
    obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim m)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [sub_zero]
    refine (eLpNorm_mono_ae ?_).trans (eLpNorm_mono_measure _ (Measure.restrict_mono hm le_rfl))
    filter_upwards [ae_restrict_mem hL.measurableSet] with x hx using hDx hn x (hm hx) i
  -- a subsequence converges on compact sets
  set L : Fin 4 → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun i x =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (B i x) - ContinuousLinearMap.mul ℝ ℍ[ℝ] (A i x) with hL
  have hLs : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (L i) := fun i =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.contMDiff.comp (hB i)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.contMDiff.comp (hA i))
  have hdD : ∀ n i, frameDeriv e i (F n) = D n i + fun x => L i x (F n x) := fun n i => by
    funext x
    simp [hD, hL]
  have hjet : ∀ n, IsLocalJet he (F n) fun i => frameDeriv e i (F n) := fun n =>
    ⟨hmem (hFs n).continuous, fun i => hmem (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hFs n) le_rfl),
      fun i => isWeakFrameDeriv_frameDeriv he i (hFs n)⟩
  obtain ⟨φ, f, hφ, hf, hae⟩ := exists_subseq_convergesLocally hjet fun S hS => by
    set ν := μ.restrict S
    have hR : ∀ i, ∃ R : ℝ≥0, ∀ n, eLpNorm (D n i) 2 ν ≤ R := fun i => by
      obtain ⟨h1, -, h2⟩ := hD0 i S hS
      simp only [sub_zero] at h2
      obtain ⟨R, hR⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp h2).bddAbove_range
      exact ⟨R, fun n => (ENNReal.coe_toNNReal (h1 n).2.ne).symm.trans_le
        (ENNReal.coe_le_coe.2 (hR ⟨n, rfl⟩))⟩
    choose R hR using hR
    have h1 : MemLp (fun _ : M => (1 : ℍ[ℝ])) 2 ν := hmem continuous_const S hS
    have hc : ∀ i, ∃ c, ∀ x ∈ S, ‖L i x‖ ≤ c := fun i =>
      hS.exists_bound_of_continuousOn (f := L i) (hLs i).continuous.continuousOn
    choose c hc using hc
    refine ⟨(eLpNorm (fun _ : M => (1 : ℍ[ℝ])) 2 ν).toNNReal +
      ∑ i, (R i + (c i).toNNReal * (eLpNorm (fun _ : M => (1 : ℍ[ℝ])) 2 ν).toNNReal), fun n => ?_⟩
    push_cast
    rw [ENNReal.coe_toNNReal h1.2.ne]
    refine ⟨le_add_right (eLpNorm_mono fun x => by simpa using hF1 n x), fun i => le_add_left ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [hdD]
    refine (eLpNorm_add_le (hDc n i).aestronglyMeasurable
      ((hLs i).continuous.clm_apply (hFs n).continuous).aestronglyMeasurable one_le_two).trans
      (add_le_add (hR i n) (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ 2))
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_one, mul_one]
    exact ((L i x).le_of_opNorm_le_of_le (hc i x hx) (hF1 n x)).trans (by simp)
  have hjetf : IsLocalJet he f fun i x => L i x (f x) := by
    have h1 : ∀ i, ConvergesLocally 2 μ (fun n => frameDeriv e i (F (φ n)))
        fun x => L i x (f x) := fun i S hS => by
      have h2 : ConvergesInMean 2 (μ.restrict S) (fun n => D (φ n) i) 0 :=
        ⟨fun n => (hD0 i S hS).1 (φ n), MemLp.zero, (hD0 i S hS).2.2.comp hφ.tendsto_atTop⟩
      simpa only [hdD, zero_add] using
        h2.add (convergesInMean_field (hLs i).continuous hS (by simp) (hf S hS))
    exact ⟨fun S hS => (hf S hS).2.1, fun i S hS => (h1 i S hS).2.1, fun i =>
      isWeakFrameDeriv_of_convergesLocally (fun n => (hjet (φ n)).isWeakFrameDeriv i) hf.of_two
        (h1 i).of_two⟩
  obtain ⟨v, hv, hfv, hdv⟩ := hjetf.exists_contMDiff hLs
  have hlimv : ∀ᵐ x ∂μ, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hae, hfv] with x h1 h2
    rw [h2] at h1
    obtain ⟨m, hm⟩ := K.exists_mem x
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (hFu (hn.trans (hφ.id_le n)) x hm).self_of_nhds
  have hgood : ∀ x, ∀ᶠ n in atTop, x ∈ K (φ n + 1) := fun x => by
    obtain ⟨m, hm⟩ := K.exists_mem x
    filter_upwards [eventually_ge_atTop m] with n hn
    exact K.subset ((hn.trans (hφ.id_le n)).trans (Nat.le_succ _)) hm
  have h1 : ∀ x, ‖v x‖ = 1 := congrFun ((Continuous.ae_eq_iff_eq μ hv.continuous.norm
    (continuous_const (y := (1 : ℝ)))).1 (hlimv.mono fun x hx => tendsto_nhds_unique hx.norm
      (tendsto_const_nhds.congr' ((hgood x).mono fun n hn => (hu _ x hn).2.1.symm))))
  have h0 : ∀ x, v x ≠ 0 := fun x => norm_ne_zero_iff.1 (by simp [h1 x])
  refine ⟨φ, v, hφ, ⟨hv, h1, fun g => congrFun ((Continuous.ae_eq_iff_eq μ
    ((hv.continuous.comp (ht.contMDiff_smul g).continuous).mul continuous_const)
    (continuous_const.mul hv.continuous)).1 ?_)⟩, funext fun i => funext fun x => ?_, hlimv⟩
  · filter_upwards [hlimv, (ht.measurePreserving g).quasiMeasurePreserving.ae hlimv] with x hx hgx
    refine tendsto_nhds_unique (hgx.mul_const (q g)) ((hx.const_mul (q g)).congr' ?_)
    filter_upwards [hgood x, hgood (g • x)] with n hn hgn
    exact ((hu _ x hn).2.2 g hgn).symm
  · rw [gaugeTransform, hdv]
    simp only [hL, sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (h0 x), one_mul]
    abel

/-- Forms are equivalent if local gauge transformations carry one near to the other. -/
theorem isGaugeEquivalent_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (K : CompactExhaustion M) {u : ℕ → M → ℍ[ℝ]} (hu : ∀ n, IsGaugeOn I q (K (n + 1)) (u n))
    (hlim : ∀ m, Tendsto (fun n => eLpNorm (toForm (gaugeTransform e (u n) A - B)) 2
      ((frameVolume e).restrict (K m))) atTop (𝓝 0)) :
    IsGaugeEquivalent e q A B :=
  let ⟨_, v, _, hv, hvA, _⟩ := exists_subseq_tendsto_gauge he ht hA hB K hu hlim
  ⟨v, hv, hvA⟩

/-- **Separation.**  If `A` and `B` are not gauge equivalent, no gauge transformation near a certain
compact set brings `A` close to `B` on it. -/
theorem exists_le_eLpNorm_gaugeTransform_sub (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (hAB : ¬IsGaugeEquivalent e q A B) :
    ∃ (K : Set M) (ε : ℝ≥0), IsCompact K ∧ 0 < ε ∧ ∀ u, IsGaugeOn I q K u →
      ε ≤ eLpNorm (toForm (gaugeTransform e u A - B)) 2 ((frameVolume e).restrict K) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  by_contra! h
  let K : CompactExhaustion M := default
  choose u hu hlt using fun n : ℕ => h (K (n + 1)) (n + 1 : ℝ≥0)⁻¹ (K.isCompact _) (by positivity)
  refine hAB (isGaugeEquivalent_of_tendsto he ht hA hB K hu fun m => ?_)
  have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
    ENNReal.tendsto_coe.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (K.subset (hn.trans (Nat.le_succ n))) le_rfl)).trans (hlt n).le

end FurtherProofs.PropertyP
