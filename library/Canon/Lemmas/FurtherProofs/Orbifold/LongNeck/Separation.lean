/-
Connections which are not gauge equivalent differ on a compact set, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.DefectForm
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Smooth

/-!
# Separation of connections on a compact set over orbifolds

Let two connections not be gauge equivalent.  Then there is a compact set on which no gauge
transformation brings the first one close to the second one in the mean, not even one which is
defined only near that set.  So gauge transformations of a manifold with a long neck separate the
limits on its halves.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_tendsto_gauge`: local gauge transformations
  which carry `A` to forms with limit `B` have a limit which carries `A` to `B`.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_le_eLpNorm_gaugeTransform_sub`: separation.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_lt_norm_gaugeTransform_sub`: separation on
  closed manifolds.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot (convergesInMean_top_bilin)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Local gauge transformations near larger and larger compact sets, cut off. -/
private theorem exists_cutoffs {u : ℕ → M → ℍ[ℝ]}
    (hu : ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K, F.IsSmoothAt (u m) x ∧ ‖u m x‖ = 1) :
    ∃ (φ : ℕ → ℕ) (f : ℕ → M → ℍ[ℝ]), StrictMono φ ∧ (∀ m, F.IsSmooth (f m)) ∧
      (∀ m x, ‖f m x‖ ≤ 1) ∧ ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K,
        f m =ᶠ[𝓝 x] u (φ m) ∧ ‖u (φ m) x‖ = 1 := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  let K : CompactExhaustion M := default
  obtain ⟨φ, hφ, hφu⟩ := extraction_forall_of_eventually fun m => hu (K (m + 1)) (K.isCompact _)
  have hθ (m : ℕ) : ∃ θ : M → ℝ, IsSmoothFunction I θ ∧ tsupport θ ⊆ K (m + 1) ∧
      (∀ x ∈ K m, θ =ᶠ[𝓝 x] fun _ => 1) ∧ ∀ x, |θ x| ≤ 1 := by
    obtain ⟨θ, hθ, hθ1, hθ0, hθI⟩ := exists_isSmoothFunction_one_nhds I
      (K.isCompact m).isClosed (K.subset_interior_succ m)
    refine ⟨θ, hθ, closure_minimal (fun x hx => by_contra fun h => hx (hθ0 x h))
      (K.isCompact _).isClosed, fun x hx => hθ1.filter_mono (nhds_le_nhdsSet hx), fun x => ?_⟩
    exact abs_le.2 ⟨by linarith [(hθI x).1], (hθI x).2⟩
  choose θ hθs hθt hθ1 hθb using hθ
  refine ⟨φ, fun m x => θ m x • u (φ m) x, hφ, fun m => MetricBundle.isSmooth_iff.2 fun x => ?_,
    fun m x => ?_, fun L hL => ?_⟩
  · by_cases hx : x ∈ tsupport (θ m)
    · exact (hφu m x (hθt m hx)).1.smul ((hθs m).isSmoothFunctionAt x)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, Pi.zero_apply]
  · rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (θ m)
    · rw [(hφu m x (hθt m hx)).2, mul_one]
      exact hθb m x
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hL
    filter_upwards [eventually_ge_atTop j] with m hm x hx
    have hx' := K.subset hm (hj hx)
    refine ⟨?_, (hφu m x (K.subset (Nat.le_succ m) hx')).2⟩
    filter_upwards [hθ1 m x hx'] with y hy
    rw [hy, one_smul]

/-- The norm of the form `p b - a p`. -/
private theorem norm_mul_sub_mul_le (p : ℍ[ℝ]) (a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖(WithLp.toLp 2 fun i => p * b i - a i * p : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ ≤
      ‖p‖ * (‖b‖ + ‖a‖) := by
  have h1 : ‖(WithLp.toLp 2 fun i => p * b i : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ = ‖p‖ * ‖b‖ := by
    simp [PiLp.norm_eq_of_L2, mul_pow, ← Finset.mul_sum]
  have h2 : ‖(WithLp.toLp 2 fun i => a i * p : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ = ‖p‖ * ‖a‖ := by
    simp [PiLp.norm_eq_of_L2, mul_pow, ← Finset.sum_mul, mul_comm ‖p‖]
  rw [mul_add, ← h1, ← h2]
  exact norm_sub_le (WithLp.toLp 2 fun i => p * b i : PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (WithLp.toLp 2 fun i => a i * p)

/-- Bounded sections which nearly carry `A` to `B` have a limit which does so. -/
private theorem exists_isLocalJet_limit (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    {f : ℕ → M → ℍ[ℝ]} (hf : ∀ m, F.IsSmooth (f m)) (hf1 : ∀ m x, ‖f m x‖ ≤ 1)
    (hD : ConvergesLocally 2 T.volume (fun m => F.defect A B (f m)) 0) :
    ∃ (φ : ℕ → ℕ) (g : M → ℍ[ℝ]), StrictMono φ ∧
      F.IsLocalJet g (fun x => WithLp.toLp 2 fun i => g x * B x i - A x i * g x) ∧
        ∀ᵐ x ∂T.volume, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
  have hLs (m : ℕ) : F.forms.IsSmooth fun x => WithLp.toLp 2 fun i =>
      f m x * B x i - A x i * f m x := by
    have h1 := (MetricBundle.isSmooth_gradient (hf m)).sub (isSmooth_defect hA hB (hf m))
    refine (congrArg F.forms.IsSmooth (funext fun x => PiLp.ext fun i => ?_)).mp h1
    rw [PiLp.sub_apply, defect_apply, MetricBundle.gradient_apply]
    change _ = f m x * B x i - A x i * f m x
    abel
  obtain ⟨φ, g, hφ, hg, hae⟩ := MetricBundle.exists_subseq_convergesLocally
    (fun m => (hf m).isLocalJet) fun K hK => by
      set ν := T.volume.restrict K
      have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      obtain ⟨R, hR⟩ := ((ENNReal.tendsto_toNNReal ENNReal.zero_ne_top).comp
        (hD K hK).2.2).bddAbove_range
      set a : M → ℝ := fun x => ‖B x‖ + ‖A x‖
      have ha : MemLp a 2 ν := (hB.memLp_restrict 2 hK).norm.add (hA.memLp_restrict 2 hK).norm
      refine ⟨(eLpNorm (fun _ : M => (1 : ℝ)) 2 ν).toNNReal + (R + (eLpNorm a 2 ν).toNNReal),
        fun m => ⟨?_, ?_⟩⟩
      · rw [ENNReal.coe_add, ENNReal.coe_toNNReal (memLp_const _).eLpNorm_ne_top]
        exact le_add_right (eLpNorm_mono_real (hf1 m))
      · have h1 : (fun x => WithLp.toLp 2 fun i => F.deriv i (f m) x) = F.defect A B (f m) +
            fun x => WithLp.toLp 2 fun i => f m x * B x i - A x i * f m x :=
          funext fun x => PiLp.ext fun i => by simp [defect_apply]
        rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_toNNReal ha.eLpNorm_ne_top, h1]
        refine le_add_left ((eLpNorm_add_le ((hD K hK).1 m).1
          ((hLs m).memLp_restrict 2 hK).1 one_le_two).trans (add_le_add ?_ ?_))
        · have h1 := hR (mem_range_self m)
          rw [Function.comp_apply, sub_zero] at h1
          rw [← ENNReal.coe_toNNReal ((hD K hK).1 m).eLpNorm_ne_top]
          exact ENNReal.coe_le_coe.2 h1
        · refine eLpNorm_mono_real fun x => (norm_mul_sub_mul_le _ _ _).trans ?_
          exact mul_le_of_le_one_left (by positivity) (hf1 m x)
  refine ⟨φ, g, hφ, MetricBundle.IsLocalJet.of_convergesLocally (fun k => (hf (φ k)).isLocalJet) hg
    fun i K hK => ?_, hae⟩
  have h1 : ConvergesInMean 2 (T.volume.restrict K) (fun k => F.defect A B (f (φ k))) 0 :=
    ⟨fun k => (hD K hK).1 (φ k), MemLp.zero, (hD K hK).2.2.comp hφ.tendsto_atTop⟩
  refine (((h1.clm (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i)).add (convergesInMean_top_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ((hB.memLp_restrict ∞ hK).eval_piLp i) (hg K hK))).add
      (convergesInMean_top_bilin (-ContinuousLinearMap.mul ℝ ℍ[ℝ])
        ((hA.memLp_restrict ∞ hK).eval_piLp i) (hg K hK))).congr
          (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simp [defect_apply]
  · simp [sub_eq_add_neg]

/-- **Limits of local gauge transformations.**  A part of the sequence converges at almost all
points. -/
theorem exists_tendsto_gauge (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    {u : ℕ → M → ℍ[ℝ]}
    (hu : ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K, F.IsSmoothAt (u m) x ∧ ‖u m x‖ = 1)
    (hlim : ∀ K : Set M, IsCompact K → Tendsto (fun m => eLpNorm
      (fun x => F.gaugeTransform (u m) A x - B x) 2 (T.volume.restrict K)) atTop (𝓝 0)) :
    ∃ g ∈ F.gaugeGroup, F.gaugeTransform g A = B ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun m => u (φ m) x) atTop (𝓝 (g x)) := by
  obtain ⟨φ, f, hφ, hf, hf1, hfu⟩ := exists_cutoffs hu
  obtain ⟨ψ, g, hψ, hg, hae⟩ := exists_isLocalJet_limit hA hB hf hf1 fun K hK => by
    refine ⟨fun m => (isSmooth_defect hA hB (hf m)).memLp_restrict 2 hK, MemLp.zero,
      ((hlim K hK).comp hφ.tendsto_atTop).congr' ?_⟩
    filter_upwards [hfu K hK] with m hm
    refine eLpNorm_congr_norm_ae ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_)
    rw [sub_zero, norm_gaugeTransform_sub (hm x hx).2]
    refine congrArg norm (PiLp.ext fun i => ?_)
    rw [defect_apply, defect_apply, MetricBundle.deriv_congr_of_eventuallyEq (hm x hx).1,
      (hm x hx).1.eq_of_nhds]
  have hev (x : M) := hψ.tendsto_atTop.eventually (hfu {x} isCompact_singleton)
  have hg1 : ∀ᵐ x ∂T.volume, ‖g x‖ = 1 := by
    filter_upwards [hae] with x hx
    refine tendsto_nhds_unique hx.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev x] with k hk
    rw [(hk x rfl).1.eq_of_nhds, (hk x rfl).2]
  classical
  set g' : M → ℍ[ℝ] := fun x => if ‖g x‖ = 1 then g x else 1
  have hgg' : g =ᵐ[T.volume] g' := hg1.mono fun x hx => (if_pos hx).symm
  have hg' : F.IsWeakGauge A B g' := ⟨fun x => by
    by_cases hx : ‖g x‖ = 1
    · exact (congrArg norm (if_pos hx)).trans hx
    · exact (congrArg norm (if_neg hx)).trans norm_one, hg.congr hgg' (hgg'.mono fun x hx => by
      simp only [hx])⟩
  obtain ⟨v, hv, hgv, h⟩ := hg'.exists_mem_gaugeGroup hA hB
  refine ⟨v, hv, h, φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hae, hgg', hgv] with x hx h1 h2
  rw [← h2, ← h1]
  exact hx.congr' ((hev x).mono fun k hk => (hk x rfl).1.eq_of_nhds)

/-- Connections which local gauge transformations carry close to each other are gauge
equivalent. -/
theorem isGaugeEquivalent_of_tendsto (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    {u : ℕ → M → ℍ[ℝ]}
    (hu : ∀ K : Set M, IsCompact K → ∀ᶠ m in atTop, ∀ x ∈ K, F.IsSmoothAt (u m) x ∧ ‖u m x‖ = 1)
    (hlim : ∀ K : Set M, IsCompact K → Tendsto (fun m => eLpNorm
      (fun x => F.gaugeTransform (u m) A x - B x) 2 (T.volume.restrict K)) atTop (𝓝 0)) :
    F.IsGaugeEquivalent A B := by
  obtain ⟨g, hg, h, -⟩ := exists_tendsto_gauge hA hB hu hlim
  exact ⟨g, hg, h⟩

/-- **Separation.**  If `A` and `B` are not gauge equivalent, no gauge transformation near a certain
compact set brings `A` close to `B` on it. -/
theorem exists_le_eLpNorm_gaugeTransform_sub (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    (hAB : ¬F.IsGaugeEquivalent A B) :
    ∃ (K : Set M) (ε : ℝ≥0), IsCompact K ∧ 0 < ε ∧ ∀ u : M → ℍ[ℝ],
      (∀ x ∈ K, F.IsSmoothAt u x ∧ ‖u x‖ = 1) →
        ε ≤ eLpNorm (fun x => F.gaugeTransform u A x - B x) 2 (T.volume.restrict K) := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  by_contra! h
  let K : CompactExhaustion M := default
  choose u hu hlt using fun m : ℕ => h (K m) (m + 1 : ℝ≥0)⁻¹ (K.isCompact _) (by positivity)
  refine hAB (isGaugeEquivalent_of_tendsto hA hB (u := u) (fun L hL => ?_) fun L hL => ?_)
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hL
    filter_upwards [eventually_ge_atTop j] with m hm x hx using hu m x (K.subset hm (hj hx))
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hL
    have h1 : Tendsto (fun m : ℕ => (((m + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_coe.2 (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hj.trans (K.subset hm)) le_rfl)).trans
      (hlt m).le

/-- **Separation on closed manifolds**: connections which are not gauge equivalent keep a distance
from each other, whatever gauge transformation is applied. -/
theorem exists_lt_norm_gaugeTransform_sub [CompactSpace M] (hA : F.forms.IsSmooth A)
    (hB : F.forms.IsSmooth B) (hAB : ¬F.IsGaugeEquivalent A B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ F.gaugeGroup, ∃ x, ε < ‖F.gaugeTransform u A x - B x‖ := by
  by_contra! h
  choose u hu hd using fun m : ℕ => h (1 / ((m : ℝ) + 1)) (by positivity)
  refine hAB (isGaugeEquivalent_of_tendsto hA hB (u := u) (fun _ _ => Eventually.of_forall
    fun m x _ => ⟨(hu m).1.isSmoothAt x, (hu m).2 x⟩) fun K hK => ?_)
  have : IsFiniteMeasure (T.volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have h1 := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal⁻¹)
      (measure_ne_top (T.volume.restrict K) univ)))
  rw [ENNReal.ofReal_zero, mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun m => eLpNorm_le_of_ae_bound (ae_of_all _ (hd m))

end FurtherProofs.Orbifold.QuaternionBundle
