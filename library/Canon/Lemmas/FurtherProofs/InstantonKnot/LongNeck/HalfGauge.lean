/-
Gauge transformations on larger and larger parts of a manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckDrift
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation

/-!
# Gauge transformations on growing parts of a manifold

On larger and larger parts of a manifold with ends let gauge transformations carry a connection to
forms which tend to another connection in `L²`.  Then a part of the sequence tends to a gauge
transformation of the manifold.  If the slices of the connection have a gap, the sequence is close
to its limit also at times which tend to infinity.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_tendsto_gauge_of_parts`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- The times between two bounds in the direction of an end. -/
private theorem exists_Ioo {σ : ℝ} (hσ : σ * σ = 1) (c R : ℝ) :
    ∃ a b, ∀ t, t ∈ Ioo a b ↔ c < σ * t ∧ σ * t < R := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · exact ⟨c, R, fun t => by simp⟩
  · exact ⟨-R, -c, fun t => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The norm of the difference of two sections. -/
private theorem continuousAt_norm_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {T : MetricFrame I M n} {F : MetricBundle T V} {f g : M → V} {x : M}
    (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x) : ContinuousAt (fun y => ‖f y - g y‖) x := by
  have h := (hf.add (hg.smul (contMDiffAt_const (c := -1)))).continuousAt_norm
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {F : QuaternionBundle T}

/-- The norm of the difference of two sections on a slice of an end. -/
theorem continuous_norm_slice_sub (e : T.End J) {u v : M → ℍ[ℝ]} {t : ℝ} (ht : 0 < e.sign * t)
    (hu : ∀ y, F.IsSmoothAt u (e.map (t, y))) (hv : F.IsSmooth v) :
    Continuous fun y => ‖u (e.map (t, y)) - v (e.map (t, y))‖ :=
  continuous_iff_continuousAt.2 fun y => (continuousAt_norm_sub (hu y) (hv.isSmoothAt _)).comp
    (f := fun y => e.map (t, y)) ((e.map.continuousAt ((e.mem_source_map (t, y)).2 ht)).comp
      (by fun_prop))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]

/-- Integrals over a part of an end. -/
private theorem lintegral_end_le (e : T.End J) {S : Set ℝ} (hS : ∀ t ∈ S, 0 < e.sign * t)
    {f : M → ℝ≥0∞} (hf : AEMeasurable f T.volume) :
    ∫⁻ t in S, ∫⁻ y, f (e.map (t, y)) ∂e.frame.volume ≤ ∫⁻ x, f x ∂T.volume := by
  have h1 : S ×ˢ univ ⊆ e.map.source := fun p hp => (e.mem_source_map p).2 (hS _ hp.1)
  rw [← lintegral_prod (fun p => f (e.map p)) (e.aemeasurable_comp hS hf),
    ← Measure.restrict_univ (μ := e.frame.volume), Measure.prod_restrict, ← e.frame.volume_cylinder]
  refine (lintegral_mono_set h1).trans ?_
  rw [e.isIdentification.lintegral_comp hf]
  exact setLIntegral_le_lintegral _ _

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {A B : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {u : ℕ → M → ℍ[ℝ]} {s : M → ℝ} {R : ℕ → ℝ}

/-- **Limits of gauge transformations on growing parts of a manifold.** -/
theorem exists_tendsto_gauge_of_parts (hs : Continuous s) (hR : Tendsto R atTop atTop)
    (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hu : ∀ m x, s x < R m → F.IsSmoothAt (u m) x ∧ ‖u m x‖ = 1)
    (hlim : Tendsto (fun m => eLpNorm (fun x => F.gaugeTransform (u m) A x - B x) 2
      (T.volume.restrict {x | s x < R m})) atTop (𝓝 0)) :
    ∃ g ∈ F.gaugeGroup, F.gaugeTransform g A = B ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (e : T.End J) (F' : QuaternionBundle e.frame) (c : ℝ) (C : ℝ≥0),
        F'.cylinder.IsIdentification F.toMetricBundle e.map → 0 ≤ c →
        (∀ t y, c < e.sign * t → s (e.map (t, y)) ≤ e.sign * t) →
        (∀ t, c < e.sign * t → F'.HasGap (fun y => toLp 2 fun j => A (e.map (t, y)) j.succ) C) →
        ∀ t : ℕ → ℝ, (∀ᶠ m in atTop, c < e.sign * t m ∧ e.sign * t m < R (φ m)) →
          Tendsto (fun m => ∫⁻ y, ‖u (φ m) (e.map (t m, y)) - g (e.map (t m, y))‖ₑ ^ 4
            ∂e.frame.volume) atTop (𝓝 0) := by
  have hK {K : Set M} (hK : IsCompact K) : ∀ᶠ m in atTop, K ⊆ {x | s x < R m} := by
    obtain ⟨b, hb⟩ := (hK.image hs).bddAbove
    filter_upwards [hR.eventually_gt_atTop b] with m hm x hx
    exact (hb (mem_image_of_mem s hx)).trans_lt hm
  obtain ⟨g, hg, hgA, φ, hφ, hae⟩ := exists_tendsto_gauge hA.1 hB.1 (u := u) (fun K hKc =>
    (hK hKc).mono fun m hm x hx => hu m x (hm hx)) fun K hKc =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le) ((hK hKc).mono fun m hm =>
          eLpNorm_mono_measure _ (Measure.restrict_mono hm le_rfl))
  refine ⟨g, hg, hgA, φ, hφ, fun e F' c C hF hc hs' hC t ht => ?_⟩
  set μ := e.frame.volume
  have hRφ := hR.comp hφ.tendsto_atTop
  -- the start
  obtain ⟨t₁, ht₁, hae₁⟩ : ∃ t₁, c < e.sign * t₁ ∧ ∀ᵐ y ∂μ,
      Tendsto (fun m => u (φ m) (e.map (t₁, y))) atTop (𝓝 (g (e.map (t₁, y)))) := by
    have h1 := e.isIdentification.ae_comp hae
    rw [MetricFrame.volume_cylinder] at h1
    have h2 : e.sign * (e.sign * (c + 1)) = c + 1 := by rw [← mul_assoc, e.sign_mul_self, one_mul]
    have hO : IsOpen {t | c < e.sign * t} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    obtain ⟨t₁, h3, ht₁⟩ := (Measure.dense_of_ae (Measure.ae_ae_of_ae_prod h1)).exists_mem_open hO
      ⟨e.sign * (c + 1), (lt_add_one c).trans_eq h2.symm⟩
    exact ⟨t₁, ht₁, Eventually.mono (show ∀ᵐ y ∂μ, _ from h3) fun y hy =>
      hy ((e.mem_source_map _).2 (hc.trans_lt ht₁))⟩
  have h1 : Tendsto (fun m => ∫⁻ y, ‖u (φ m) (e.map (t₁, y)) - g (e.map (t₁, y))‖ₑ ^ 4 ∂μ) atTop
      (𝓝 0) := by
    have h1 : ∀ᶠ m in atTop, ∀ y, F.IsSmoothAt (u (φ m)) (e.map (t₁, y)) ∧
        ‖u (φ m) (e.map (t₁, y))‖ = 1 := (hRφ.eventually_gt_atTop (e.sign * t₁)).mono fun m hm y =>
      hu _ _ ((hs' t₁ y ht₁).trans_lt hm)
    have h2 := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) (l := atTop)
      (F := fun m y => ‖u (φ m) (e.map (t₁, y)) - g (e.map (t₁, y))‖ₑ ^ 4) (f := fun _ => 0)
      (fun _ => 2 ^ 4) (h1.mono fun m hm => ?_)
      (h1.mono fun m hm => ae_of_all _ fun y => pow_le_pow_left' ?_ 4)
      (by rw [lintegral_const]; finiteness) (hae₁.mono fun y hy => ?_)
    · simpa using h2
    · simp only [← ofReal_norm]
      exact (continuous_norm_slice_sub e (hc.trans_lt ht₁) (fun y => (hm y).1)
        hg.1).measurable.ennreal_ofReal.pow_const _
    · refine enorm_sub_le.trans_eq ?_
      rw [← ofReal_norm, ← ofReal_norm, (hm y).2, hg.2, ENNReal.ofReal_one, one_add_one_eq_two]
    · simpa using ENNReal.Tendsto.pow (n := 4) ((hy.sub_const (g (e.map (t₁, y)))).enorm)
  have h2 : Tendsto (fun m => 3 * (∫⁻ y, ‖u (φ m) (e.map (t₁, y)) - g (e.map (t₁, y))‖ₑ ^ 4 ∂μ +
      (1 + 4 * C ^ 2) * eLpNorm (fun x => F.gaugeTransform (u (φ m)) A x - B x) 2
        (T.volume.restrict {x | s x < R (φ m)}) ^ 2)) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := 3) (h1.add (ENNReal.Tendsto.const_mul
      (a := 1 + 4 * (C : ℝ≥0∞) ^ 2) (ENNReal.Tendsto.pow (n := 2) (hlim.comp hφ.tendsto_atTop))
        (.inr (by finiteness)))) (.inr (by simp))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht, hRφ.eventually_gt_atTop (e.sign * t₁)] with m hm hm₁
  obtain ⟨a, b, hab⟩ := exists_Ioo e.sign_mul_self c (R (φ m))
  have hu' : ∀ r ∈ Ioo a b, ∀ y, F.IsSmoothAt (u (φ m)) (e.map (r, y)) ∧
      ‖u (φ m) (e.map (r, y))‖ = 1 := fun r hr y =>
    hu _ _ ((hs' r y ((hab r).1 hr).1).trans_lt ((hab r).1 hr).2)
  refine (lintegral_sub_pow_le hF hA (fun r hr => hc.trans_lt ((hab r).1 hr).1)
    (fun r hr => hC r ((hab r).1 hr).1) hu' hg ((hab t₁).2 ⟨ht₁, hm₁⟩) ((hab _).2 hm)).trans ?_
  refine mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
  have hO : IsOpen {x | s x < R (φ m)} := isOpen_lt hs continuous_const
  have h3 := PropertyP.eLpNorm_pow_eq_lintegral (fun x => F.gaugeTransform (u (φ m)) A x - B x)
    (T.volume.restrict {x | s x < R (φ m)}) 2
  rw [Nat.cast_ofNat, ← lintegral_indicator hO.measurableSet] at h3
  rw [h3]
  refine le_trans (le_of_eq ?_) (lintegral_end_le e (fun r hr => hc.trans_lt ((hab r).1 hr).1) ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => lintegral_congr fun y => ?_
    rw [indicator_of_mem, hgA]
    exact (hs' r y ((hab r).1 hr).1).trans_lt ((hab r).1 hr).2
  · refine (aemeasurable_indicator_iff hO.measurableSet).2 ?_
    simp only [← ofReal_norm]
    refine (ContinuousOn.aemeasurable (fun x hx => ContinuousAt.continuousWithinAt ?_)
      hO.measurableSet).ennreal_ofReal.pow_const _
    exact continuousAt_norm_sub (hA.isSmoothAt_gaugeTransform (mem_of_superset (hO.mem_nhds hx)
      (hu (φ m)))).1 (hB.1.isSmoothAt x)

end FurtherProofs.InstantonKnot.QuaternionBundle
