/-
One gap for the metrics near a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Energy

/-!
# One gap for the metrics near a given one

Let a bundle over a closed four-manifold be odd over the tori of a band which is large compared with
its charge, for one metric of a smooth family.  Then one gap serves for all approximate solutions of
the equation of anti-self-duality for the metrics near this one: the charge bounds their energy.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_integral_energyDensity_le`: the
  energy of approximate solutions.
* `FurtherProofs.InstantonKnot.exists_eventually_hasGap`: the gap.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}

/-- **The energy of approximate solutions** for the metrics near a given one is hardly more than
twice the charge. -/
theorem MetricFrame.IsSmoothFamily.exists_integral_energyDensity_le
    (hG : MetricFrame.IsSmoothFamily G) (F : QuaternionBundle T) (l : Λ) {e : ℝ}
    (he : 2 * ∫ x, F.chargeDensity 0 x ∂T.volume < e) :
    ∃ δ > 0, ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A → (∀ x, ‖F.theory.equation (G m) A x‖ ≤ δ) →
      ∫ x, (F.stretch (G l)).energyDensity ((G l).components A) x
        ∂(T.stretch (G l)).volume ≤ e := by
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  set v := (T.stretch (G l)).volume.real univ
  have hv : 0 ≤ v := measureReal_nonneg
  have hη : 0 < e - 2 * q := sub_pos.2 he
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t > 0, 24 * t ^ 2 < 1 ∧ 24 * t ^ 2 * e ≤ (e - 2 * q) / 2 := by
    have h1 : Tendsto (fun t : ℝ => 24 * t ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => 24 * t ^ 2).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 := h1.mul_const e
    rw [zero_mul] at h2
    obtain ⟨t, ht, h3, h4⟩ := (eventually_mem_nhdsWithin.and ((h1.eventually_lt_const one_pos).and
      (h2.eventually_le_const (half_pos hη)))).exists
    exact ⟨t, ht, h3, h4⟩
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, 2 * δ ^ 2 * v ≤ (e - 2 * q) / 2 := by
    have h1 : Tendsto (fun δ : ℝ => 2 * δ ^ 2 * v) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun δ : ℝ => 2 * δ ^ 2 * v).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (h1.eventually_le_const (half_pos hη))).exists
  refine ⟨δ, hδ, (hG.eventually_norm_curvature_sub_le (F := F) isCompact_univ l ht).mono
    fun m hm A hA hAδ => ?_⟩
  set B := (G l).components A
  set F₀ := F.stretch (G l)
  have hB : F₀.IsConnection B := (F.isConnection_components (G l)).2 hA
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (T.stretch (G l)).volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 (x : M) (i : Fin 3) : ‖F₀.selfDualCurvature B i x‖ ^ 2 ≤
      2 * ‖(F.stretch (G m)).selfDualCurvature ((G m).components A) i x‖ ^ 2 +
        8 * t ^ 2 * F₀.energyDensity B x := by
    have h2 := hm x (mem_univ x) A (hA.1.isSmoothAt x)
    have h3 : ‖F₀.selfDualCurvature B i x‖ ≤
        ‖(F.stretch (G m)).selfDualCurvature ((G m).components A) i x‖ +
          2 * (t * √(F₀.energyDensity B x)) := by
      refine (norm_le_insert' _ _).trans (add_le_add_right ?_ _)
      rw [norm_sub_rev, two_mul]
      exact (congrArg norm (add_sub_add_comm _ _ _ _)).trans_le
        ((norm_add_le _ _).trans (add_le_add (h2 _ _) (h2 _ _)))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 := Real.sq_sqrt (F₀.energyDensity_nonneg B x)
    nlinarith [sq_nonneg (‖(F.stretch (G m)).selfDualCurvature ((G m).components A) i x‖ -
      2 * (t * √(F₀.energyDensity B x)))]
  have h2 (x : M) : F₀.energyDensity B x ≤
      2 * δ ^ 2 + 24 * t ^ 2 * F₀.energyDensity B x + 2 * F₀.chargeDensity B x := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hAδ x) 2
    have h4 : ‖F.theory.equation (G m) A x‖ ^ 2 =
        ∑ i, ‖(F.stretch (G m)).selfDualCurvature ((G m).components A) i x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    have h5 := F₀.energyDensity_eq (A := B) x
    rw [Fin.sum_univ_three] at h4 h5
    linarith [h1 x 0, h1 x 1, h1 x 2]
  have h3 : ∫ x, F₀.chargeDensity B x ∂(T.stretch (G l)).volume = q := by
    have h4 := QuaternionBundle.setIntegral_chargeDensity_stretch (G l) hA .univ
    have h5 {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
      (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h6 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero F.isConnection_zero hA
      (.of_compactSpace _)).2
    rw [integral_sub (h5 hA) (h5 F.isConnection_zero), sub_eq_zero] at h6
    rw [setIntegral_univ, setIntegral_univ] at h4
    exact h4.trans h6
  have hE := hi (QuaternionBundle.continuous_energyDensity hB)
  have hQ := hi (QuaternionBundle.continuous_chargeDensity hB)
  have hc := hi (continuous_const (y := 2 * δ ^ 2))
  have h4 := integral_mono hE ((hc.add (hE.const_mul (24 * t ^ 2))).add (hQ.const_mul 2)) h2
  rw [integral_add' (hc.add (hE.const_mul _)) (hQ.const_mul _), integral_add' hc (hE.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, h3, smul_eq_mul] at h4
  nlinarith

variable [ConnectedSpace M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasureSpace W] [BorelSpace W]
  [Measure.IsAddHaarMeasure (volume : Measure W)] {Φ : W × (ℝ × ℝ) → M}

/-- **One gap for the metrics near a given one** and all approximate solutions: the circles of the
tori are at most `a` and `b` long for the metric `G l`, the measure of the band is at most `c` times
the volume of `G l`, and the band is large compared with the charge. -/
theorem exists_eventually_hasGap (hG : MetricFrame.IsSmoothFamily G) {F : QuaternionBundle T}
    {l : Λ} (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ) (hd : finrank ℝ W + 2 = finrank ℝ E)
    {D : Set W} (hD : IsCompact D)
    (hΦD : ∀ p ∈ D ×ˢ Icc 0 1, Function.Injective (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p))
    (hF : ∀ w ∈ D, F.IsOddTorus fun z => Φ (w, z)) {a b : ℝ} {c : ℝ≥0}
    (h : a ^ 2 * b ^ 2 * (c * (2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) < volume.real D)
    (hc : (volume.restrict (D ×ˢ Icc 0 1)).map Φ ≤ (c : ℝ≥0∞) • (T.stretch (G l)).volume)
    (ha : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch (G l)).coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (1, 0))) ^ 2 ≤ a ^ 2)
    (hb : ∀ p ∈ D ×ˢ Icc 0 1, ∑ i, (T.stretch (G l)).coeff i (Φ p)
      (mfderiv 𝓘(ℝ, W × (ℝ × ℝ)) I Φ p (0, (0, 1))) ^ 2 ≤ b ^ 2) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A →
      (∀ x, ‖F.theory.equation (G m) A x‖ ≤ δ) → F.HasGap A C := by
  have h1 : Tendsto (fun e : ℝ => a ^ 2 * b ^ 2 * (c * e))
      (𝓝[>] (2 * ∫ x, F.chargeDensity 0 x ∂T.volume)) (𝓝 _) :=
    ((by fun_prop : Continuous fun e : ℝ => a ^ 2 * b ^ 2 * (c * e)).tendsto _).mono_left
      nhdsWithin_le_nhds
  obtain ⟨e, he, he'⟩ := (eventually_mem_nhdsWithin.and (h1.eventually_lt_const h)).exists
  obtain ⟨C, hC⟩ := exists_hasGap_of_energy T hΦ hd hD hΦD he'
  obtain ⟨δ, hδ, h2⟩ := hG.exists_integral_energyDensity_le F l he
  exact ⟨δ, hδ, C, h2.mono fun m hm A hA hAδ => hC F A (G l) hA hF hc ha hb (hm A hA hAδ)⟩

end FurtherProofs.InstantonKnot
