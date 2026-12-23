/-
The energy of connections on pieces of cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitEnergy
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The energy on a piece of an end

On a cylindrical end of a four-orbifold only the curvature in the direction of the time counts for
the energy.  Between two times the energy of a connection is that of its slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isConnection`: connections on an end
  as connections on the cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.ofReal_abs_integral_sliceEnergy`: the energy
  between two times.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.ofReal_integral_sliceEnergy_le`: the energy
  near a time.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (timeSlice)

/-- Integrals over an interval and over its reflection. -/
private theorem setIntegral_preimage_mul {ε : ℝ} (hε : ε * ε = 1) {f : ℝ → ℝ} (h0 : ∀ t, 0 ≤ f t)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in (ε * ·) ⁻¹' Ioc a b, f t = |∫ t in (ε * a)..(ε * b), f t| := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simp only [one_mul, preimage_id']
    rw [intervalIntegral.integral_of_le hab, abs_of_nonneg (integral_nonneg h0)]
  · have h1 : (fun t : ℝ => -1 * t) ⁻¹' Ioc a b = Ico (-b) (-a) := by
      ext t
      simp only [mem_preimage, neg_one_mul, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [h1, neg_one_mul, neg_one_mul, intervalIntegral.integral_symm, abs_neg,
      intervalIntegral.integral_of_le (neg_le_neg hab), integral_Ioc_eq_integral_Ioo,
      integral_Ico_eq_integral_Ioo, abs_of_nonneg (integral_nonneg h0)]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections on an end** as connections on the cylinder. -/
theorem exists_isConnection {k : κ} {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ D, (N k).bundle.cylinder.IsConnection D ∧
      (∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) ∧
      ∀ t : ℝ, 1 ≤ ε k * t → timeSlice D t = (W.toEnd k).slice A t ∧ ∀ y j,
        (N k).bundle.cylinder.selfDualCurvature D j (t, y) =
          F.selfDualCurvature A j ((W.endAt k).map (t, y)) := by
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder (W.endAt k).isIdentification
    (O := {t | 0 < ε k * t}) (Set.ext fun p => ((W.endAt k).mem_source_map p).trans (by simp)) hA
    (isClosed_le continuous_const (continuous_const.mul continuous_id))
    fun t (ht : 1 ≤ ε k * t) => one_pos.trans_le ht
  refine ⟨D, hD, hDA, fun t ht => ⟨funext fun y => ?_, fun y j => ?_⟩⟩
  · rw [timeSlice, (hDA (t, y) ht).eq_of_nhds]
    rfl
  · rw [← selfDualCurvature_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
      (((W.endAt k).mem_source_map (t, y)).2 (one_pos.trans_le ht)) (hA.1.isDiffAt _)]
    simp only [selfDualCurvature, curvature_congr (hDA (t, y) ht)]

/-- **The energy on a piece of an end.** -/
theorem ofReal_abs_integral_sliceEnergy {k : κ} {A : M → FormSpace} (hA : F.IsConnection A)
    {D : ℝ × (N k).Slice → FormSpace} (hD : (N k).bundle.cylinder.IsConnection D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hDA : ∀ p : ℝ × (N k).Slice, a < ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) :
    ENNReal.ofReal |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy D t| =
      ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target,
        F.endDensity W.time A x ∂T.volume := by
  have := OrbifoldSpace.secondCountableTopology_quotient J (N k).Slice
  have hε := W.sign_mul_self k
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  set e := W.endAt k
  set f : ℝ × (N k).Slice → ℝ := fun p =>
    ∑ i : Fin 3, ‖(N k).bundle.cylinder.curvature D 0 i.succ p‖ ^ 2
  have hf : Continuous f := hD.continuous_sum_sq_curvature_zero
  have hf0 (p) : 0 ≤ f p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set s : Set ℝ := (ε k * ·) ⁻¹' Ioc a b
  have hs : MeasurableSet s := (measurable_const_mul _) measurableSet_Ioc
  have hse : s ×ˢ univ ⊆ e.map.source := fun p hp => (e.mem_source_map p).2 (ha.trans_lt hp.1.1)
  have hm : MeasurableSet {x | a < W.time x ∧ W.time x ≤ b} := hτ measurableSet_Ioc
  have h1 : ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b} ∩ e.map.target,
      F.endDensity W.time A x ∂T.volume =
        ∫⁻ p in s ×ˢ univ, ENNReal.ofReal (f p) ∂(N k).frame.cylinder.volume := by
    rw [← setLIntegral_indicator hm, ← e.isIdentification.toIsIdentification.lintegral_comp
      ((measurable_endDensity hA hτ).indicator hm).aemeasurable, ← inter_eq_left.2 hse,
        ← setLIntegral_indicator (hs.prod .univ)]
    refine setLIntegral_congr_fun e.map.open_source.measurableSet fun p hp => ?_
    have h2 : W.time (e.map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
    have h3 : e.map p ∈ {x | a < W.time x ∧ W.time x ≤ b} ↔ p.1 ∈ s := by
      rw [mem_ofPred_eq, h2]
      rfl
    by_cases h4 : p.1 ∈ s
    · rw [indicator_of_mem (h3.2 h4), indicator_of_mem (show p ∈ s ×ˢ univ from ⟨h4, mem_univ _⟩),
        endDensity, if_pos (h2 ▸ ha.trans_lt h4.1)]
      simp only [f, curvature_congr (hDA p h4.1), curvature_comp (F' := (N k).bundle.cylinder)
        e.isIdentification hp (hA.1.isDiffAt _)]
    · rw [indicator_of_notMem (mt h3.1 h4), indicator_of_notMem fun h => h4 h.1]
  have h2 : IntegrableOn f (s ×ˢ univ) (N k).frame.cylinder.volume := by
    refine (hf.continuousOn.integrableOn_compact ((((Homeomorph.mulLeft₀ (ε k)
      (left_ne_zero_of_mul_eq_one hε)).isCompact_preimage.2 (isCompact_Icc (a := a) (b := b)))).prod
        isCompact_univ)).mono_set (prod_mono_left (preimage_mono Ioc_subset_Icc_self))
  have h3 : ∫ p in s ×ˢ univ, f p ∂(N k).frame.cylinder.volume =
      |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy D t| := by
    have h4 := h2
    rw [(N k).frame.volume_cylinder] at h4 ⊢
    rw [setIntegral_prod _ h4, ← setIntegral_preimage_mul hε (sliceEnergy_nonneg D) hab]
    simp only [Measure.restrict_univ]
    rfl
  rw [h1, ← h3, ofReal_integral_eq_lintegral_ofReal h2 (.of_forall hf0)]

/-- **The energy near a time on an end.** -/
theorem ofReal_integral_sliceEnergy_le {k : κ} {A : M → FormSpace} (hA : F.IsConnection A)
    {D : ℝ × (N k).Slice → FormSpace} (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) {t b : ℝ}
    (hb : 0 ≤ b) (ht : b + 1 ≤ t) :
    ENNReal.ofReal (∫ τ in (ε k * t - b)..(ε k * t + b), (N k).bundle.sliceEnergy D τ) ≤
      ∫⁻ x in {x | |W.time x - t| ≤ b} ∩ (W.endAt k).map.target,
        F.endDensity W.time A x ∂T.volume := by
  have h0 : 0 ≤ ∫ τ in (ε k * t - b)..(ε k * t + b), (N k).bundle.sliceEnergy D τ :=
    intervalIntegral.integral_nonneg (le_add_of_le_of_nonneg (sub_le_self _ hb) hb) fun τ _ =>
        sliceEnergy_nonneg _ _
  have h1 : ∫ τ in (ε k * t - b)..(ε k * t + b), (N k).bundle.sliceEnergy D τ =
      |∫ τ in (ε k * (t - b))..(ε k * (t + b)), (N k).bundle.sliceEnergy D τ| := by
    rw [← abs_of_nonneg h0]
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> rw [h]
    · simp only [one_mul]
    · rw [intervalIntegral.integral_symm, abs_neg]
      ring_nf
  rw [h1, W.ofReal_abs_integral_sliceEnergy hA hD
      (sub_nonneg.2 ((le_add_of_nonneg_right zero_le_one).trans ht))
      (le_add_of_le_of_nonneg (sub_le_self _ hb) hb)
    fun p hp => hDA p ((le_sub_iff_add_le'.2 ht).trans hp.le)]
  refine lintegral_mono_set (inter_subset_inter_left _ fun x ⟨h2, h3⟩ => ?_)
  rw [mem_ofPred_eq, abs_le]
  constructor <;> linarith

end FurtherProofs.Orbifold.QuaternionBundle.Ends
