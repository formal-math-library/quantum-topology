/-
The energy of solutions far out on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitEnergies
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment

/-!
# The energy far out on the ends

The energy of a solution up to a time, which is defined by its charge, grows with the time: the
growth is the energy of the solution between the two times.  So the energy beyond a time is
determined by the limits and by the charge.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.energy_sub`: the energy between two times.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.limitEnergy_sub`: the energy beyond a time.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (timeSlice)

/-- Integrals over an interval and over its reflection. -/
private theorem setIntegral_preimage_mul {ε : ℝ} (hε : ε * ε = 1) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in (ε * ·) ⁻¹' Ioc a b, f t = ε * ∫ t in (ε * a)..(ε * b), f t := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simp only [one_mul, preimage_id']
    rw [intervalIntegral.integral_of_le hab]
  · have h1 : (fun t : ℝ => -1 * t) ⁻¹' Ioc a b = Ico (-b) (-a) := by
      ext t
      simp only [mem_preimage, neg_one_mul, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [h1, neg_one_mul, neg_one_mul, neg_one_mul, intervalIntegral.integral_symm, neg_neg,
      intervalIntegral.integral_of_le (neg_le_neg hab), integral_Ioc_eq_integral_Ioo,
      integral_Ico_eq_integral_Ioo]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {A : M → FormSpace}
  {R a b : ℝ}

namespace QuaternionBundle.Ends

/-- **The energy between two times** is the growth of the energy. -/
theorem energy_sub (hA : F.IsConnection A) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ k t y, a ≤ ε k * t → ε k * t ≤ b → ∀ i : Fin 3,
      F.selfDualCurvature A i ((W.endAt k).map (t, y)) +
        (N k).term.toFun ((W.toEnd k).slice A t) y i = 0) : W.energy A b - W.energy A a =
      (∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b}, F.endDensity W.time A x ∂T.volume).toReal := by
  have (k : κ) := OrbifoldSpace.secondCountableTopology_quotient J (N k).Slice
  have hD (k : κ) : ∃ D : ℝ × (N k).Slice → FormSpace, (N k).term.IsSolutionOn
      {t | a ≤ ε k * t ∧ ε k * t ≤ b} D ∧ ∀ p : ℝ × (N k).Slice, a ≤ ε k * p.1 →
        D =ᶠ[𝓝 p] A ∘ (W.endAt k).map :=
    (W.toEnd k).exists_isSolutionOn hA ha (fun _ ht => ht.1) fun t ht y => h k t y ht.1 ht.2
  choose D hD hDA using hD
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  have hε := W.sign_mul_self
  set S := {x | a < W.time x ∧ W.time x ≤ b}
  have hS : MeasurableSet S := hτ measurableSet_Ioc
  have hslice (k : κ) {t : ℝ} (ht : a ≤ ε k * t) : timeSlice (D k) t = (W.toEnd k).slice A t :=
    funext fun y => by
      rw [timeSlice, (hDA k (t, y) ht).eq_of_nhds]
      rfl
  -- the energy identity on each end
  have h1 (k : κ) : ε k * ((∫ t in (ε k * a)..(ε k * b), ∫ y,
      (N k).bundle.cylinder.chargeDensity (D k) (t, y) ∂(N k).frame.volume) -
        ((N k).term.function ((W.toEnd k).slice A (ε k * b)) -
          (N k).term.function ((W.toEnd k).slice A (ε k * a)))) =
      |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy (D k) t| := by
    have key {s t : ℝ} (hst : s ≤ t) (h : Icc s t ⊆ {t | a ≤ ε k * t ∧ ε k * t ≤ b}) :
        ∫ t in s..t, ∫ y, (N k).bundle.cylinder.chargeDensity (D k) (t, y) ∂(N k).frame.volume =
          |∫ t in s..t, (N k).bundle.sliceEnergy (D k) t| + ((N k).term.function
            ((W.toEnd k).slice A t) - (N k).term.function ((W.toEnd k).slice A s)) := by
      have h1 := mul_left_cancel₀ (by positivity) (((hD k).mono h).intervalCharge_eq hst)
      rwa [hslice k (h (right_mem_Icc.2 hst)).1, hslice k (h (left_mem_Icc.2 hst)).1,
        ← abs_of_nonneg (intervalIntegral.integral_nonneg hst
          fun t _ => (N k).bundle.sliceEnergy_nonneg (D k) t)] at h1
    rcases mul_self_eq_one_iff.1 (hε k) with hk | hk
    · simp only [hk, one_mul]
      rw [key hab fun t ht => by simpa [hk] using ht, add_sub_cancel_right]
    · simp only [hk, neg_one_mul]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm (-b) (-a), abs_neg,
        key (neg_le_neg hab) fun t ht => by simpa [hk] using ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩]
      ring
  -- the charge between the two times
  have h2 : ∫ x in S, F.chargeDensity A x ∂T.volume = ∑ k, ε k * ∫ t in (ε k * a)..(ε k * b),
      ∫ y, (N k).bundle.cylinder.chargeDensity (D k) (t, y) ∂(N k).frame.volume := by
    have hi : IntegrableOn (F.chargeDensity A) S T.volume :=
      ((continuous_chargeDensity hA).continuousOn.integrableOn_compact
        (W.isEndSystem.isCompact_le b)).mono_set fun x hx => hx.2
    rw [← inter_eq_right.2 (show S ⊆ {x | 0 < W.time x} from fun x hx => ha.trans hx.1),
      ← setIntegral_indicator hS, W.isEndSystem.setIntegral_eq_sum (hi.integrable_indicator hS)]
    refine Finset.sum_congr rfl fun k _ => ?_
    set s : Set ℝ := (ε k * ·) ⁻¹' Ioc a b
    have hs : MeasurableSet s := (measurable_const_mul _) measurableSet_Ioc
    have h2 (p : ℝ × (N k).Slice) : (W.toEnd k).toEnd.pull (S.indicator (F.chargeDensity A)) p =
        (s ×ˢ univ).indicator ((N k).bundle.cylinder.chargeDensity (D k)) p := by
      by_cases hp : p ∈ (W.endAt k).map.source
      · have h3 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
        have h4 : (W.endAt k).map p ∈ S ↔ p.1 ∈ s := by
          rw [mem_ofPred_eq, h3]
          rfl
        refine (MetricFrame.End.pull_apply _ hp).trans ?_
        by_cases h5 : p.1 ∈ s
        · rw [indicator_of_mem (show p ∈ s ×ˢ univ from ⟨h5, mem_univ _⟩),
            chargeDensity_congr (hDA k p h5.1.le)]
          exact (indicator_of_mem (h4.2 h5) _).trans (chargeDensity_comp
            (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification hp (hA.1.isDiffAt _)).symm
        · exact (indicator_of_notMem (mt h4.1 h5) _).trans
            (indicator_of_notMem (fun h => h5 h.1) _).symm
      · rw [indicator_of_notMem fun h => hp (((W.endAt k).mem_source_map p).2 (ha.trans h.1.1))]
        exact indicator_of_notMem hp _
    have h3 : IntegrableOn ((N k).bundle.cylinder.chargeDensity (D k)) (s ×ˢ univ)
        (volume.prod (N k).frame.volume) := by
      rw [← (N k).frame.volume_cylinder]
      exact ((continuous_chargeDensity (hD k).isConnection).continuousOn.integrableOn_compact
        ((((Homeomorph.mulLeft₀ (ε k) (left_ne_zero_of_mul_eq_one (hε k))).isCompact_preimage.2
          (isCompact_Icc (a := a) (b := b)))).prod isCompact_univ)).mono_set
            (prod_mono_left (preimage_mono Ioc_subset_Icc_self))
    refine (integral_congr_ae (.of_forall h2)).trans ((integral_indicator (hs.prod .univ)).trans ?_)
    rw [← setIntegral_preimage_mul (hε k) _ hab]
    refine (congrArg (fun μ => ∫ p in s ×ˢ univ, (N k).bundle.cylinder.chargeDensity (D k) p ∂μ)
      (N k).frame.volume_cylinder).trans ((setIntegral_prod _ h3).trans ?_)
    simp only [Measure.restrict_univ]
    rfl
  have h3 : W.energy A b - W.energy A a =
      ∑ k, |∫ t in (ε k * a)..(ε k * b), (N k).bundle.sliceEnergy (D k) t| := by
    have h3 : ∫ x in {x | W.time x ≤ b}, F.chargeDensity A x ∂T.volume =
        ∫ x in {x | W.time x ≤ a}, F.chargeDensity A x ∂T.volume +
          ∫ x in S, F.chargeDensity A x ∂T.volume := by
      have hi : IntegrableOn (F.chargeDensity A) {x | W.time x ≤ b} T.volume :=
        (continuous_chargeDensity hA).continuousOn.integrableOn_compact
          (W.isEndSystem.isCompact_le b)
      have h3 : {x | W.time x ≤ b} = {x | W.time x ≤ a} ∪ S := by
        ext x
        exact ⟨fun h => (le_or_gt (W.time x) a).imp_right fun h' => ⟨h', h⟩,
          fun h => h.elim (fun h => h.trans hab) fun h => h.2⟩
      rw [h3] at hi ⊢
      exact setIntegral_union (disjoint_left.2 fun x hx hx' => hx'.1.not_ge hx) hS
        (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)
    simp_rw [← h1, mul_sub]
    rw [energy, energy, h3, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have h4 : S = ⋃ k, S ∩ (W.endAt k).map.target := by
    have h4 : ⋃ k, (W.endAt k).map.target = {x | 0 < W.time x} := W.isEndSystem.iUnion_target
    rw [← inter_iUnion, h4]
    exact (inter_eq_left.2 fun x hx => ha.trans hx.1).symm
  rw [h3, ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  conv_rhs => rw [h4]
  rw [lintegral_iUnion (fun k => hS.inter (W.endAt k).map.open_target.measurableSet)
    fun k l hkl => (W.isEndSystem.disjoint hkl).mono inter_subset_right inter_subset_right,
    tsum_fintype]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => W.ofReal_abs_integral_sliceEnergy hA
    (hD k).isConnection ha.le hab fun p hp => hDA k p hp.le)

/-- **The energy beyond a time** is the energy that is missing at this time. -/
theorem limitEnergy_sub [∀ k, ConnectedSpace (N k).Slice] (hA : F.IsConnection A)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (h : ∀ k, (W.toEnd k).IsSolutionAfter A R) (hR : R < a) (ha : 0 < a)
    (hi : Integrable (F.chargeDensity A) T.volume) :
    W.limitEnergy x (F.charge A) - W.energy A a =
      (∫⁻ x in {x | a < W.time x}, F.endDensity W.time A x ∂T.volume).toReal := by
  have hs (k : κ) : ∃ R, (W.toEnd k).IsSolutionAfter A R := ⟨R, h k⟩
  have h1 := (W.tendsto_energy hA hx hs hi).sub_const (W.energy A a)
  have h2 : {x | a < W.time x} = ⋃ b : ℝ, {x | a < W.time x ∧ W.time x ≤ b} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_and_left, iff_self_and]
    exact fun _ => ⟨_, le_rfl⟩
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  have h3 := tendsto_measure_iUnion_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
    (s := fun b : ℝ => {x | a < W.time x ∧ W.time x ≤ b})
    fun b b' hb x hx => ⟨hx.1, hx.2.trans hb⟩
  rw [← h2, withDensity_apply _ (measurableSet_lt measurable_const hτ)] at h3
  refine tendsto_nhds_unique h1 (((ENNReal.tendsto_toReal ((setLIntegral_le_lintegral _ _).trans_lt
    (lintegral_endDensity_lt_top hA hx hs)).ne).comp h3).congr' ?_)
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [W.energy_sub hA ha hb fun k t y ht _ => h k t y (hR.trans_le ht)]
  exact congrArg _ (withDensity_apply _ (hτ measurableSet_Ioc))

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
