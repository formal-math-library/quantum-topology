/-
The energy of a solution on an end after a time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Segment
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder

/-!
# The energy after a time

A solution on an end has little energy after a time if its charge there is small and its slices stay
near one class.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lintegral_end_le`: the energy on an end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_lintegral_end`: families of
  solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (timeSlice)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {k : κ}

/-- The energy between two times. -/
private theorem lintegral_between_le {A : M → FormSpace} (hA : F.IsConnection A) {R a b : ℝ}
    (ha : 1 ≤ a) (hR : R < a) (hab : a ≤ b) (h : (W.toEnd k).IsSolutionAfter A R) {c : ℝ}
    (hc : |(N k).term.function ((W.toEnd k).slice A (ε k * b)) -
      (N k).term.function ((W.toEnd k).slice A (ε k * a))| ≤ c) :
    ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target,
        F.endDensity W.time A x ∂T.volume ≤
      ENNReal.ofReal (∫ p in {p | a < ε k * p.1} ∩ {p | ε k * p.1 ≤ b},
        F.chargeDensity A ((W.endAt k).map p) ∂(N k).frame.cylinder.volume + c) := by
  have hε := W.sign_mul_self k
  obtain ⟨D, hD, hDA, hDs⟩ := W.exists_isConnection (k := k) hA
  rw [← W.ofReal_abs_integral_sliceEnergy hA hD (by linarith) hab fun p hp => hDA p (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : MeasurableSet {p : ℝ × (N k).Slice | ε k * p.1 ≤ b} :=
    measurableSet_le (measurable_fst.const_mul (ε k)) measurable_const
  have h1 : ∫ p in {p | a < ε k * p.1} ∩ {p | ε k * p.1 ≤ b},
      F.chargeDensity A ((W.endAt k).map p) ∂(N k).frame.cylinder.volume =
        ∫ u in a..b, ∫ y, (N k).bundle.cylinder.chargeDensity D (ε k * u, y)
          ∂(N k).frame.volume := by
    rw [← setIntegral_indicator hm]
    refine SliceDatum.setIntegral_piece hε hab (continuous_chargeDensity hD).continuousOn
      (fun p h h' => ?_) fun p h => ?_
    · rw [indicator_of_mem (show p ∈ {p | ε k * p.1 ≤ b} from h'.le),
        chargeDensity_congr (hDA p (ha.trans h.le))]
      exact (chargeDensity_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
        (((W.endAt k).mem_source_map p).2 (one_pos.trans (ha.trans_lt h))) (hA.1.isDiffAt _)).symm
    · rw [indicator_of_notMem]
      exact not_le.2 h
  have hs {t : ℝ} (ht : a ≤ ε k * t) : timeSlice D t = (W.toEnd k).slice A t :=
    (hDs t (ha.trans ht)).1
  have hsol {s t : ℝ} (h' : ∀ u ∈ Icc s t, a ≤ ε k * u) : (N k).term.IsSolutionOn (Icc s t) D :=
    ⟨hD, fun u hu y i => by
      obtain ⟨h2, h3⟩ := hDs u (ha.trans (h' u hu))
      rw [h2, h3]
      exact h u y (hR.trans_le (h' u hu)) i⟩
  rw [h1]
  rw [← hs (by rwa [← mul_assoc, hε, one_mul]), ← hs (by rw [← mul_assoc, hε, one_mul])] at hc
  rcases mul_self_eq_one_iff.1 hε with hk | hk
  · simp only [hk, one_mul] at hsol hc ⊢
    have h2 := mul_left_cancel₀ (by positivity) ((hsol fun u hu => hu.1).intervalCharge_eq hab)
    rw [h2, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun t _ => sliceEnergy_nonneg _ _)]
    linarith [neg_abs_le ((N k).term.function (timeSlice D b) -
      (N k).term.function (timeSlice D a))]
  · simp only [hk, neg_one_mul] at hsol hc ⊢
    have h2 := mul_left_cancel₀ (by positivity) ((hsol fun u (hu : u ∈ Icc (-b) (-a)) =>
      le_neg.1 hu.2).intervalCharge_eq (neg_le_neg hab))
    rw [intervalIntegral.integral_comp_neg fun u =>
      ∫ y, (N k).bundle.cylinder.chargeDensity D (u, y) ∂(N k).frame.volume, h2,
      intervalIntegral.integral_symm, abs_neg, abs_of_nonneg
        (intervalIntegral.integral_nonneg (neg_le_neg hab) fun t _ => sliceEnergy_nonneg _ _)]
    linarith [le_abs_self ((N k).term.function (timeSlice D (-b)) -
      (N k).term.function (timeSlice D (-a)))]

/-- **The energy on an end** after a time. -/
theorem lintegral_end_le {A : M → FormSpace} (hA : F.IsConnection A) {R a : ℝ} (ha : 1 ≤ a)
    (hR : R < a) (h : (W.toEnd k).IsSolutionAfter A R)
    (hi : IntegrableOn (fun p => F.chargeDensity A ((W.endAt k).map p)) {p | a < ε k * p.1}
      (N k).frame.cylinder.volume) {c : ℝ}
    (hc : ∀ t, a ≤ ε k * t → |(N k).term.function ((W.toEnd k).slice A t) -
      (N k).term.function ((W.toEnd k).slice A (ε k * a))| ≤ c) :
    ∫⁻ x in {x | a < W.time x} ∩ (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume ≤
      ENNReal.ofReal (∫ p in {p | a < ε k * p.1}, F.chargeDensity A ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume + c) := by
  have hε := W.sign_mul_self k
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  have hS : {x | a < W.time x} ∩ (W.endAt k).map.target =
      ⋃ b : ℝ, {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target := by
    rw [← iUnion_inter]
    refine congrArg (· ∩ _) (ext fun x => ?_)
    simp only [mem_ofPred_eq, mem_iUnion, exists_and_left, iff_self_and]
    exact fun _ => ⟨_, le_rfl⟩
  have hS' : {p : ℝ × (N k).Slice | a < ε k * p.1} =
      ⋃ b : ℝ, {p | a < ε k * p.1} ∩ {p | ε k * p.1 ≤ b} := by
    rw [← inter_iUnion]
    exact (inter_eq_left.2 fun p _ => mem_iUnion.2 ⟨ε k * p.1, le_refl (ε k * p.1)⟩).symm
  have h1 := tendsto_measure_iUnion_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
    (s := fun b : ℝ => {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target)
    fun b b' hb x hx => ⟨⟨hx.1.1, hx.1.2.trans hb⟩, hx.2⟩
  have h2 := tendsto_setIntegral_of_monotone (μ := (N k).frame.cylinder.volume)
    (f := fun p => F.chargeDensity A ((W.endAt k).map p))
    (s := fun b : ℝ => {p : ℝ × (N k).Slice | a < ε k * p.1} ∩ {p | ε k * p.1 ≤ b})
    (fun b => (measurableSet_lt measurable_const (measurable_fst.const_mul (ε k))).inter
      (measurableSet_le (measurable_fst.const_mul (ε k)) measurable_const))
    (fun b b' hb p hp => ⟨hp.1, hp.2.trans hb⟩) (hS' ▸ hi)
  have hm := (W.endAt k).map.open_target.measurableSet
  rw [← hS, withDensity_apply _ ((measurableSet_lt measurable_const hτ).inter hm)] at h1
  rw [← hS'] at h2
  refine le_of_tendsto_of_tendsto h1 (ENNReal.tendsto_ofReal (h2.add_const c)) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (withDensity_apply _ ((hτ measurableSet_Ioc).inter hm)).trans_le
    (W.lintegral_between_le hA ha hR hb h (hc _ (by rwa [← mul_assoc, hε, one_mul])))

/-- **Families of solutions** which lose no charge on an end and stay near one class there lose no
energy. -/
theorem tendsto_lintegral_end {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace} {t : ι → ℝ}
    {s : (N k).CriticalClass} (hA : ∀ n, F.IsConnection (A n)) (ht : Tendsto t l atTop)
    (h : ∃ R, ∀ᶠ n in l, (W.toEnd k).IsSolutionAfter (A n) R)
    (hi : ∀ n, IntegrableOn (fun p => F.chargeDensity (A n) ((W.endAt k).map p))
      {p | 0 < ε k * p.1} (N k).frame.cylinder.volume)
    (hq : Tendsto (fun n => ∫ p in {p | t n < ε k * p.1}, F.chargeDensity (A n)
      ((W.endAt k).map p) ∂(N k).frame.cylinder.volume) l (𝓝 0))
    (hs : ∀ δ > 0, ∀ᶠ n in l, W.IsNearAfter (A n) k s δ (t n)) :
    Tendsto (fun n => ∫⁻ x in {x | t n < W.time x} ∩ (W.endAt k).map.target,
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0) := by
  have hε := W.sign_mul_self k
  obtain ⟨R, hR⟩ := h
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨e', he', hee'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  replace he' : (0 : ℝ) < e' := by exact_mod_cast he'
  set K := (N k).term.bound * (N k).frame.volume.real univ
  have hK : 0 ≤ K := by positivity
  set δ : ℝ := e' / (4 * (K + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [hR, hq.eventually_le_const (half_pos he'), hs δ hδ,
    ht.eventually_ge_atTop 1, ht.eventually_gt_atTop R] with n h1 h2 h3 h4 h5
  have h6 {τ : ℝ} (hτ : t n ≤ ε k * τ) :
      |(N k).term.function ((W.toEnd k).slice (A n) τ) - (N k).value s| ≤ e' / 4 := by
    obtain ⟨D, hD, -, hDs⟩ := W.exists_isConnection (k := k) (hA n)
    have h7 := (h3 τ hτ).abs_function_sub_le
      ((hDs τ (h4.trans hτ)).1 ▸ hD.isConnectionPath_timeSlice.isConnection τ)
    refine h7.trans ?_
    have h8 : (N k).term.bound * δ * (N k).frame.volume.real univ = K * e' / (4 * (K + 1)) := by
      ring
    rw [h8, div_le_div_iff₀ (by positivity) four_pos]
    nlinarith
  refine (W.lintegral_end_le (hA n) h4 h5 h1 ((hi n).mono_set fun p hp =>
    one_pos.trans (h4.trans_lt hp)) (c := e' / 2) fun τ hτ => ?_).trans
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans (ENNReal.ofReal_coe_nnreal.trans_le hee'.le))
  have h7 := abs_le.1 (h6 hτ)
  have h8 := abs_le.1 (h6 (τ := ε k * t n) (by rw [← mul_assoc, hε, one_mul]))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
