/-
Solutions break into trajectories on the ends of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ExistsChain
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckIntegral

/-!
# Solutions break on the ends

After quiet times solutions with bounded energy on an end of a four-orbifold break into trajectories
and bubbles.  The charge beyond these times tends to the sum of their charges.

## Main definition and result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSegmentBetween`: segments on the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isBrokenAfter`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {k : κ}

/-- Between the times `t n` and `b n` the connections `A n` are on the end `k` a segment from the
class `s` to the class `s'`, whose charge tends to `q`. -/
def IsSegmentBetween {ι : Type*} (l : Filter ι) (A : ι → M → FormSpace) (t b : ι → ℝ) (k : κ)
    (s s' : (N k).CriticalClass) (q : ℝ) : Prop :=
  ∃ B : ι → ℝ × (N k).Slice → FormSpace,
    (∀ n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → B n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map) ∧
    if 0 < ε k then (N k).IsSegment l B t b s s' ∧
      Tendsto (fun n => (N k).bundle.intervalCharge (B n) (t n) (b n)) l (𝓝 q)
    else (N k).IsSegment l B (fun n => -b n) (fun n => -t n) s' s ∧
      Tendsto (fun n => (N k).bundle.intervalCharge (B n) (-b n) (-t n)) l (𝓝 q)

omit [I.Boundaryless] in
/-- Late times, from which on a connection has little energy and charge and is near its limit. -/
private theorem exists_late {A : M → FormSpace} {s : (N k).CriticalClass} {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ) : ∃ b, c ≤ b ∧ ((∀ δ > 0, ∃ R, W.IsNearAfter A k s δ R) →
      IntegrableOn (fun p => F.chargeDensity A ((W.endAt k).map p)) {p | 0 < ε k * p.1}
        (N k).frame.cylinder.volume → W.IsNearAfter A k s δ b ∧
      (∫⁻ x in (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume ≠ ⊤ →
        ∫⁻ x in {x | b < W.time x} ∩ (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume ≤
          ENNReal.ofReal δ) ∧
      ∀ b' ≥ b, |∫ p in {p | b' < ε k * p.1}, F.chargeDensity A ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume| ≤ δ) := by
  by_cases hsi : (∀ δ > 0, ∃ R, W.IsNearAfter A k s δ R) ∧
    IntegrableOn (fun p => F.chargeDensity A ((W.endAt k).map p)) {p | 0 < ε k * p.1}
      (N k).frame.cylinder.volume
  swap
  · exact ⟨c, le_rfl, fun hs hi => absurd ⟨hs, hi⟩ hsi⟩
  obtain ⟨hs, hi⟩ := hsi
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  obtain ⟨R, hR⟩ := hs δ hδ
  have h1 : ∀ᶠ b in atTop, ∫⁻ x in (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume ≠ ⊤ →
      ∫⁻ x in {x | b < W.time x} ∩ (W.endAt k).map.target, F.endDensity W.time A x ∂T.volume ≤
        ENNReal.ofReal δ := by
    refine eventually_imp_distrib_left.2 fun hE => ?_
    have hm (b : ℝ) : MeasurableSet {x | b < W.time x} := measurableSet_lt measurable_const hτ
    have h1 := tendsto_measure_iInter_atTop (s := fun b : ℝ => {x | b < W.time x})
      (μ := (T.volume.restrict (W.endAt k).map.target).withDensity (F.endDensity W.time A))
      (fun b => (hm b).nullMeasurableSet) (fun b b' hb x hx => hb.trans_lt hx)
      ⟨0, ((measure_mono (subset_univ _)).trans_lt (by
        rw [withDensity_apply _ .univ, Measure.restrict_univ]
        exact hE.lt_top)).ne⟩
    have h2 : ⋂ b : ℝ, {x | b < W.time x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
    rw [h2, measure_empty] at h1
    filter_upwards [h1.eventually_le_const (ENNReal.ofReal_pos.2 hδ)] with b hb
    rwa [Function.comp_apply, withDensity_apply _ (hm b), Measure.restrict_restrict (hm b)] at hb
  have h2 : ∀ᶠ b in atTop, |∫ p in {p | b < ε k * p.1}, F.chargeDensity A ((W.endAt k).map p)
      ∂(N k).frame.cylinder.volume| ≤ δ := by
    have h2 := tendsto_setIntegral_of_antitone
      (s := fun b : ℝ => {p : ℝ × (N k).Slice | b < ε k * p.1})
      (fun b => measurableSet_lt measurable_const (measurable_fst.const_mul (ε k)))
      (fun b b' hb p hp => hb.trans_lt hp) ⟨0, hi⟩
    have h3 : ⋂ b : ℝ, {p : ℝ × (N k).Slice | b < ε k * p.1} = ∅ :=
      eq_empty_of_forall_notMem fun p hp => lt_irrefl (ε k * p.1) (mem_iInter.1 hp (ε k * p.1))
    rw [h3, setIntegral_empty] at h2
    simpa using h2.abs.eventually_le_const (by simpa using hδ)
  obtain ⟨b, hb⟩ := ((eventually_ge_atTop c).and
    ((eventually_ge_atTop R).and (h1.and h2))).exists_forall_of_atTop
  obtain ⟨hbc, hbR, hbE, -⟩ := hb b le_rfl
  exact ⟨b, hbc, fun _ _ => ⟨fun t ht => hR t (hbR.trans ht), hbE, fun b' hb' => (hb b' hb').2.2.2⟩⟩

variable {ι : Type*} {A : ι → M → FormSpace} {t : ι → ℝ} {s s' : (N k).CriticalClass}

/-- **An end after quiet times** is a segment on the cylinder, up to times which are as late as one
likes.  The charge beyond these tends to zero. -/
private theorem exists_isSegment_after {l : Filter ι} (hA : ∀ n, F.IsConnection (A n))
    (ht : Tendsto t l atTop) (h : ∃ R, ∀ᶠ n in l, (W.toEnd k).IsSolutionAfter (A n) R)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in (W.endAt k).map.target, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hq : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
    (hs : ∀ δ > 0, ∀ᶠ n in l, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) s)
    (hs' : ∀ᶠ n in l, ∀ δ > 0, ∃ R, W.IsNearAfter (A n) k s' δ R)
    (hi : ∀ᶠ n in l, IntegrableOn (fun p => F.chargeDensity (A n) ((W.endAt k).map p))
      {p | 0 < ε k * p.1} (N k).frame.cylinder.volume) (β : ι → ℝ) :
    ∃ (D : ι → ℝ × (N k).Slice → FormSpace) (b : ι → ℝ),
      (∀ n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map) ∧
      (∀ n, β n ≤ b n) ∧ (∀ δ > 0, ∀ᶠ n in l, W.IsNearAfter (A n) k s' δ (b n)) ∧
      (if 0 < ε k then (N k).IsSegment l D t b s s' else
        (N k).IsSegment l D (fun n => -b n) (fun n => -t n) s' s) ∧
      Tendsto (fun n => (Real.pi ^ 2)⁻¹ * ∫ p in {p | t n < ε k * p.1},
        F.chargeDensity (A n) ((W.endAt k).map p) ∂(N k).frame.cylinder.volume -
          if 0 < ε k then (N k).bundle.intervalCharge (D n) (t n) (b n) else
            (N k).bundle.intervalCharge (D n) (-b n) (-t n)) l (𝓝 0) := by
  have hε := W.sign_mul_self k
  choose D hD hDA hDs using fun n => W.exists_isConnection (k := k) (hA n)
  -- late times
  set δ : ι → ℝ := fun n => (|t n| + 1)⁻¹
  have hδ (n : ι) : 0 < δ n := by positivity
  have hδ0 : Tendsto δ l (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 (tendsto_abs_atTop_atTop.comp ht)).inv_tendsto_atTop
  choose b₀ hb₀ hbl using fun n =>
    W.exists_late (A := A n) (k := k) (s := s') (hδ n) (max (β n) (t n))
  replace hbl := (hs'.and hi).mono fun n hn => hbl n hn.1 hn.2
  set b : ι → ℝ := fun n => b₀ n + |t n|
  have hb (n : ι) : max (β n) (t n) ≤ b n :=
    (hb₀ n).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hle (n : ι) : t n ≤ b n := (le_max_right _ _).trans (hb n)
  have hbt : Tendsto b l atTop := tendsto_atTop_mono hle ht
  -- the solutions on the cylinder
  obtain ⟨R, hR⟩ := h
  have hsol : ∀ᶠ n in l, (N k).term.IsSolutionOn {τ | max R 1 < ε k * τ} (D n) :=
    hR.mono fun n hn => ⟨hD n, fun τ (hτ : max R 1 < ε k * τ) y i => by
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hτ
      obtain ⟨h3, h4⟩ := hDs n τ h2.le
      rw [h3, h4]
      exact hn τ y h1 i⟩
  -- they are calm at times which tend to infinity
  have hcalm {τ : ι → ℝ} {s : (N k).CriticalClass} (hτ : Tendsto τ l atTop)
      (h1 : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - τ n| ≤ r} ∩ (W.endAt k).map.target,
        F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
      (h2 : ∀ δ > 0, ∀ᶠ n in l, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * τ n)) s) :
      (N k).IsCalmAt l D (fun n => ε k * τ n) s := by
    refine ⟨fun {r} hr => ?_, fun {δ} hδ => ?_⟩
    · have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h1 r)
          (.of_forall fun _ => zero_le) ((hτ.eventually_ge_atTop (r + 1)).mono fun n hn =>
            W.ofReal_integral_sliceEnergy_le (hA n) (hD n) (hDA n) hr hn))
      exact h3.congr fun n => ENNReal.toReal_ofReal
        (intervalIntegral.integral_nonneg (by linarith) fun τ _ => sliceEnergy_nonneg _ _)
    · filter_upwards [h2 δ hδ, hτ.eventually_ge_atTop 1] with n hn h1
      rw [(hDs n (ε k * τ n) (by rwa [← mul_assoc, hε, one_mul])).1]
      exact hn
  have hcalm_t := hcalm ht (fun r => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hq r) (fun _ => zero_le) fun n => lintegral_mono_set inter_subset_left) hs
  obtain ⟨C, hC⟩ := hE
  have hcalm_b := hcalm (s := s') hbt (fun r => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hδ0) (.of_forall fun _ => zero_le) ?_
    filter_upwards [hbl, hC, (tendsto_abs_atTop_atTop.comp ht).eventually_gt_atTop r]
      with n hbl hn hr
    refine (lintegral_mono_set (inter_subset_inter_left _
      fun x (hx : |W.time x - b n| ≤ r) => ?_)).trans
      (hbl.2.1 (hn.trans_lt ENNReal.coe_lt_top).ne)
    have h1 : b₀ n + |t n| - W.time x ≤ r := by linarith [(abs_le.1 hx).1]
    have h2 : r < |t n| := hr
    exact (by linarith : b₀ n < W.time x)) fun δ hδ => by
      filter_upwards [hbl, hδ0.eventually_le_const hδ] with n hbl hn
      refine (hbl.1 (ε k * b n) ?_).mono hn
      rw [← mul_assoc, hε, one_mul]
      exact le_add_of_nonneg_right (abs_nonneg _)
  -- the charge
  have hch : ∀ᶠ n in l, ∫ p in {p | t n < ε k * p.1}, F.chargeDensity (A n) ((W.endAt k).map p)
      ∂(N k).frame.cylinder.volume = (∫ u in (t n)..(b n), ∫ y,
        (N k).bundle.cylinder.chargeDensity (D n) (ε k * u, y) ∂(N k).frame.volume) +
      ∫ p in {p | b n < ε k * p.1}, F.chargeDensity (A n) ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume := by
    filter_upwards [hi, ht.eventually_ge_atTop 1] with n hi hn
    have hm : MeasurableSet {p : ℝ × (N k).Slice | ε k * p.1 ≤ b n} :=
      measurableSet_le (measurable_fst.const_mul (ε k)) measurable_const
    have hti := hi.mono_set (s := {p | t n < ε k * p.1}) fun p hp =>
      one_pos.trans (hn.trans_lt hp)
    have hS : {p : ℝ × (N k).Slice | t n < ε k * p.1} \ {p | ε k * p.1 ≤ b n} =
        {p | b n < ε k * p.1} := by
      ext p
      rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, not_le]
      exact and_iff_right_of_imp (hle n).trans_lt
    rw [← integral_inter_add_sdiff hm hti, hS, ← setIntegral_indicator hm]
    refine congrArg (· + _) (SliceDatum.setIntegral_piece hε (hle n)
      (continuous_chargeDensity (hD n)).continuousOn (fun p h h' => ?_) fun p h => ?_)
    · rw [indicator_of_mem (show p ∈ {p | ε k * p.1 ≤ b n} from h'.le),
        chargeDensity_congr (hDA n p (hn.trans h.le))]
      exact (chargeDensity_comp (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
        (((W.endAt k).mem_source_map p).2 (one_pos.trans (hn.trans_lt h)))
          ((hA n).1.isDiffAt _)).symm
    · rw [indicator_of_notMem]
      exact not_le.2 h
  have hbi' : Tendsto (fun n => (Real.pi ^ 2)⁻¹ * ∫ p in {p | b n < ε k * p.1},
      F.chargeDensity (A n) ((W.endAt k).map p) ∂(N k).frame.cylinder.volume) l (𝓝 0) := by
    have h1 := (squeeze_zero_norm' (hbl.mono fun n hn => hn.2.2 (b n)
      (le_add_of_nonneg_right (abs_nonneg _))) hδ0).const_mul (Real.pi ^ 2)⁻¹
    rwa [mul_zero] at h1
  refine ⟨D, b, hDA, fun n => (le_max_left _ _).trans (hb n), fun δ hδ => ?_, ?_, hbi'.congr' ?_⟩
  · filter_upwards [hbl, hδ0.eventually_le_const hδ] with n hbl hn τ hτ
    exact (hbl.1 τ ((le_add_of_nonneg_right (abs_nonneg _)).trans hτ)).mono hn
  · rcases mul_self_eq_one_iff.1 hε with hk | hk
    · simp only [hk, one_mul] at hcalm_t hcalm_b hsol
      rw [if_pos (hk ▸ one_pos)]
      refine ⟨hD, fun r => ?_, .of_forall hle, hcalm_t, hcalm_b⟩
      filter_upwards [hsol, ht.eventually_ge_atTop (max R 1 + r)] with n hn h1
      exact hn.mono fun τ hτ => by
        have := hτ.1
        exact (by linarith : max R 1 < τ)
    · simp only [hk, neg_one_mul] at hcalm_t hcalm_b hsol
      rw [if_neg (by rw [hk]; norm_num)]
      refine ⟨hD, fun r => ?_, .of_forall fun n => neg_le_neg (hle n), hcalm_b, hcalm_t⟩
      filter_upwards [hsol, ht.eventually_ge_atTop (max R 1 + r)] with n hn h1
      exact hn.mono fun τ hτ => by
        have := hτ.2
        exact (by linarith : max R 1 < -τ)
  · filter_upwards [hch] with n hn
    rw [hn, mul_add, add_sub_right_comm, eq_comm, add_eq_right, sub_eq_zero]
    rcases mul_self_eq_one_iff.1 hε with hk | hk
    · simp only [hk, one_mul, one_pos, if_true]
      rfl
    · rw [if_neg (by rw [hk]; norm_num), intervalCharge, ← intervalIntegral.integral_comp_neg]
      simp only [hk, neg_one_mul]

/-- **Solutions break into trajectories on an end** after quiet times.  Their charge there is that
of segments up to times which are as late as one likes. -/
theorem exists_isBrokenAfter [ConnectedSpace (N k).Slice] {l : Ultrafilter ι}
    (hN : (N k).term.IsRegular) (hA : ∀ n, F.IsConnection (A n)) (ht : Tendsto t l atTop)
    (h : ∃ R, ∀ᶠ n in l, (W.toEnd k).IsSolutionAfter (A n) R)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in (W.endAt k).map.target, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (hq : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
    (hs : ∀ δ > 0, ∀ᶠ n in l, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) s)
    (hs' : ∀ᶠ n in l, ∀ δ > 0, ∃ R, W.IsNearAfter (A n) k s' δ R)
    (hi : ∀ᶠ n in l, IntegrableOn (fun p => F.chargeDensity (A n) ((W.endAt k).map p))
      {p | 0 < ε k * p.1} (N k).frame.cylinder.volume) :
    ∃ q, W.IsBrokenAfter l A t k s s' q ∧ Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
      ∫ p in {p | t n < ε k * p.1}, F.chargeDensity (A n) ((W.endAt k).map p)
        ∂(N k).frame.cylinder.volume) l (𝓝 q) ∧
        ∀ β : ι → ℝ, ∃ b, (∀ n, β n ≤ b n) ∧ W.IsSegmentBetween l A t b k s s' q := by
  have hseg := W.exists_isSegment_after hA ht h hE hq hs hs' hi
  obtain ⟨D, b, hDA, hb, hnear, hD, hch⟩ := hseg t
  obtain ⟨C, hC⟩ := hE
  have hDc (n : ι) : (N k).bundle.cylinder.IsConnection (D n) := by
    split_ifs at hD <;> exact hD.isConnection n
  have hEt : ∀ᶠ n in l,
      |∫ τ in (ε k * t n)..(ε k * b n), (N k).bundle.sliceEnergy (D n) τ| ≤ C := by
    filter_upwards [hC, ht.eventually_ge_atTop 1] with n hn h1
    rw [← ENNReal.ofReal_le_coe, W.ofReal_abs_integral_sliceEnergy (hA n) (hDc n) (by linarith)
      (hb n) fun p hp => hDA n p (by linarith)]
    exact (lintegral_mono_set inter_subset_right).trans hn
  obtain ⟨q, hq, hq'⟩ : ∃ q, (if 0 < ε k then (N k).IsChain l D b s' t s q else
      (N k).IsChain l D (fun n => -t n) s (fun n => -b n) s' q) ∧
      Tendsto (fun n => if 0 < ε k then (N k).bundle.intervalCharge (D n) (t n) (b n) else
        (N k).bundle.intervalCharge (D n) (-b n) (-t n)) l (𝓝 q) := by
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
    · simp only [hk, one_mul, one_pos, if_true] at hEt hD ⊢
      exact hD.exists_isChain hN ⟨C, hEt.mono fun n hn => (le_abs_self _).trans hn⟩
    · have h0 : ¬0 < ε k := by
        rw [hk]
        norm_num
      simp only [hk, neg_one_mul] at hEt
      simp only [h0, if_false] at hD ⊢
      exact hD.exists_isChain hN ⟨C, hEt.mono fun n hn => by
        rw [intervalIntegral.integral_symm]
        exact (neg_le_abs _).trans hn⟩
  have hq₀ := hch.add hq'
  simp only [sub_add_cancel, zero_add] at hq₀
  refine ⟨q, ⟨D, b, fun n p hp => (hDA n p hp).eq_of_nhds, hnear, hq⟩, hq₀, fun β => ?_⟩
  obtain ⟨D, b, hDA, hb, -, hD, hch⟩ := hseg β
  have hq₁ := hq₀.sub hch
  simp only [sub_sub_cancel, sub_zero] at hq₁
  refine ⟨b, hb, D, hDA, ?_⟩
  split_ifs at hD hq₁ ⊢ <;> exact ⟨hD, hq₁⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
