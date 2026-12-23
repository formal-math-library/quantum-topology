/-
Ends of four-manifolds between quiet times and late times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.EndEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Segment
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitSlices

/-!
# Segments on the ends

Solutions on a four-manifold with cylindrical ends have little energy near times which tend to
infinity.  Between these times and later ones, at which they are near their limits, they are
segments on the cylinders.  Their charges are those before these times and those of the segments.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isSegment`: the segments.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {ι : Type*} {l : Filter ι} {A : ι → M → FormSpace} {t b : ι → ℝ}

/-- **An end between two quiet times** is a segment on the cylinder. -/
private theorem exists_isSegment_end (k : κ) (hA : ∀ n, F.IsConnection (A n))
    (ht : Tendsto t l atTop) (htb : ∀ᶠ n in l, t n ≤ b n)
    (hs : ∃ R, ∀ n, (W.toEnd k).IsSolutionAfter (A n) R)
    (hq : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
    (hq' : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - b n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0)) {u x : (N k).CriticalClass}
    (hu : ∀ δ > 0, ∀ᶠ n in l, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) u)
    (hx : ∀ δ > 0, ∀ᶠ n in l, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * b n)) x) :
    ∃ D : ι → ℝ × (N k).Slice → FormSpace, (∀ n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 →
      D n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map) ∧
        if 0 < ε k then (N k).IsSegment l D t b u x else
          (N k).IsSegment l D (fun n => -b n) (fun n => -t n) x u := by
  obtain ⟨R, hR⟩ := hs
  have h1 (n : ι) : ∃ D, (N k).term.IsSolutionOn {t | max R 1 < ε k * t} D ∧
      ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A n ∘ (W.endAt k).map :=
    (W.toEnd k).exists_isSolutionOn (hA n) one_pos
      (fun t (ht : max R 1 < ε k * t) => (le_max_right R 1).trans ht.le)
      fun t (ht : max R 1 < ε k * t) y i => hR n t y ((le_max_left R 1).trans_lt ht) i
  choose D hD hDA using h1
  have hε (τ : ℝ) : ε k * (ε k * τ) = τ := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hb : Tendsto b l atTop := tendsto_atTop_mono' l htb ht
  have calm {τ : ι → ℝ} (hτ : Tendsto τ l atTop) (hq : ∀ r, Tendsto (fun n =>
      ∫⁻ x in {x | |W.time x - τ n| ≤ r}, F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
      {s : (N k).CriticalClass} (hs : ∀ δ > 0, ∀ᶠ n in l,
        (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * τ n)) s) :
      (N k).IsCalmAt l D (fun n => ε k * τ n) s := by
    refine ⟨fun {r} hr => ?_, fun {δ} hδ => ?_⟩
    · have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq r)
        (.of_forall fun _ => zero_le) ((hτ.eventually_ge_atTop (r + 1)).mono fun n hn =>
          (W.ofReal_integral_sliceEnergy_le (hA n) (hD n).isConnection (hDA n) hr hn).trans
            (lintegral_mono_set inter_subset_left))
      refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun n => ?_
      exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by linarith) fun s _ =>
        sliceEnergy_nonneg _ s)
    · filter_upwards [hs δ hδ, hτ.eventually_ge_atTop 1] with n hn h1
      have h2 : timeSlice (D n) (ε k * τ n) = (W.toEnd k).slice (A n) (ε k * τ n) :=
        funext fun y => by
          rw [timeSlice, (hDA n (ε k * τ n, y) (h1.trans_eq (hε _).symm)).eq_of_nhds]
          rfl
      rwa [h2]
  have h2 := calm ht hq hu
  have h3 := calm hb hq' hx
  refine ⟨D, hDA, ?_⟩
  have h4 (r : ℝ) := ht.eventually_gt_atTop (max R 1 + r)
  split_ifs with hk
  · have hk : ε k = 1 :=
      (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_right (by rintro h'; linarith)
    simp only [hk, one_mul] at h2 h3 hD
    exact ⟨fun n => (hD n).isConnection, fun r => (h4 r).mono fun n hn =>
      (hD n).mono fun τ hτ => (by linarith [hτ.1] : max R 1 < τ), htb, h2, h3⟩
  · have hk : ε k = -1 :=
      (mul_self_eq_one_iff.1 (W.sign_mul_self k)).resolve_left (by rintro h'; linarith)
    simp only [hk, neg_one_mul] at h2 h3 hD
    exact ⟨fun n => (hD n).isConnection, fun r => (h4 r).mono fun n hn =>
      (hD n).mono fun τ hτ => (by linarith [hτ.2] : max R 1 < -τ),
        htb.mono fun n => neg_le_neg, h3, h2⟩

/-- **The charge between two times** is that of the pieces of the ends. -/
private theorem charge_before_eq_add [T2Space M] [Fintype κ] {A : M → FormSpace}
    (hA : F.IsConnection A) {D : ∀ k, ℝ × (N k).Slice → FormSpace}
    (hD : ∀ k, (N k).bundle.cylinder.IsConnection (D k))
    (hDA : ∀ k (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D k =ᶠ[𝓝 p] A ∘ (W.endAt k).map) {t b : ℝ}
    (ht : 1 ≤ t) (htb : t ≤ b) :
    (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ b}, F.chargeDensity A x ∂T.volume =
      (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ t}, F.chargeDensity A x ∂T.volume +
        ∑ k, if 0 < ε k then (N k).bundle.intervalCharge (D k) t b else
          (N k).bundle.intervalCharge (D k) (-b) (-t) := by
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  have hb : MeasurableSet {x | W.time x ≤ b} := measurableSet_le hτ measurable_const
  have hi : IntegrableOn (F.chargeDensity A) {x | W.time x ≤ b} T.volume :=
    (continuous_chargeDensity hA).continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le b)
  have h1 := W.isEndSystem.integral_eq_add (hi.integrable_indicator hb) (by linarith : 0 ≤ t)
  have h0 : {x | W.time x ≤ t} ⊆ {x | W.time x ≤ b} := fun x hx => le_trans hx htb
  rw [integral_indicator hb, setIntegral_indicator hb, inter_eq_left.2 h0] at h1
  rw [h1, mul_add, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  refine (congrArg _ (SliceDatum.setIntegral_piece (W.sign_mul_self k) htb
    (continuous_chargeDensity (hD k)).continuousOn (fun p hp hp' => ?_) fun p hp => ?_)).trans ?_
  · have h3 : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2 (by linarith)
    have h4 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p h3
    rw [chargeDensity_congr (hDA k p (by linarith)), chargeDensity_comp
      (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification h3 (hA.1.isDiffAt _)]
    exact indicator_of_mem (show (W.endAt k).map p ∈ {x | W.time x ≤ b} from h4.trans_le hp'.le) _
  · have h3 : W.time ((W.endAt k).map p) = ε k * p.1 :=
      W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 (by linarith))
    exact indicator_of_notMem (show (W.endAt k).map p ∉ {x | W.time x ≤ b} from
      fun h => (hp.trans_eq h3.symm).not_ge h) _
  · rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
    · simp only [h, one_mul, zero_lt_one, if_true]
      rfl
    · rw [if_neg (by rw [h]; norm_num), intervalCharge, ← intervalIntegral.integral_comp_neg]
      simp only [h, neg_one_mul]

variable [T2Space M] [∀ k, ConnectedSpace (N k).Slice] {W}
  {x u : ∀ k, (N k).CriticalClass}

/-- Late times at which a solution is near its limits, with little energy and charge beyond. -/
theorem exists_late_time [Finite κ] (hN : ∀ k, (N k).term.IsRegular) {A : M → FormSpace}
    (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) {δ : ℝ} (hδ : 0 < δ) (r c : ℝ) :
    ∃ b, c ≤ b ∧ (∀ k, W.IsNearAfter A k (x k) δ b) ∧
      ∫⁻ x in {x | b - r < W.time x}, F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal δ ∧
      |F.charge A - (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ b},
        F.chargeDensity A x ∂T.volume| ≤ δ := by
  have hτ := W.isEndSystem.contMDiff.continuous.measurable
  obtain ⟨R, hR⟩ := Ends.exists_isNearAfter hA hx hs hδ
  -- the energy
  have h1 : Tendsto (fun b : ℝ => ∫⁻ x in {x | b < W.time x}, F.endDensity W.time A x ∂T.volume)
      atTop (𝓝 0) := by
    have hm (b : ℝ) : MeasurableSet {x | b < W.time x} := measurableSet_lt measurable_const hτ
    have h1 := tendsto_measure_iInter_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
      (s := fun b : ℝ => {x | b < W.time x}) (fun b => (hm b).nullMeasurableSet)
      (fun b b' h x (hx : b' < W.time x) => h.trans_lt hx) ⟨0, by
        rw [withDensity_apply _ (hm 0)]
        exact ((setLIntegral_le_lintegral _ _).trans_lt (lintegral_endDensity_lt_top hA hx hs)).ne⟩
    have h2 : ⋂ b : ℝ, {x | b < W.time x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
    rw [h2, measure_empty] at h1
    exact h1.congr fun b => withDensity_apply _ (hm b)
  -- the charge
  have h2 : Tendsto (fun b : ℝ => (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ b},
      F.chargeDensity A x ∂T.volume) atTop (𝓝 (F.charge A)) := by
    have hi := integrable_chargeDensity hN hA hx hs
    have h1 : ⋃ b : ℝ, {x | W.time x ≤ b} = univ :=
      iUnion_eq_univ_iff.2 fun x => ⟨W.time x, le_refl (W.time x)⟩
    have h2 := tendsto_setIntegral_of_monotone (μ := T.volume) (f := F.chargeDensity A)
      (s := fun b : ℝ => {x | W.time x ≤ b}) (fun b => measurableSet_le hτ measurable_const)
      (fun b b' h x hx => hx.trans h) (h1 ▸ hi.integrableOn)
    rw [h1, setIntegral_univ] at h2
    exact h2.const_mul _
  obtain ⟨b, h3, h4, h5, h6⟩ := ((eventually_ge_atTop c).and ((eventually_ge_atTop R).and
    (((h1.comp (tendsto_atTop_add_const_right _ (-r) tendsto_id)).eventually_le_const
      (ENNReal.ofReal_pos.2 hδ)).and (Metric.tendsto_nhds.1 h2 δ hδ)))).exists
  refine ⟨b, h3, fun k s hs => hR k s (h4.trans hs), h5, ?_⟩
  rw [abs_sub_comm]
  exact h6.le

/-- **Solutions far out on the ends** are segments on the cylinders, from times at which they are
quiet up to late times, and the charges of the segments are those which are missing before. -/
theorem exists_isSegment [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    (hA : ∀ n, F.IsConnection (A n)) (hx : ∀ n, A n ∈ W.withLimits x)
    (hs : ∃ R, ∀ n k, (W.toEnd k).IsSolutionAfter (A n) R) (ht : Tendsto t l atTop)
    (hq : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |W.time x - t n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0))
    (hu : ∀ δ > 0, ∀ᶠ n in l, ∀ k, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) (u k))
    (β : ι → ℝ) : ∃ (b : ι → ℝ) (D : ∀ k, ι → ℝ × (N k).Slice → FormSpace),
      (∀ n, β n ≤ b n) ∧ (∀ δ > 0, ∀ᶠ n in l, ∀ k, W.IsNearAfter (A n) k (x k) δ (b n)) ∧
      (∀ k n (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D k n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map) ∧
      (∀ k, if 0 < ε k then (N k).IsSegment l (D k) t b (u k) (x k) else
        (N k).IsSegment l (D k) (fun n => -b n) (fun n => -t n) (x k) (u k)) ∧
      Tendsto (fun n => F.charge (A n) - ((2 * Real.pi ^ 2)⁻¹ *
        ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume +
          ∑ k, if 0 < ε k then (N k).bundle.intervalCharge (D k n) (t n) (b n) else
            (N k).bundle.intervalCharge (D k n) (-b n) (-t n))) l (𝓝 0) := by
  obtain ⟨R, hs⟩ := hs
  choose b hβ hb hbE hbc using fun n => exists_late_time hN (hA n) (hx n) (fun k => ⟨R, hs n k⟩)
    (δ := (|t n| + 1)⁻¹) (by positivity) (|t n| + 1) (max (β n) (t n))
  have hδ : Tendsto (fun n => (|t n| + 1)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_abs_atTop_atTop.comp ht))
  have htb (n : ι) : t n ≤ b n := (le_max_right _ _).trans (hβ n)
  have hnear (δ : ℝ) (hδ0 : 0 < δ) : ∀ᶠ n in l, ∀ k, W.IsNearAfter (A n) k (x k) δ (b n) :=
    (hδ.eventually_le_const hδ0).mono fun n hn k s hs => (hb n k s hs).mono hn
  have hq' (r : ℝ) : Tendsto (fun n => ∫⁻ x in {x | |W.time x - b n| ≤ r},
      F.endDensity W.time (A n) x ∂T.volume) l (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (|t n| + 1)⁻¹) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [ht.eventually_ge_atTop r] with n hn
    refine (lintegral_mono_set fun x hx => ?_).trans (hbE n)
    have h2 := (abs_le.1 (show |W.time x - b n| ≤ r from hx)).1
    show b n - (|t n| + 1) < W.time x
    linarith [le_abs_self (t n)]
  choose D hDA hD using fun k => exists_isSegment_end W k hA ht (.of_forall htb)
    ⟨R, fun n => hs n k⟩ hq hq' (fun δ hδ => (hu δ hδ).mono fun n hn => hn k)
    fun δ hδ => (hnear δ hδ).mono fun n hn => hn k (ε k * b n) (by
      rw [← mul_assoc, W.sign_mul_self, one_mul])
  refine ⟨b, D, fun n => (le_max_left _ _).trans (hβ n), hnear, hDA, hD, ?_⟩
  refine squeeze_zero_norm' ?_ hδ
  filter_upwards [ht.eventually_ge_atTop 1] with n hn
  rw [← charge_before_eq_add W (hA n) (D := fun k => D k n) (fun k => ?_) (fun k => hDA k n) hn
    (htb n)]
  · exact hbc n
  · have h1 := hD k
    split_ifs at h1 <;> exact h1.isConnection n

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
