/-
Solutions on bundles which are the same on the ends of a four-orbifold, up to quiet times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.BrokenEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EnergyBound
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearUntil
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RelativeSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelativeEnds

/-!
# Quiet times for solutions on a sequence of bundles

Each solution of a sequence over a four-orbifold with cylindrical ends may live on another bundle,
but the bundles are the same on the ends.  If the solutions have the same limits and their charges
are bounded from above, there are quiet times up to which they are near classes, and after these
times they break into trajectories.

## Main result

* `FurtherProofs.Orbifold.Family.IsAdapted.exists_areNearUntil`
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {C : Set M} {ι : Type*}
  {l : Ultrafilter ι} {T' : ι → MetricFrame I M 4} {F' : ∀ n, QuaternionBundle (T' n)}
  {z : ι → Λ × (M → FormSpace)} {l₀ : Λ} {Z : Λ → (M → FormSpace) → Φ}
  {x : ∀ k, (N k).CriticalClass} {c : ℝ} {ρ : ι → ℝ}

/-- **Solutions on bundles which are the same on the ends** are near classes up to quiet times, and
after these times they break into trajectories. -/
theorem Family.IsAdapted.exists_areNearUntil (hP : P.IsAdapted W) (hN : ∀ k, (N k).term.IsRegular)
    (hC : IsClosed C) (hPC : P.IsWithin C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hF : ∀ n, (F' n).IsRelative F C) (hρ : Tendsto ρ l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, (F' n).IsConnection (z n).2)
    (he : ∀ n, (((hF n).carryFamily hC hPC).problem Z).equation (z n) = 0)
    (hx : ∀ᶠ n in l, (z n).2 ∈ ((hF n).ends W hWC).withLimits x)
    (hq : ∀ᶠ n in l, (F' n).charge (z n).2 ≤ c) :
    ∃ (t : ι → ℝ) (u : ∀ k, (N k).CriticalClass) (q : κ → ℝ) (B : ι → M → FormSpace) (c' : ℝ),
      Tendsto (fun n => (F' n).charge (z n).2) l (𝓝 c') ∧
      W.AreNearUntil F' l (fun n => (z n).2) t u (c' - ∑ᶠ k, q k) ∧
        ∀ k, W.IsBrokenAfter l B t k (u k) (x k) (q k) := by
  have := Fintype.ofFinite κ
  have hτ := W.isEndSystem.contMDiff.continuous
  have hm (R r : ℝ) : MeasurableSet {x | R < W.time x ∧ W.time x < r} :=
    (measurableSet_lt measurable_const hτ.measurable).inter
      (measurableSet_lt hτ.measurable measurable_const)
  have hε (k : κ) (r : ℝ) : ε k * (ε k * r) = r := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  choose B hB hBA using fun n => (hF n).exists_eqOn hC (hz n)
  have hsame (n : ι) {y : M} (hy : 0 < W.time y) : (F' n).HasSameCurvature F (z n).2 (B n) y :=
    (hF n).hasSameCurvature (hB n) (hBA n)
      (mem_of_superset ((isOpen_lt continuous_const hτ).mem_nhds hy) hWC)
  -- the equations of the slices
  obtain ⟨R, hR, hcore, hs⟩ := hP.exists_isSliceTermAfter
  have hterm (n : ι) (k : κ) := (hF n).isSliceTermAfter_carryFamily hWC hC hPC hR (hs (z n).1 k)
  have hsA (n : ι) (k : κ) : (((hF n).ends W hWC).toEnd k).IsSolutionAfter (z n).2 R :=
    (hterm n k).isSolutionAfter_of_equation (hz n) (fun t y ht => P.metric_eq_one (z n).1
      (hcore _ (ht.trans_eq (W.time_map k (p := (t, y)) (hR.trans_lt ht)).symm))) (he n)
  have hsB (n : ι) (k : κ) : (W.toEnd k).IsSolutionAfter (B n) R :=
    (hF n).isSolutionAfter hWC (hB n) (hBA n) hR (hsA n k)
  -- the energies
  obtain ⟨b, hb⟩ := P.exists_norm_term_le l₀
  obtain ⟨C', hC'⟩ := W.exists_forall_lintegral_endDensity_le hN P.isSmoothFamily_metric
    P.isCompact_core (fun l x hx => P.metric_eq_one l hx) l₀ R b c
  have hE' : ∀ᶠ n in l, -C' ≤ (F' n).charge (z n).2 ∧ ((F' n).charge (z n).2 ≤ c →
      ∫⁻ x, (F' n).endDensity W.time (z n).2 x ∂(T' n).volume ≤ C') := by
    filter_upwards [hl.eventually hC', hl.eventually hb, hx] with n h1 h2 h3
    refine h1 (hF n).isIdentification_frame ((hF n).ends W hWC) rfl _ (z n).2 x (hterm n) (hz n)
      (fun y => ?_) (he n) h3
    rw [(hF n).term_carryFamily hC hPC (hB n) (hz n) (hBA n)]
    exact h2 _ (hB n) y
  obtain ⟨c', -, hc'⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map fun n => (F' n).charge (z n).2)
    (hE'.mp (hq.mono fun n h1 h2 => ⟨h2.1, h1⟩))
  have hE : ∀ᶠ n in l, ∫⁻ x, (F' n).endDensity W.time (z n).2 x ∂(T' n).volume ≤ C' :=
    hE'.mp (hq.mono fun n h1 h2 => h2.2 h1)
  obtain ⟨t, ht, -, hqt⟩ := exists_quiet_of_measure (l := l) hτ.measurable
    (fun n r => ((hF n).ends W hWC).withDensity_endDensity_ne_top (hz n) r) hρ
      ⟨C', hE.mono fun n hn => (measure_mono (subset_univ _)).trans
        ((withDensity_apply _ .univ).trans_le ((setLIntegral_le_lintegral _ _).trans hn))⟩
  have hBE (n : ι) {S : Set M} (hS : MeasurableSet S) (hS0 : ∀ y ∈ S, 0 < W.time y) :
      ∫⁻ y in S, F.endDensity W.time (B n) y ∂T.volume =
        ∫⁻ y in S, (F' n).endDensity W.time (z n).2 y ∂(T' n).volume := by
    rw [(hF n).isIdentification_frame.volume_eq]
    exact setLIntegral_congr_fun hS fun y hy => ((hsame n (hS0 y hy)).endDensity_eq _).symm
  replace hqt (δ : ℝ) (hδ : 0 < δ) : ∃ R, 0 ≤ R ∧ ∀ r, ∀ᶠ n in l,
      ∫⁻ y in {y | R < W.time y ∧ W.time y < t n + r}, (F' n).endDensity W.time (z n).2 y
        ∂(T' n).volume ≤ ENNReal.ofReal δ := by
    obtain ⟨S, hS⟩ := hqt δ hδ
    refine ⟨max S 0, le_max_right _ _, fun r => (hS r).mono fun n hn => ?_⟩
    rw [← withDensity_apply _ (hm _ _)]
    exact hn.trans' (measure_mono fun y hy => ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩)
  have hqB (δ : ℝ) (hδ : 0 < δ) : ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ y in {y | R < W.time y ∧ W.time y < t n + r}, F.endDensity W.time (B n) y ∂T.volume ≤
        ENNReal.ofReal δ := by
    obtain ⟨S, hS, h⟩ := hqt δ hδ
    exact ⟨S, fun r => (h r).mono fun n hn =>
      (hBE n (hm _ _) fun y hy => hS.trans_lt hy.1).trans_le hn⟩
  -- the classes
  obtain ⟨u, hu⟩ := W.exists_forall_isNear hN (hs l₀) hB ht
    (fun r => .of_forall fun n k s y hs _ i => hsB n k s y hs i) hqB
  -- the trajectories
  have hi : ∀ᶠ n in l, Integrable ((F' n).chargeDensity (z n).2) (T' n).volume :=
    hx.mono fun n hn => Ends.integrable_chargeDensity hN (hz n) hn fun k => ⟨R, hsA n k⟩
  have hcB (n : ι) (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      (F' n).chargeDensity (z n).2 ((W.endAt k).map p) =
        F.chargeDensity (B n) ((W.endAt k).map p) :=
    (hsame n (hp.trans_eq (W.time_map k hp).symm)).chargeDensity_eq
  have hmc (k : κ) (r : ℝ) : MeasurableSet {p : ℝ × (N k).Slice | r < ε k * p.1} :=
    measurableSet_lt measurable_const (measurable_fst.const_mul (ε k))
  have hend (k : κ) := W.exists_isBrokenAfter (hN k) hB ht ⟨R, .of_forall fun n => hsB n k⟩
    ⟨C', hE.mono fun n hn => (hBE n (W.endAt k).map.open_target.measurableSet fun y hy =>
      W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hy⟩)).trans_le
        ((setLIntegral_le_lintegral _ _).trans hn)⟩
    (W.tendsto_lintegral_of_quiet ht hqB) (s := u k) (s' := x k) (fun δ hδ => by
      obtain ⟨S, hS⟩ := hu δ hδ
      filter_upwards [hS, ht.eventually_ge_atTop S] with n hn h1
      exact hn k _ (h1.trans_eq (hε k _).symm) (hε k _).le)
    (hx.mono fun n hn δ hδ => by
      obtain ⟨S, hS⟩ := ((hF n).ends W hWC).exists_isNearAfter (hz n) hn (fun k => ⟨R, hsA n k⟩) hδ
      refine ⟨max S 1, fun r hr => ?_⟩
      rw [← (hF n).slice_eq hWC (hBA n) (one_pos.trans_le ((le_max_right _ _).trans hr))]
      exact hS k r ((le_max_left _ _).trans hr))
    (hi.mono fun n hn => (((((hF n).ends W hWC).endAt k).isIdentification.toIsIdentification
      |>.integrableOn_comp hn).mono_set fun p hp => ((W.endAt k).mem_source_map p).2 hp).congr_fun
        (fun p hp => hcB n k hp) (hmc k 0))
  choose q hq' hqc _ using hend
  refine ⟨t, u, q, B, c', hc', ⟨ht, ⟨C', hE.mono fun n => (setLIntegral_le_lintegral _ _).trans⟩,
    fun hδ => (hqt _ hδ).imp fun _ h => h.2, fun {δ} hδ => ?_, ?_⟩, hq'⟩
  · obtain ⟨S, hS⟩ := hu δ hδ
    refine ⟨max S 1, hS.mono fun n hn k r hr hr' => ?_⟩
    have h1 := hn k r ((le_max_left _ _).trans hr) hr'
    rwa [← (hF n).slice_eq hWC (hBA n) (one_pos.trans_le ((le_max_right _ _).trans hr))] at h1
  · rw [finsum_eq_sum_of_fintype]
    refine (Tendsto.sub hc' (tendsto_finsetSum _ fun k _ => hqc k)).congr' ?_
    filter_upwards [hi, ht.eventually_ge_atTop 0] with n hi h0
    rw [QuaternionBundle.charge, ((hF n).ends W hWC).isEndSystem.integral_eq_add hi h0,
      ← Finset.mul_sum, ← mul_sub]
    exact congrArg _ (sub_eq_of_eq_add (congrArg _ (Finset.sum_congr rfl fun k _ =>
      setIntegral_congr_fun (hmc k _) fun p hp => hcB n k (h0.trans_lt hp))))

end FurtherProofs.Orbifold
