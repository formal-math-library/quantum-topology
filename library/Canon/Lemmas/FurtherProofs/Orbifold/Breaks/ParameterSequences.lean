/-
Sequences of solutions of small dimension whose parameters converge.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NearUntil
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmUntil

/-!
# Limits of solutions whose parameters converge

Solutions up to later and later times on the ends of a four-orbifold may have limits without bubbles
if their dimension is small.  Then solutions of small dimension for parameters which converge have
broken limits, and the dimension of the limit and of what is lost on the ends is that of the
solutions.  Nothing is assumed about the strata of the orbifold, nor about the other solutions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLimitBefore.exists_isBrokenLimit`: solutions
  which converge up to quiet times break into trajectories after them.
* `FurtherProofs.Orbifold.Family.HasInnerLimits.exists_isBrokenLimit`: broken limits of solutions
  of small dimension.
-/

open scoped Topology ENNReal NNReal
open Set MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {ι : Type*}

namespace QuaternionBundle.Ends

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [Finite κ] in
/-- The energy far out tends to zero. -/
private theorem tendsto_lintegral_far {A : M → FormSpace}
    (hA : ∫⁻ x, F.endDensity W.time A x ∂T.volume ≠ ⊤) :
    Tendsto (fun a : ℝ => ∫⁻ x in {x | a < W.time x}, F.endDensity W.time A x ∂T.volume) atTop
      (𝓝 0) := by
  have hm (a : ℝ) : MeasurableSet {x | a < W.time x} :=
    measurableSet_lt measurable_const W.isEndSystem.contMDiff.continuous.measurable
  have h1 := tendsto_measure_iInter_atTop (μ := T.volume.withDensity (F.endDensity W.time A))
    (s := fun a : ℝ => {x | a < W.time x}) (fun a => (hm a).nullMeasurableSet)
    (fun a b hab x hx => hab.trans_lt hx) ⟨0, ((measure_mono (subset_univ _)).trans_lt (by
      rw [withDensity_apply _ .univ, setLIntegral_univ]; exact hA.lt_top)).ne⟩
  have h2 : ⋂ a : ℝ, {x | a < W.time x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => lt_irrefl (W.time x) (mem_iInter.1 hx (W.time x))
  rw [h2, measure_empty] at h1
  exact h1.congr fun a => withDensity_apply _ (hm a)

omit [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **Solutions which lose nothing on the ends** are near their limits everywhere. -/
theorem IsLimitBefore.exists_isClose_of_quiet {P : Problem F.theory Λ Φ} {l : Filter ι}
    {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    {x : ∀ k, (N k).CriticalClass} (h : W.IsLimitBefore P l z t z' x 0)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) (ht : Tendsto t l atTop)
    (hA : ∀ n, F.IsConnection (z n).2) {R : ℝ}
    (hs : ∀ᶠ n in l, ∀ k, (W.toEnd k).IsSolutionAfter (z n).2 R)
    (hB : ∀ k, (W.toEnd k).IsSolutionAfter z'.2 R)
    (hq : ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z n).2) z'.2 δ := by
  obtain ⟨e, he, h1⟩ := W.exists_isQuiet_until hN hc
  obtain ⟨e', he', hee'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  obtain ⟨ρ, hρ, hρδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  obtain ⟨R₁, hR₁⟩ := hq e' (by exact_mod_cast he')
  obtain ⟨a, ⟨ha, haR, haR₁⟩, haB⟩ := (((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop R).and (eventually_ge_atTop R₁))).and
      ((tendsto_lintegral_far (W := W) (lintegral_endDensity_lt_top h.isField.1 h.mem_withLimits
        fun k => ⟨R, hB k⟩).ne).eventually_le_const he)).exists
  obtain ⟨L, η, hL, hη, h1⟩ := h1 a ρ ha (by exact_mod_cast hρ)
  filter_upwards [h.exists_isClose rfl (δ := η) (by exact_mod_cast hη), ht.eventually_ge_atTop L,
    hs, hR₁] with n ⟨A, hA', hAz, g, hg, hgA⟩ hn hs hE
  have h2 : {x | W.time x < L} ∪ ⋃ k, W.piece k {t | (t : EReal) < ⊤} = univ := by
    refine eq_univ_of_forall fun x => (lt_or_ge (W.time x) L).imp id fun hx => ?_
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hL.trans_le hx)
    exact mem_iUnion.2 ⟨k, (W.endAt k).map.map_source hp, EReal.coe_lt_top _⟩
  have h3 (y : M) (hy : W.time y < L) :
      F.gaugeTransform g (z n).2 y = F.gaugeTransform g A y :=
    gaugeTransform_apply_congr g (hAz y (hy.le.trans hn)).symm
  have h4 := h1 (z n).2 z'.2 (fun _ => ⊤) (hA n) h.isField.1 (fun _ => le_top)
    (fun k => ⟨fun t y i ht _ => hs k t y (haR.trans_lt ht) i, ?_⟩)
    (fun k => ⟨fun t y i ht _ => hB k t y (haR.trans_lt ht) i, ?_⟩)
    ⟨_, rfl, g, fun y hy => ⟨hg.1.isSmoothAt y, hg.2 y, ?_⟩, fun p hp => ?_⟩
  · obtain ⟨_, rfl, w, hw, hwp⟩ := h2 ▸ h4
    refine ⟨w, ⟨MetricBundle.isSmooth_iff.2 fun y => (hw y trivial).1, fun y => (hw y trivial).2.1⟩,
      ⟨ρ, fun y => (hw y trivial).2.2⟩, fun p hp => ?_, fun y _ => ?_⟩
    · exact (Measure.restrict_univ (μ := T.volume) ▸ hwp p hp).trans hρδ.le
    · exact (enorm_le_coe.2 (hw y trivial).2.2).trans hρδ.le
  · exact ((lintegral_mono_set fun x hx => haR₁.trans_lt hx.2.1).trans hE).trans
      (by simpa using hee'.le)
  · exact (lintegral_mono_set fun x hx => hx.2.1).trans haB
  · rw [h3 y hy]
    exact enorm_le_coe.1 (hgA.enorm_le y (notMem_empty y))
  · refine (eLpNorm_congr_ae ((ae_restrict_iff' (measurableSet_lt
      W.isEndSystem.contMDiff.continuous.measurable measurable_const)).2 (.of_forall fun y hy =>
        congrArg (· - z'.2 y) (h3 y hy)))).trans_le ?_
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hgA.eLpNorm_le p hp)

omit [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **Broken limits.**  Solutions which converge up to quiet times break into trajectories after
them. -/
theorem IsLimitBefore.exists_isBrokenLimit {P : Problem F.theory Λ Φ} {l : Ultrafilter ι}
    {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    {x u : ∀ k, (N k).CriticalClass} {m : ℕ} (h : W.IsLimitBefore P l z t z' u m)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) (ht : Tendsto t l atTop)
    (hA : ∀ n, F.IsConnection (z n).2) (hx : ∀ n, (z n).2 ∈ W.withLimits x) {R : ℝ}
    (hs : ∀ n k, (W.toEnd k).IsSolutionAfter (z n).2 R)
    (hB : ∀ k, (W.toEnd k).IsSolutionAfter z'.2 R)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ q, W.IsBrokenLimit P l z x z' u m q := by
  have := Fintype.ofFinite κ
  have hut (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ k,
      (N k).IsNear δ ((W.toEnd k).slice (z n).2 (ε k * t n)) (u k) := by
    obtain ⟨S, hS⟩ := h.exists_isNear hδ
    filter_upwards [hS, ht.eventually_ge_atTop S] with n hn h1 k
    have h2 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact hn k _ (h1.trans_eq h2.symm) h2.le
  obtain ⟨q, hbr, hch⟩ := W.exists_forall_isBrokenAfter hN hA (.of_forall hx) (.of_forall hs) hE ht
    hq hut h.tendsto_charge
  refine ⟨q, ⟨t, ht, h, hbr⟩, hch, fun {δ} hm hu hq0 hδ => ?_⟩
  subst hm hu hq0
  -- no energy is lost
  have hi (n : ι) : Integrable (F.chargeDensity (z n).2) T.volume :=
    integrable_chargeDensity hN (hA n) (hx n) fun k => ⟨R, hs n k⟩
  have h1 : Tendsto (fun n => ∫⁻ x in {x | t n < W.time x}, F.endDensity W.time (z n).2 x
      ∂T.volume) l (𝓝 0) := by
    have h2 := ((hch.const_mul (Real.pi ^ 2)).sub (h.tendsto_charge.const_mul (Real.pi ^ 2))).sub
      (W.tendsto_charge_sub_lintegral hA hx hs hi ht hut)
    simp only [sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply, finsum_zero,
      add_zero] at h2
    refine (ENNReal.tendsto_toReal_iff (fun n => ((setLIntegral_le_lintegral _ _).trans_lt
      (lintegral_endDensity_lt_top (hA n) (hx n) fun k => ⟨R, hs n k⟩)).ne)
        ENNReal.zero_ne_top).1 ?_
    rw [ENNReal.toReal_zero]
    refine h2.congr fun n => ?_
    rw [mul_inv_cancel_left₀ (by positivity), sub_sub_cancel]
  refine h.exists_isClose_of_quiet hN hc ht hA (.of_forall hs) hB (fun δ hδ => ?_) hδ
  obtain ⟨S, hS⟩ := hq (δ / 2) (half_pos hδ)
  refine ⟨S, ?_⟩
  filter_upwards [hS 1, h1.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hδ))] with n h2 h3
  have h4 : {x | S < W.time x} ⊆ {x | S < W.time x ∧ W.time x < t n + 1} ∪ {x | t n < W.time x} :=
    fun x hx => (lt_or_ge (W.time x) (t n + 1)).imp (fun h => ⟨hx, h⟩) fun h =>
      (lt_add_one (t n)).trans_le h
  refine (lintegral_mono_set h4).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add h2 h3).trans_eq ?_))
  rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

end QuaternionBundle.Ends

variable [FiniteDimensional ℝ Λ] {P : Family F Λ} {x : ∀ k, (N k).CriticalClass} {ν : ℕ}

/-- **Sequences of solutions for parameters which tend to `l₀`** have broken limits without bubbles
if their dimensions `d i` are small.  In the end these are the sums of the dimension `d'` of the
limit and of what is lost on the ends.  Nothing is assumed about the other solutions. -/
theorem Family.HasInnerLimits.exists_isBrokenLimit {l₀ : Λ} (hL : P.HasInnerLimits W {l₀} ν)
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).IsMorse) {ι : Type} {l : Ultrafilter ι}
    {z : ι → Λ × (M → FormSpace)} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀)) {d : ι → ℤ}
    (hd : ∀ i, d i < ν) (hz : ∀ i, z i ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x (d i))) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) :
    ∃ (B : M → FormSpace) (u : ∀ k, (N k).CriticalClass) (q : κ → ℝ)
      (c : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℝ) (e : κ → ℕ) (d' : ℤ),
      W.IsBrokenLimit (P.problem fun _ _ => ()) l z x (l₀, B) u 0 q ∧ (∀ k, (N k).IsGrading (c k)) ∧
      (∀ k, (N k).cylinder.HasIndices (N k).perturbation fun z => c k (z (.inl 0)) (z (.inr 0))) ∧
      (∀ k, 4 * q k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = e k) ∧
        (P.problem fun _ _ => ()).HasDimension (l₀, B) d' ∧
          ∀ᶠ i in l, d i = d' + ∑ᶠ k, (e k : ℤ) := by
  have (k : κ) := (hN k).connectedSpace
  have hN' (k : κ) := (hN k).isRegular
  have := Fintype.ofFinite κ
  have hP' := hP.isAdapted
  have hC := F.theory.isCondition_of_subsingleton fun (_ : Λ) _ => ()
  have hA (i : ι) : F.IsConnection (z i).2 := (hz i).1.isField.1
  have he (i : ι) : (P.problem fun _ _ => ()).equation (z i) = 0 := (hz i).1.equation_eq_zero
  have hx (i : ι) : (z i).2 ∈ W.withLimits x := (hz i).2.1
  -- the dimensions are given by the charges
  obtain ⟨c₀, c, h₀, hc, hadd, hadd₀⟩ := W.exists_hasIndices hN' hP'
    (Q := fun k => (N k).perturbation) fun k => ⟨0, fun i A _ t y _ => by
      rcases i with i | i <;> exact one_smul ℝ _⟩
  have hg (k : κ) := (hN k).isGrading (hc k) (hadd k)
  have hdim {z : Λ × (M → FormSpace)} {x} (hA : F.theory.IsField z.2)
      (he : (P.problem fun _ _ => ()).equation z = 0) (hx : z.2 ∈ W.withLimits x) :
      ∃ d : ℤ, (P.problem fun _ _ => ()).HasDimension z d ∧
        (d : ℝ) = 4 * F.charge z.2 + c₀ x + finrank ℝ Λ := by
    obtain ⟨d, hd, h1⟩ := h₀.exists_hasDimension hN' hP' hC (hP.isStraight z.1) hA he hx
    refine ⟨d, hd, h1.trans ?_⟩
    rw [finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero]
  have hq (i : ι) : F.charge (z i).2 = (d i - (c₀ x + finrank ℝ Λ)) / 4 := by
    obtain ⟨d', hd', h1⟩ := hdim (hz i).1.isField (he i) (hx i)
    rw [QuaternionBundle.Ends.hasDimension_eq (hz i).2.2 hd', h1]
    ring
  have hd' (i : ι) : (d i : ℝ) + 1 ≤ ν := by exact_mod_cast hd i
  obtain ⟨R, hR⟩ := hP'.exists_forall_isSolutionAfter fun (_ : Λ) _ => ()
  have hs (i : ι) (k : κ) : (W.toEnd k).IsSolutionAfter (z i).2 R := hR _ (hA i) (he i) k
  have hE : ∃ C' : ℝ≥0, ∀ᶠ i in l, ∫⁻ x, F.endDensity W.time (z i).2 x ∂T.volume ≤ C' := by
    obtain ⟨R', -, -, hR'⟩ := hP'.exists_isSliceTermAfter
    obtain ⟨b, hb⟩ := P.exists_norm_term_le l₀
    obtain ⟨C', hC'⟩ := W.exists_lintegral_endDensity_le hN' P.isSmoothFamily_metric
      P.isCompact_core (fun l x hx => P.metric_eq_one l hx) l₀ R' b
        ((ν - (c₀ x + finrank ℝ Λ)) / 4)
    refine ⟨C', ?_⟩
    filter_upwards [hl.eventually hC', hl.eventually hb] with i h1 h2
    exact h1 _ (z i).2 x (hR' (z i).1) (hA i) (h2 _ (hA i)) (he i) (hx i) (by
      rw [hq]
      linarith [hd' i])
  -- the classes before quiet times
  obtain ⟨t, ht, -, hqt⟩ := W.exists_quiet hρ hA (hE.imp fun C' hC' => hC'.mono fun n hn =>
    (setLIntegral_le_lintegral _ _).trans hn)
  have h0 (r : ℝ) : ∀ᶠ i in l, ∀ x, W.time x < t i + r →
      (P.problem fun _ _ => ()).equation (z i) x = 0 :=
    .of_forall fun i x _ => congrFun (he i) x
  obtain ⟨u, q, hu⟩ := hP'.exists_isNearUntil hN' hl hA h0 ⟨ht, hE.imp fun C' hC' =>
    hC'.mono fun n hn => (setLIntegral_le_lintegral _ _).trans hn, fun hδ => hqt _ hδ⟩
  -- the dimension of what is lost
  have hlost {q' : κ → ℝ} {e : κ → ℕ}
      (h : ∀ k, 4 * q' k + (if 0 < ε k then c k (u k) (x k) else c k (x k) (u k)) = e k) :
      4 * ∑ᶠ k, q' k + c₀ x = c₀ u + ∑ k, (e k : ℝ) := by
    rw [← Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.mul_sum, hadd₀ u x,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    ring
  obtain ⟨q', hbr, hch⟩ := W.exists_forall_isBrokenAfter hN' hA (.of_forall hx) (.of_forall hs) hE
    ht hqt (fun δ hδ => by
      obtain ⟨S, hS⟩ := hu.exists_isNear hδ
      filter_upwards [hS, ht.eventually_ge_atTop S] with n hn h1 k
      have h2 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact hn k _ (h1.trans_eq h2.symm) h2.le) hu.tendsto_charge
  choose e he' using fun k => (hbr k).exists_nat (hg k)
  have h1 := le_of_tendsto hch (.of_forall fun i => show F.charge (z i).2 ≤
    (ν - 1 - (c₀ x + finrank ℝ Λ)) / 4 by rw [hq]; linarith [hd' i])
  have h2 : (0 : ℝ) ≤ ∑ k, (e k : ℝ) := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  obtain ⟨B, hB⟩ := (hL l rfl hl hA h0 hu h₀).resolve_right (not_le.2 (by linarith [hlost he']))
  -- the limit
  obtain ⟨q₁, h2⟩ := hB.exists_isBrokenLimit hN' inferInstance ht hA hx hs
    (hR _ hB.isField.1 hB.equation_eq_zero) hE hqt
  obtain ⟨t₁, -, -, hbr₁⟩ := h2.exists_isLimitBefore
  choose e₁ he₁ using fun k => (hbr₁ k).exists_nat (hg k)
  obtain ⟨d₁, hd₁, h3⟩ := hdim hB.isField hB.equation_eq_zero hB.mem_withLimits
  refine ⟨B, u, q₁, c, e₁, d₁, h2, hg, hc, he₁, hd₁, ?_⟩
  have h4 : Tendsto (fun i => (d i : ℝ)) l (𝓝 ((d₁ + ∑ᶠ k, (e₁ k : ℤ) : ℤ) : ℝ)) := by
    refine (((h2.tendsto_charge.const_mul 4).add_const (c₀ x)).add_const
      (finrank ℝ Λ : ℝ)).congr' (.of_forall fun i => ?_) |>.trans (le_of_eq ?_)
    · rw [hq]
      ring
    · rw [finsum_eq_sum_of_fintype (fun k => (e₁ k : ℤ))]
      push_cast
      rw [h3]
      congr 1
      linarith [hlost he₁]
  filter_upwards [h4.eventually (Metric.ball_mem_nhds _ one_pos)] with i hi
  have h5 : |d i - (d₁ + ∑ᶠ k, (e₁ k : ℤ))| < 1 := by
    exact_mod_cast (Real.dist_eq _ _).symm.trans_lt hi
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h5)

end FurtherProofs.Orbifold
