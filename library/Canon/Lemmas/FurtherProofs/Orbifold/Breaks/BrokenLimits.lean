/-
Sequences of solutions on a four-orbifold with ends have broken limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.BrokenEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EnergyBound
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TailEnergy

/-!
# Broken limits exist

Solutions of the equations of an adapted family have the same limits and bounded charge, and their
parameters converge.  Then they converge to a solution, up to bubbles, and on the ends they break
into trajectories.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_charge_sub_lintegral`: the energy beyond
  times at which the slices converge.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_isBrokenAfter`: the trajectories.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isBrokenLimit`: the broken limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {x u : ∀ k, (N k).CriticalClass} {ι : Type*} {ν : ℕ}

omit [SigmaCompactSpace M] in
/-- The energy beyond times at which the slices are near the classes `u`. -/
theorem QuaternionBundle.Ends.tendsto_charge_sub_lintegral [Fintype κ] {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} {R : ℝ} (hA : ∀ n, F.IsConnection (A n))
    (hx : ∀ n, A n ∈ W.withLimits x) (hs : ∀ n k, (W.toEnd k).IsSolutionAfter (A n) R)
    (hi : ∀ n, Integrable (F.chargeDensity (A n)) T.volume) (ht : Tendsto t l atTop)
    (hu : ∀ δ > 0, ∀ᶠ n in l, ∀ k, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) (u k)) :
    Tendsto (fun n => Real.pi ^ 2 * F.charge (A n) -
      ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume -
        (∫⁻ x in {x | t n < W.time x}, F.endDensity W.time (A n) x ∂T.volume).toReal) l
      (𝓝 (∑ k, ε k * ((N k).value (x k) - (N k).value (u k)))) := by
  have h1 : Tendsto (fun n => ∑ k, ε k * ((N k).value (x k) -
      (N k).term.function ((W.toEnd k).slice (A n) (ε k * t n)))) l
        (𝓝 (∑ k, ε k * ((N k).value (x k) - (N k).value (u k)))) := by
    refine tendsto_finsetSum _ fun k _ => ((SliceDatum.tendsto_function ?_ fun δ hδ =>
      (hu δ hδ).mono fun n hn => hn k).const_sub _).const_mul _
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    have h1 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact (W.toEnd k).isConnection_slice (hA n) (h1.symm ▸ hn)
  refine h1.congr' ?_
  filter_upwards [ht.eventually_gt_atTop (max R 0)] with n hn
  obtain ⟨hR, h0⟩ := max_lt_iff.1 hn
  rw [← W.limitEnergy_sub (hA n) (hx n) (hs n) hR h0 (hi n), limitEnergy, energy]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ} [Finite κ] {l : Ultrafilter ι}
  {z : ι → Λ × (M → FormSpace)} {t ρ : ι → ℝ} {l₀ : Λ} {b : ℝ≥0} {C : Λ → (M → FormSpace) → Φ}

omit [SigmaCompactSpace M] [T2Space M] in
/-- Solutions which lose no energy on the ends are near their limits there. -/
private theorem QuaternionBundle.Ends.exists_forall_isNearAfter (hN : ∀ k, (N k).term.IsRegular)
    {A : ι → M → FormSpace} {R : ℝ} (hA : ∀ n, F.IsConnection (A n))
    (hx : ∀ n, A n ∈ W.withLimits x) (hs : ∀ n k, (W.toEnd k).IsSolutionAfter (A n) R)
    (hq : ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ n in l, ∀ k, W.IsNearAfter (A n) k (x k) δ R := by
  have key (k : κ) : ∃ R, ∀ᶠ n in l, W.IsNearAfter (A n) k (x k) δ R := by
    obtain ⟨η, hη, h⟩ := W.exists_isNearAfter_of_lintegral_le (hN k) hδ
    obtain ⟨S, hS⟩ := hq η hη
    refine ⟨max (max S R) 1 + 1, hS.mono fun n hn => h (A n) (x k) _ (hA n)
      (one_pos.trans_le (le_max_right _ _)) (fun t y ht => hs n k t y ?_)
        ((lintegral_mono_set fun y hy => ?_).trans hn) fun δ hδ => ?_⟩
    · exact (le_max_right S R).trans_lt ((le_max_left _ _).trans_lt ht)
    · exact (le_max_left S R).trans_lt ((le_max_left _ _).trans_lt hy)
    · exact (W.exists_isNearAfter (hA n) (hx n) (fun k => ⟨R, hs n k⟩) hδ).imp fun R hR => hR k
  choose R' hR' using key
  obtain ⟨S, hS⟩ := (finite_range R').bddAbove
  exact ⟨S, (eventually_all.2 hR').mono fun n hn k t ht => hn k t ((hS ⟨k, rfl⟩).trans ht)⟩

omit [SigmaCompactSpace M] in
/-- **Solutions break into trajectories** after quiet times at which they are near critical points.
Their charges before these times and those of the trajectories add up. -/
theorem QuaternionBundle.Ends.exists_forall_isBrokenAfter (hN : ∀ k, (N k).term.IsRegular)
    {A : ι → M → FormSpace} {R : ℝ} (hA : ∀ n, F.IsConnection (A n))
    (hx : ∀ᶠ n in l, A n ∈ W.withLimits x)
    (hs : ∀ᶠ n in l, ∀ k, (W.toEnd k).IsSolutionAfter (A n) R)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (A n) x ∂T.volume ≤ C)
    (ht : Tendsto t l atTop)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal δ)
    (hu : ∀ δ > 0, ∀ᶠ n in l, ∀ k, (N k).IsNear δ ((W.toEnd k).slice (A n) (ε k * t n)) (u k))
    {c : ℝ} (hc : Tendsto (fun n => (Real.pi ^ 2)⁻¹ *
      ∫ x in {x | W.time x ≤ t n}, F.chargeDensity (A n) x ∂T.volume) l (𝓝 c)) :
    ∃ q : κ → ℝ, (∀ k, W.IsBrokenAfter l A t k (u k) (x k) (q k)) ∧
      Tendsto (fun n => F.charge (A n)) l (𝓝 (c + ∑ᶠ k, q k)) := by
  have := Fintype.ofFinite κ
  have hi : ∀ᶠ n in l, Integrable (F.chargeDensity (A n)) T.volume := (hx.and hs).mono fun n hn =>
    QuaternionBundle.Ends.integrable_chargeDensity hN (hA n) hn.1 fun k => ⟨R, hn.2 k⟩
  have hend (k : κ) := W.exists_isBrokenAfter (hN k) hA ht ⟨R, hs.mono fun n hn => hn k⟩
    (hE.imp fun C hC => hC.mono fun n hn => (setLIntegral_le_lintegral _ _).trans hn)
    (W.tendsto_lintegral_of_quiet ht hq) (fun δ hδ => (hu δ hδ).mono fun n hn => hn k) (s' := x k)
    ((hx.and hs).mono fun n hn δ hδ => (W.exists_isNearAfter (hA n) hn.1 (fun k => ⟨R, hn.2 k⟩)
      hδ).imp fun S hS => hS k)
    (hi.mono fun n hn => ((W.endAt k).isIdentification.toIsIdentification.integrableOn_comp
      hn).mono_set fun p hp => ((W.endAt k).mem_source_map p).2 hp)
  choose q hq hqc _ using hend
  refine ⟨q, hq, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  refine (hc.add (tendsto_finsetSum _ fun k _ => hqc k)).congr' ?_
  filter_upwards [hi, ht.eventually_ge_atTop 0] with n hi hn
  rw [← Finset.mul_sum, ← mul_add]
  exact congrArg _ (W.isEndSystem.integral_eq_add hi hn).symm

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Λ] in
/-- Limits of solutions which lose no energy on the ends. -/
private theorem Family.IsAdapted.exists_isLimitBefore_of_quiet
    (hM : (∀ x, F.IsCalmAt l (fun n => (z n).2) x) ∨
      HasIndexStep ν I M ∧ ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsAdapted W) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hz : ∀ n, F.theory.IsField (z n).2) {D : Set M} (hD : IsCompact D)
    (h0 : ∀ n, ∀ x ∉ D, (P.problem C).equation (z n) x = 0)
    (hD0 : T.IsSmallOn b D l fun n => (P.problem C).equation (z n))
    (hx : ∀ n, (z n).2 ∈ W.withLimits x) {R : ℝ} (hs : ∀ n k, (W.toEnd k).IsSolutionAfter (z n).2 R)
    (hi : ∀ n, Integrable (F.chargeDensity (z n).2) T.volume)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (ht : Tendsto t l atTop)
    (hqt : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ)
    (hq : Tendsto (fun n => ∫⁻ x in {x | t n < W.time x}, F.endDensity W.time (z n).2 x ∂T.volume) l
      (𝓝 0)) :
    ∃ B m, ν ∣ m ∧ W.IsLimitBefore (P.problem C) l z t (l₀, B) x m ∧ (m = 0 → ∀ δ > 0,
      ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z n).2) B δ) := by
  have := Fintype.ofFinite κ
  have hc (n : ι) : F.IsConnection (z n).2 := (hz n).1
  have hfar (δ : ℝ) (hδ : 0 < δ) : ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ := by
    obtain ⟨S, hS⟩ := hqt (δ / 2) (half_pos hδ)
    refine ⟨S, ?_⟩
    filter_upwards [hS 1, hq.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hδ))] with n h1 h2
    have h3 : {x | S < W.time x} ⊆
        {x | S < W.time x ∧ W.time x < t n + 1} ∪ {x | t n < W.time x} := fun x hx =>
      (lt_or_ge (W.time x) (t n + 1)).imp (fun h => ⟨hx, h⟩) fun h => (lt_add_one (t n)).trans_le h
    refine (lintegral_mono_set h3).trans
      ((lintegral_union_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_))
    rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
  have hnear {δ : ℝ} (hδ : 0 < δ) := W.exists_forall_isNearAfter hN hc hx hs hfar hδ
  obtain ⟨B, m, hνm, hB, hBe, hBu, hBi, hBc, hBm⟩ :=
    Family.IsAdapted.exists_limit hM hP hW hN hl hc hD h0 hD0 hx hE hfar
  refine ⟨B, m, hνm, {
    tendsto_fst := hl
    isField := hB
    equation_eq_zero := hBe
    mem_withLimits := hBu
    integrable := hBi
    tendsto_charge := ?_
    exists_isNear := fun {δ} hδ => (hnear hδ).imp fun S hS => hS.mono fun n hn k r hr _ => hn k r hr
    exists_isClose := fun {δ} hm hδ => (hBm hm δ hδ).mono fun n hn =>
      ⟨_, hz n, fun _ _ => rfl, hn⟩ },
      hBm⟩
  have h1 := W.tendsto_charge_sub_lintegral hc hx hs hi ht (u := x) fun δ hδ => by
    obtain ⟨S, hS⟩ := hnear hδ
    filter_upwards [hS, ht.eventually_ge_atTop S] with n hn h1 k
    exact hn k _ (by rwa [← mul_assoc, W.sign_mul_self, one_mul])
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at h1
  have h2 := ((hBc.const_mul (Real.pi ^ 2)).sub (h1.add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq))).const_mul (Real.pi ^ 2)⁻¹
  rw [ENNReal.toReal_zero, add_zero, sub_zero, inv_mul_cancel_left₀ (by positivity)] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, sub_add_cancel, sub_sub_cancel]

omit [FiniteDimensional ℝ Λ] in
/-- **Broken limits of near solutions exist**: on `D` it is enough that the left sides of the
equations are small.  If the energy does not concentrate, then nothing is supposed about the strata
and `ν` is any number, for example zero. -/
theorem Family.IsAdapted.exists_isBrokenLimit_of_isSmallOn
    (hM : (∀ x, F.IsCalmAt l (fun n => (z n).2) x) ∨
      HasIndexStep ν I M ∧ ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsAdapted W) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hρ : Tendsto ρ l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.theory.IsField (z n).2) {D : Set M}
    (hD : IsCompact D) (h0 : ∀ n, ∀ x ∉ D, (P.problem C).equation (z n) x = 0)
    (hD0 : T.IsSmallOn b D l fun n => (P.problem C).equation (z n))
    (hx : ∀ n, (z n).2 ∈ W.withLimits x) (hq : ∃ q, ∀ n, F.charge (z n).2 ≤ q) :
    ∃ B u m q, ν ∣ m ∧ W.IsBrokenLimit (P.problem C) l z x (l₀, B) u m q := by
  have := Fintype.ofFinite κ
  have hc (n : ι) : F.IsConnection (z n).2 := (hz n).1
  obtain ⟨R, hR⟩ := hP.exists_forall_isSolutionAfter_of_notMem C hD
  have hs (n : ι) (k : κ) : (W.toEnd k).IsSolutionAfter (z n).2 R := hR (z n) (hc n) (h0 n) k
  have hi (n : ι) : Integrable (F.chargeDensity (z n).2) T.volume :=
    QuaternionBundle.Ends.integrable_chargeDensity hN (hc n) (hx n) fun k => ⟨R, hs n k⟩
  have hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (z n).2 x ∂T.volume ≤ C := by
    obtain ⟨q, hq⟩ := hq
    obtain ⟨b', hb⟩ := P.exists_norm_term_le l₀
    obtain ⟨R', -, -, hR'⟩ := hP.exists_forall_isSliceTermAfter C hD
    obtain ⟨C', hC'⟩ := W.exists_lintegral_endDensity_le hN P.isSmoothFamily_metric
      P.isCompact_core (fun l x hx => P.metric_eq_one l hx) l₀ R' (b' + b) q
    refine ⟨C', ?_⟩
    filter_upwards [hl.eventually hC', hl.eventually hb, hD0.norm_le] with n h1 h2 h3
    refine h1 _ (z n).2 x (hR' (z n) (h0 n)) (hc n) (fun y => ?_)
      (funext fun y => (add_sub_assoc _ _ _).symm.trans (sub_self _)) (hx n) (hq n)
    refine (norm_sub_le _ _).trans (add_le_add (h2 _ (hc n) y) ?_)
    by_cases hy : y ∈ D
    · exact h3 y hy
    · simp [h0 n y hy]
  obtain ⟨t, ht, -, hqt⟩ := W.exists_quiet hρ hc (hE.imp fun C hC => hC.mono fun n hn =>
    (setLIntegral_le_lintegral _ _).trans hn)
  -- the limit before the times `t n`
  have hlim : ∃ u B m, ν ∣ m ∧ W.IsLimitBefore (P.problem C) l z t (l₀, B) u m ∧
      (Tendsto (fun n => ∫⁻ x in {x | t n < W.time x}, F.endDensity W.time (z n).2 x ∂T.volume) l
        (𝓝 0) → m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
          T.IsClose ∅ (F.gaugeTransform g (z n).2) B δ) := by
    by_cases hquiet : Tendsto (fun n => ∫⁻ x in {x | t n < W.time x},
      F.endDensity W.time (z n).2 x ∂T.volume) l (𝓝 0)
    · obtain ⟨B, m, hνm, h, hm⟩ :=
        Family.IsAdapted.exists_isLimitBefore_of_quiet hM hP hW hN hl hz hD h0 hD0 hx hs hi hE ht
          hqt hquiet
      exact ⟨x, B, m, hνm, h, fun _ => hm⟩
    · obtain ⟨u, B, m, hνm, h⟩ := Family.IsAdapted.exists_isLimitBefore_of_isSmallOn hM hP hW hN hl
        ht hc hD (fun r => .of_forall fun n x hx _ => h0 n x hx) hD0
        (hE.imp fun C hC => hC.mono fun n hn => (setLIntegral_le_lintegral _ _).trans hn) hqt
      exact ⟨u, B, m, hνm, h, fun h => absurd h hquiet⟩
  obtain ⟨u, B, m, hνm, hB, hBm⟩ := hlim
  -- the trajectories on the ends
  have hut (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ k,
      (N k).IsNear δ ((W.toEnd k).slice (z n).2 (ε k * t n)) (u k) := by
    obtain ⟨S, hS⟩ := hB.exists_isNear hδ
    filter_upwards [hS, ht.eventually_ge_atTop S] with n hn h1 k
    have h2 : ε k * (ε k * t n) = t n := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact hn k _ (h1.trans_eq h2.symm) h2.le
  obtain ⟨q, hq, hch⟩ := W.exists_forall_isBrokenAfter hN hc (.of_forall hx) (.of_forall hs) hE ht
    hqt hut hB.tendsto_charge
  refine ⟨B, u, m, q, hνm, ⟨t, ht, hB, hq⟩, hch, fun {δ} hm hu hq0 hδ => hBm ?_ hm δ hδ⟩
  subst hm hu hq0
  have h1 := W.tendsto_charge_sub_lintegral hc hx hs hi ht hut
  have h2 := ((hch.const_mul (Real.pi ^ 2)).sub
    (hB.tendsto_charge.const_mul (Real.pi ^ 2))).sub h1
  simp only [sub_self, mul_zero, Finset.sum_const_zero, Pi.zero_apply, finsum_zero, add_zero] at h2
  refine (ENNReal.tendsto_toReal_iff (fun n => ((setLIntegral_le_lintegral _ _).trans_lt
    (QuaternionBundle.Ends.lintegral_endDensity_lt_top (hc n) (hx n) fun k => ⟨R, hs n k⟩)).ne)
      ENNReal.zero_ne_top).1 ?_
  rw [ENNReal.toReal_zero]
  refine h2.congr fun n => ?_
  rw [mul_inv_cancel_left₀ (by positivity), sub_sub_cancel]

omit [FiniteDimensional ℝ Λ] in
/-- **Broken limits exist.** -/
theorem Family.IsAdapted.exists_isBrokenLimit (hM : HasIndexStep ν I M) (hP : P.IsAdapted W)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hρ : Tendsto ρ l atTop)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.theory.IsField (z n).2)
    (h0 : ∀ n, (P.problem C).equation (z n) = 0) (hx : ∀ n, (z n).2 ∈ W.withLimits x)
    (hq : ∃ q, ∀ n, F.charge (z n).2 ≤ q) :
    ∃ B u m q, ν ∣ m ∧ W.IsBrokenLimit (P.problem C) l z x (l₀, B) u m q :=
  exists_isBrokenLimit_of_isSmallOn (.inr ⟨hM, hW⟩) hP (fun U hU => hW U (isClopenOnStrata hU)) hN
    hρ hl hz isCompact_empty (fun n y _ => congrFun (h0 n) y)
    (MetricFrame.isSmallOn_of_forall (fun _ _ => .of_forall fun _ _ h => h.elim) one_pos) hx hq

end FurtherProofs.Orbifold
