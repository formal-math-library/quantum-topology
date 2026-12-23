/-
Belt tubes of boxes in an upper cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Cuts
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.UpperLevel

/-!
# Belt tubes

Boxes at all zeros of index two whose sides cross a cut below these zeros, no two points of the
sides on one orbit, are, read with the two planes exchanged and the flow reversed, boxes whose sides
cross any cut above these zeros and below the others.  Their crossings there are the belt tubes.

## Main definitions

* `HandleCalculus.Trisect.beltTube φ v c`: the belt tube of a box in the level of `v`.
* `HandleCalculus.Trisect.HasCrossedBoxes`: the boxes and the two cuts.

## Main results

* `HandleCalculus.Trisect.exists_flow_core`: orbits into a centre pass the first unit circle;
* `HandleCalculus.Trisect.HasCrossedBoxes.isTubeSystem_beltTube`: belt tubes are tubes;
* `HandleCalculus.Trisect.HasCrossedBoxes.exists_flow_beltTube`: off the core the belt tube and
  the side of the box exchange the two angles.
-/

noncomputable section

open Set Filter Function Real Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- A box read in the exchanged planes. -/
def beltBox (c : ℂ × ℂ → M) (q : ℂ × ℂ) : M := c (q.2, q.1)

/-- The tube of the exchanged box in the level of `v`, for the reversed flow. -/
def beltTube (φ : ℝ → M → M) (v : M → ℝ) (c : ℂ × ℂ → M) : ℝ × ℂ → M :=
  sideTube (fun t => φ (-t)) (fun x => -v x) (beltBox c)

variable [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A box with the planes exchanged is a box of the reversed flow. -/
theorem isFlowBox_beltBox {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) :
    IsFlowBox (fun t => φ (-t)) (beltBox c) where
  isLocalDiffeomorphAt q hq :=
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4)
      (P := M) (g := c) (hg := hc.isLocalDiffeomorphAt _ ⟨hq.2, hq.1⟩)
  injOn q hq q' hq' e := by
    have h := hc.injOn (x₁ := (q.2, q.1)) (x₂ := (q'.2, q'.1)) ⟨hq.2, hq.1⟩ ⟨hq'.2, hq'.1⟩ e
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  flow_eq q hq t ht := by
    have e : boxFlow (-t) ((q.2, q.1) : ℂ × ℂ) = ((boxFlow t q).2, (boxFlow t q).1) := by simp
    show φ (-t) (c (q.2, q.1)) = c ((boxFlow t q).2, (boxFlow t q).1)
    rw [hc.flow_eq _ ⟨hq.2, hq.1⟩ (-t) (e ▸ ⟨ht.2, ht.1⟩), e]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A point off the axes of a box is on the orbit of a point of its side. -/
theorem exists_flow_side {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) {x : ℂ} (hx : x ≠ 0)
    (hx2 : ‖x‖ < 2) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∃ t, φ t (c (x, y)) = c (‖x‖⁻¹ • x, ‖x‖ • y) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : boxFlow (log ‖x‖) ((x, y) : ℂ × ℂ) = (‖x‖⁻¹ • x, ‖x‖ • y) := by
    simp [exp_neg, exp_log hn]
  refine ⟨log ‖x‖, ?_⟩
  rw [hc.flow_eq _ ⟨hx2, hy.trans_lt one_lt_two⟩ _ ?_, e]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    norm_num
  · rw [norm_smul, norm_norm]
    nlinarith [norm_nonneg y]

variable [T2Space M]

/-- An orbit into the centre of a box, other than the centre, passes the first unit circle. -/
theorem exists_flow_core (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x =>
      (⟨x, X x⟩ : TangentBundle (𝓡 4) M)) (hφ : IsFlowOf φ X) {c : ℂ × ℂ → M}
    (hc : IsFlowBox φ c) (hc0 : X (c 0) = 0) {x : M} (hne : x ≠ c 0)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (c 0))) :
    ∃ t u, ‖u‖ = 1 ∧ φ t x = c (u, 0) := by
  obtain ⟨t, u, hu, e⟩ := hc.exists_flow_eq_fst hφ hlim
  have hu0 : u ≠ 0 := by
    rintro rfl
    refine hne ?_
    rw [← hφ.neg_apply t x, e, show ((0, 0) : ℂ × ℂ) = 0 from rfl,
      hφ.eq_self_of_field_eq_zero hX hc0]
  obtain ⟨s, hs⟩ := exists_flow_side hc hu0 hu (y := 0) (by simp)
  refine ⟨s + t, ‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
  · rw [hφ.map_add, e, hs, smul_zero]

/-- Boxes at the zeros of index two whose sides cross the cut `b` below them, each orbit once, and
a cut `v` above them and below the zeros of higher index. -/
structure HasCrossedBoxes {m : ℕ} (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M)
    (b v : M → ℝ) (c : Fin m → ℂ × ℂ → M) : Prop extends IsConvergentFlow X φ where
  /-- The lower cut is crossed upwards. -/
  cut_low : IsFlowCut X b
  /-- The upper cut is crossed upwards. -/
  cut_high : IsFlowCut X v
  /-- The zeros below the lower cut are those of index at most one. -/
  low_neg_iff : ∀ p i, IsLinearZero X p i → (b p < 0 ↔ i ≤ 1)
  /-- The zeros below the upper cut are those of index at most two. -/
  high_neg_iff : ∀ p i, IsLinearZero X p i → (v p < 0 ↔ i ≤ 2)
  /-- The boxes are boxes of the flow. -/
  isFlowBox : ∀ i, IsFlowBox φ (c i)
  /-- Their centres are the zeros of index two. -/
  zero_iff : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p
  /-- Their sides cross the lower cut. -/
  crossed : ∀ i, IsCrossedSide φ b (c i)
  /-- No two points of the sides lie on one orbit. -/
  once : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
    ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q'

namespace HasCrossedBoxes

variable {m : ℕ} {b v : M → ℝ} {c : Fin m → ℂ × ℂ → M} (h : HasCrossedBoxes X φ b v c)
include h

omit [T2Space M] in
/-- The centres are zeros of index two, above the lower cut. -/
theorem center (i : Fin m) : IsLinearZero X (c i 0) 2 ∧ 0 < b (c i 0) ∧ v (c i 0) < 0 := by
  have hz := (h.zero_iff _).2 ⟨i, rfl⟩
  exact ⟨hz, (h.cut_low.ne_zero_of_field_eq_zero hz.field_eq_zero).lt_or_gt.resolve_left
    fun hlt => absurd ((h.low_neg_iff _ 2 hz).1 hlt) (by norm_num),
    (h.high_neg_iff _ 2 hz).2 le_rfl⟩

omit [T2Space M] in
/-- An orbit which comes from a zero of index two does not cross the lower cut. -/
theorem notMem_crossed {x : M} {i : Fin m}
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (c i 0))) :
    x ∉ IsFlowCut.crossed φ b := by
  obtain ⟨p, hp, hpl⟩ := h.exists_tendsto_atTop x
  exact fun hx => ((h.cut_low.mem_crossed_iff h.isFlow (h.center i).1.field_eq_zero hp hlim hpl).1
    hx).1.not_gt (h.center i).2.1

/-- An orbit into the centre of a box, other than the centre, crosses the lower cut. -/
theorem mem_crossed_of_tendsto {x : M} {i : Fin m} (hne : x ≠ c i 0)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 (c i 0))) : x ∈ IsFlowCut.crossed φ b := by
  obtain ⟨t, u, hu, e⟩ := exists_flow_core h.contMDiff_field h.isFlow (h.isFlowBox i)
    (h.center i).1.field_eq_zero hne hlim
  rw [← h.isFlow.neg_apply t x, e]
  exact (h.cut_low.crossTime_flow h.isFlow (h.crossed i _ hu (by simp)) _).1

/-- The centres of different boxes differ. -/
theorem center_inj {i j : Fin m} (e : c i 0 = c j 0) : i = j := by
  have hlim : Tendsto (fun t => φ t (c i (1, 0))) atTop (𝓝 (c j 0)) :=
    e ▸ box_tendsto_center (h.isFlowBox i) (x := (1 : ℂ)) (by norm_num)
  have hne : c i (1, 0) ≠ c j 0 := fun e' => one_ne_zero (α := ℂ) <| congrArg Prod.fst <|
    (h.isFlowBox i).injOn (x₁ := ((1, 0) : ℂ × ℂ)) (x₂ := 0)
      ⟨by norm_num, by simp⟩ ⟨by simp, by simp⟩ (e'.trans e.symm)
  obtain ⟨t, u, hu, he⟩ := exists_flow_core h.contMDiff_field h.isFlow (h.isFlowBox j)
    (h.center j).1.field_eq_zero hne hlim
  exact (h.once i j (1, 0) (u, 0) (by simp) (by simp) hu (by simp) t he).1

/-- The sides of the exchanged boxes cross the upper cut. -/
theorem crossed_high {i : Fin m} {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1) :
    beltBox (c i) q ∈ IsFlowCut.crossed φ v := by
  set x := beltBox (c i) q
  obtain ⟨a, ha, hal⟩ := h.exists_tendsto_atBot x
  obtain ⟨p, hp, hpl⟩ := h.exists_tendsto_atTop x
  obtain ⟨k, hk⟩ := h.isLinearZero p hp
  refine (h.cut_high.mem_crossed_iff h.isFlow ha hp hal hpl).2 ?_
  rcases eq_or_ne q.2 0 with h0 | h0
  · have hlim : Tendsto (fun t => φ t x) atBot (𝓝 (c i 0)) := by
      have := (box_tendsto_center (isFlowBox_beltBox (h.isFlowBox i)) (x := q.1)
        (by rw [h1]; norm_num)).comp tendsto_neg_atBot_atTop
      rw [show x = beltBox (c i) (q.1, 0) by rw [← h0]]
      simpa [comp_def, beltBox, Prod.mk_zero_zero] using this
    refine ⟨tendsto_nhds_unique hlim hal ▸ (h.center i).2.2, ?_⟩
    refine (h.cut_high.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
    have hk2 := (h.high_neg_iff p k hk).1 hneg
    rcases hk2.lt_or_eq with hlt | rfl
    · have hbp := (h.low_neg_iff p k hk).2 (by omega)
      obtain ⟨s, hs, hs'⟩ := ((((h.cut_low.contMDiff.continuous.tendsto _).comp hlim).eventually
        (eventually_gt_nhds (h.center i).2.1)).and (eventually_lt_atBot 0)).exists
      obtain ⟨t, ht, ht'⟩ := ((((h.cut_low.contMDiff.continuous.tendsto _).comp hpl).eventually
        (eventually_lt_nhds hbp)).and (eventually_gt_atTop 0)).exists
      exact ht.not_gt (h.cut_low.pos_of_lt h.isFlow hs.le (hs'.trans ht'))
    · obtain ⟨j, rfl⟩ := (h.zero_iff p).1 hk
      refine h.notMem_crossed hlim (h.mem_crossed_of_tendsto (fun e => ?_) hpl)
      have hfix : Tendsto (fun t => φ t x) atBot (𝓝 (c j 0)) := by
        rw [e]
        exact tendsto_const_nhds.congr fun t =>
          (h.isFlow.eq_self_of_field_eq_zero h.contMDiff_field hp t).symm
      obtain rfl := h.center_inj (tendsto_nhds_unique hlim hfix)
      have := (h.isFlowBox i).injOn (x₁ := (q.2, q.1)) (x₂ := 0)
        ⟨by rw [h0]; simp, by rw [h1]; norm_num⟩ ⟨by simp, by simp⟩ e
      have hq := congrArg Prod.snd this
      simp only [Prod.snd_zero] at hq
      simp [hq] at h1
  · obtain ⟨t, ht⟩ := exists_flow_side (h.isFlowBox i) h0 (h2.trans one_lt_two) h1.le
    have hn1 : ‖‖q.2‖⁻¹ • q.2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hn2 : ‖‖q.2‖ • q.1‖ < 1 := by rwa [norm_smul, norm_norm, h1, mul_one]
    have hxb : x ∈ IsFlowCut.crossed φ b := by
      rw [← h.isFlow.neg_apply t x, show φ t x = _ from ht]
      exact (h.cut_low.crossTime_flow h.isFlow (h.crossed i _ hn1 hn2) _).1
    obtain ⟨hab, hpb⟩ := (h.cut_low.mem_crossed_iff h.isFlow ha hp hal hpl).1 hxb
    obtain ⟨j, hj⟩ := h.isLinearZero a ha
    refine ⟨(h.high_neg_iff a j hj).2 (((h.low_neg_iff a j hj).1 hab).trans one_le_two), ?_⟩
    refine (h.cut_high.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
    have hk2 := (h.high_neg_iff p k hk).1 hneg
    rcases hk2.lt_or_eq with hlt | rfl
    · exact hpb.not_gt ((h.low_neg_iff p k hk).2 (by omega))
    obtain ⟨l, rfl⟩ := (h.zero_iff p).1 hk
    have hne : x ≠ c l 0 := fun e => by
      have hfix : Tendsto (fun t => φ t x) atBot (𝓝 (c l 0)) := by
        rw [e]
        exact tendsto_const_nhds.congr fun t =>
          (h.isFlow.eq_self_of_field_eq_zero h.contMDiff_field hp t).symm
      exact (h.center l).2.1.not_gt (tendsto_nhds_unique hal hfix ▸ hab)
    obtain ⟨s, u, hu, hs⟩ := exists_flow_core h.contMDiff_field h.isFlow (h.isFlowBox l)
      (h.center l).1.field_eq_zero hne hpl
    have := (h.once i l _ (u, 0) hn1 hn2 hu (by simp) (s + -t) (by
      rw [h.isFlow.map_add, ← ht, h.isFlow.neg_apply]; exact hs)).2
    have := congrArg Prod.snd this
    simp [h0, norm_ne_zero_iff.1 (by rw [h1]; norm_num : ‖q.1‖ ≠ 0)] at this

/-- The exchanged sides meet each orbit once. -/
theorem once_high {i j : Fin m} {q q' : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ < 1)
    (h1' : ‖q'.1‖ = 1) (h2' : ‖q'.2‖ < 1) {t : ℝ}
    (e : φ t (beltBox (c i) q) = beltBox (c j) q') : i = j ∧ q = q' := by
  have side : ∀ (k : Fin m) (r : ℂ × ℂ), ‖r.1‖ = 1 → ‖r.2‖ < 1 → r.2 ≠ 0 →
      ‖‖r.2‖⁻¹ • r.2‖ = 1 ∧ ‖‖r.2‖ • r.1‖ < 1 ∧
        (beltBox (c k) r ∈ IsFlowCut.crossed φ b) ∧
        ∃ s, φ s (beltBox (c k) r) = c k (‖r.2‖⁻¹ • r.2, ‖r.2‖ • r.1) := fun k r a1 a2 a0 => by
    have n1 : ‖‖r.2‖⁻¹ • r.2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 a0)]
    have n2 : ‖‖r.2‖ • r.1‖ < 1 := by rwa [norm_smul, norm_norm, a1, mul_one]
    obtain ⟨s, hs⟩ := exists_flow_side (h.isFlowBox k) a0 (a2.trans one_lt_two) a1.le
    refine ⟨n1, n2, ?_, s, hs⟩
    rw [← h.isFlow.neg_apply s (beltBox (c k) r), show φ s (beltBox (c k) r) = _ from hs]
    exact (h.cut_low.crossTime_flow h.isFlow (h.crossed k _ n1 n2) _).1
  have core : ∀ (k : Fin m) (r : ℂ × ℂ), ‖r.1‖ = 1 → r.2 = 0 →
      Tendsto (fun s => φ s (beltBox (c k) r)) atBot (𝓝 (c k 0)) := fun k r a1 a0 => by
    have := (box_tendsto_center (isFlowBox_beltBox (h.isFlowBox k)) (x := r.1)
      (by rw [a1]; norm_num)).comp tendsto_neg_atBot_atTop
    rw [show beltBox (c k) r = beltBox (c k) (r.1, 0) by rw [← a0]]
    simpa [comp_def, beltBox, Prod.mk_zero_zero] using this
  have hflip : ∀ x, x ∈ IsFlowCut.crossed φ b → φ t x ∈ IsFlowCut.crossed φ b := fun x hx =>
    (h.cut_low.crossTime_flow h.isFlow hx _).1
  rcases eq_or_ne q.2 0 with h0 | h0 <;> rcases eq_or_ne q'.2 0 with h0' | h0'
  · have hq := core i q h1 h0
    have hq' := core j q' h1' h0'
    have hlim : Tendsto (fun s => φ s (φ t (beltBox (c i) q))) atBot (𝓝 (c i 0)) :=
      (hq.comp (tendsto_atBot_add_const_right atBot t tendsto_id)).congr fun s => by
        simp [h.isFlow.map_add]
    rw [e] at hlim
    obtain rfl := h.center_inj (tendsto_nhds_unique hlim hq')
    refine ⟨rfl, ?_⟩
    have hc := isFlowBox_beltBox (h.isFlowBox i)
    obtain ⟨-, hu⟩ := box_core_eq h.isFlow.reverse hc h1 h1' (t := -t) (by
      show φ (- -t) (beltBox (c i) (q.1, 0)) = beltBox (c i) (q'.1, 0)
      rw [neg_neg, show ((q.1, 0) : ℂ × ℂ) = q from Prod.ext rfl h0.symm,
        show ((q'.1, 0) : ℂ × ℂ) = q' from Prod.ext rfl h0'.symm]
      exact e)
    exact Prod.ext hu (h0.trans h0'.symm)
  · refine absurd ?_ (h.notMem_crossed (core i q h1 h0))
    rw [← h.isFlow.neg_apply t (beltBox (c i) q), e]
    exact (h.cut_low.crossTime_flow h.isFlow (side j q' h1' h2' h0').2.2.1 _).1
  · refine absurd ?_ (h.notMem_crossed (core j q' h1' h0'))
    rw [← e]
    exact hflip _ (side i q h1 h2 h0).2.2.1
  · obtain ⟨n1, n2, -, s, hs⟩ := side i q h1 h2 h0
    obtain ⟨n1', n2', -, s', hs'⟩ := side j q' h1' h2' h0'
    obtain ⟨rfl, hqq⟩ := h.once i j _ _ n1 n2 n1' n2' (s' + t + -s) (by
      rw [h.isFlow.map_add, ← hs, h.isFlow.neg_apply, h.isFlow.map_add, e, hs'])
    have e2 : ‖q.2‖ • q.1 = ‖q'.2‖ • q'.1 := congrArg Prod.snd hqq
    have en : ‖q.2‖ = ‖q'.2‖ := by
      have := congrArg norm e2
      rwa [norm_smul, norm_smul, norm_norm, norm_norm, h1, h1', mul_one, mul_one] at this
    have e1 : ‖q.2‖⁻¹ • q.2 = ‖q'.2‖⁻¹ • q'.2 := congrArg Prod.fst hqq
    rw [en] at e1 e2
    have hn : ‖q'.2‖ ≠ 0 := norm_ne_zero_iff.2 h0'
    exact ⟨rfl, Prod.ext (smul_right_injective ℂ hn e2)
      (smul_right_injective ℂ (inv_ne_zero hn) e1)⟩

omit [T2Space M] in
/-- The reversed flow has the upper cut with opposite sign as a cut. -/
theorem isFlowCut_neg : IsFlowCut (fun x => -X x) fun x => -v x :=
  Cerf.isFlowCut_neg h.cut_high

/-- The sides of the exchanged boxes cross the upper cut backwards. -/
theorem isCrossedSide_beltBox (i : Fin m) :
    IsCrossedSide (fun t => φ (-t)) (fun x => -v x) (beltBox (c i)) := fun q h1 h2 => by
  obtain ⟨t, ht⟩ := h.crossed_high (i := i) h1 h2
  exact ⟨-t, by simp [ht]⟩

/-- The belt tubes are tubes in the upper level. -/
theorem isTubeSystem_beltTube :
    IsTubeSystem {x | v x = 0} fun i => beltTube φ v (c i) := by
  have hT := isTubeSystem_sideTube h.isFlowCut_neg h.isFlow.reverse
    (fun i => isFlowBox_beltBox (h.isFlowBox i)) h.isCrossedSide_beltBox
    fun i j q q' h1 h2 h1' h2' t ht => h.once_high h1 h2 h1' h2' (t := -t) ht
  exact { hT with mem := fun i p => neg_eq_zero.1 (hT.mem i p) }

omit [T2Space M] in
/-- A belt tube is on the orbits of the exchanged side. -/
theorem exists_flow_belt (i : Fin m) (p : ℝ × ℂ) :
    ∃ t, φ t (beltTube φ v (c i) p) = beltBox (c i) (boxSide p) := by
  set τ := IsFlowCut.crossTime (fun t => φ (-t)) (fun x => -v x) (beltBox (c i) (boxSide p))
  refine ⟨-τ, ?_⟩
  show φ (-τ) (φ (- -τ) (beltBox (c i) (boxSide p))) = _
  rw [neg_neg, h.isFlow.neg_apply]

omit [T2Space M] in
/-- Off the core the belt tube and the side exchange the two angles. -/
theorem exists_flow_beltTube (i : Fin m) (s t : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ u, φ u (beltTube φ v (c i) (t, r • (Circle.exp s : ℂ))) =
      c i (boxSide (s, r • (Circle.exp t : ℂ))) := by
  obtain ⟨u, hu⟩ := h.exists_flow_belt i (t, r • (Circle.exp s : ℂ))
  set σ := (Real.sqrt (1 + r ^ 2))⁻¹ * r
  have hσ : 0 < σ := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hr
  have hsq : ∀ a : ℝ, squash (r • (Circle.exp a : ℂ)) = σ • (Circle.exp a : ℂ) := fun a => by
    rw [squash, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, smul_smul]
  have hσn : ‖σ • (Circle.exp s : ℂ)‖ = σ := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hσ.le]
  have hσ1 : σ < 1 := by
    rw [← hσn, ← hsq]
    exact norm_squash_lt_one _
  obtain ⟨w, hw⟩ := exists_flow_side (h.isFlowBox i) (x := σ • (Circle.exp s : ℂ))
    (by rw [← norm_pos_iff, hσn]; exact hσ) (by rw [hσn]; linarith)
    (y := (Circle.exp t : ℂ)) (Circle.norm_coe _).le
  refine ⟨w + u, ?_⟩
  rw [h.isFlow.map_add, hu]
  show φ w (c i (squash (r • (Circle.exp s : ℂ)), (Circle.exp t : ℂ))) = _
  rw [hsq, hw, boxSide, hsq, hσn, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]

end HasCrossedBoxes

end HandleCalculus.Trisect

end
