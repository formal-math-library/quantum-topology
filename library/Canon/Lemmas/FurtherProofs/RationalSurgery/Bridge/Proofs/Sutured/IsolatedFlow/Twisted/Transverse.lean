/-
A glued flow twisted to a side flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.CutChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Entry
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Exit

/-!
# The twisted glued flow

An orbit between two zeros of a glued flow with a band stays in the cut, or in the band, or
crosses the edge of the cut, where the twists make the traces of the discs miss the lines at
zeros of the wrong index and cross transversally.  So after the twists no orbit joins two zeros
of one index, and those from index one to index two are transverse.

## Main results

* `Canon.Sutured.IsGluedFlow.exists_transverse`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {h₀ s₀ h s u : N → ℝ} {F₀ : SideFlow o h₀ s₀}
  {K : Set N} {ι κ : Type} {pl ph : ι → N} {up dn : κ → ℝ → N} {uk dk : κ → ι} {J : Set ℝ}
  {H : N → ℝ} {Z : N → E3} {ψ : ℝ → N → N}

namespace IsBandedFlow

variable (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) {Φ₀ : ℝ → N → N}
  (hΦ₀ : IsFlowOf Φ₀ F₀.field)

include hB

omit [CompactSpace N] [T2Space N] in
/-- An orbit in the side enters the cut before it is in it. -/
theorem exists_entry_time {x : N} {a t : ℝ} (hat : a < t) (ha : h₀ (ψ a x) < 0)
    (ht : 0 ≤ h₀ (ψ t x)) : ∃ w ∈ Ioc a t, h₀ (ψ w x) = 0 ∧ s₀ (ψ w x) ≤ 0 := by
  obtain ⟨w, hw, hw0, hH⟩ := hB.glued.exists_entry hB.cut.side hB.edge.isFlow hat ha ht
  exact ⟨w, hw, hw0, not_lt.1 fun hp => hH.not_gt ((hB.glued.height_cut _ hw0).1.2 hp)⟩

omit [CompactSpace N] [T2Space N] in
/-- An orbit in the side leaves the cut after it is in it. -/
theorem exists_exit_time {x : N} {a t : ℝ} (hat : a < t) (ha : 0 ≤ h₀ (ψ a x))
    (ht : h₀ (ψ t x) < 0) : ∃ w ∈ Ico a t, h₀ (ψ w x) = 0 ∧ 0 ≤ s₀ (ψ w x) := by
  obtain ⟨w, hw, hw0, hH⟩ := hB.glued.exists_exit hB.cut.side hB.edge.isFlow hat ha ht
  refine ⟨w, hw, hw0, not_lt.1 fun hn => ?_⟩
  rcases hH.lt_or_eq with hp | h0
  · exact hn.not_gt ((hB.glued.height_cut _ hw0).1.1 hp)
  · exact hn.ne ((hB.glued.height_cut _ hw0).2.1 h0.symm)

include hΦ₀

omit [CompactSpace N] in
/-- An orbit in the side from a zero of the cut to its edge runs in the cut. -/
theorem mem_exitTrace {y p : N} (hy : h₀ y = 0) (hin : ∀ t ≤ (0 : ℝ), 0 ≤ h (ψ t y))
    (hl : Tendsto (fun t => ψ t y) atBot (𝓝 p)) (hp : 0 < h₀ p) :
    y ∈ exitTrace h₀ Φ₀ p := by
  rw [exitTrace_congr F₀.contMDiff_field hB.cut.contMDiff_field hΦ₀ hB.cut.isFlow
    fun x hx => (hB.glued.field_eq x hx).symm]
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (hl.eventually ((hB.cut.side.contMDiff.continuous.tendsto p).eventually (lt_mem_nhds hp)))
  exact ⟨hy, (hB.cut.pos_of_mem ⟨hy, fun t ht => hB.glued.cut_nonneg_of_mem hB.cut.side
    hB.edge.isFlow (x := y) (a := min a t) (b := 0) (fun r hr => hin r hr.2)
    (ha _ (min_le_left a t)).le (by rw [hB.edge.isFlow.map_zero, hy])
    ⟨min_le_right a t, ht⟩⟩).2, hl⟩

omit [CompactSpace N] in
/-- An orbit in the side from the edge of the cut to a zero of the cut runs in the cut. -/
theorem mem_entryTrace {w p : N} (hw : h₀ w = 0) (hin : ∀ t, (0 : ℝ) ≤ t → 0 ≤ h (ψ t w))
    (hl : Tendsto (fun t => ψ t w) atTop (𝓝 p)) (hp : 0 < h₀ p) :
    w ∈ exitTrace h₀ (fun t => Φ₀ (-t)) p := by
  rw [exitTrace_congr F₀.contMDiff_field.neg_section hB.cut.reverse.contMDiff_field
    hΦ₀.reverse hB.cut.reverse.isFlow fun x hx => congrArg (fun v : E3 => -v)
      (hB.glued.field_eq x hx).symm]
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (hl.eventually ((hB.cut.side.contMDiff.continuous.tendsto p).eventually (lt_mem_nhds hp)))
  exact ⟨hw, (hB.cut.reverse.pos_of_mem ⟨hw, fun t ht => hB.glued.cut_nonneg_of_mem hB.cut.side
    hB.edge.isFlow (x := w) (a := 0) (b := max b (-t)) (fun r hr => hin r hr.1)
    (by rw [hB.edge.isFlow.map_zero, hw]) (hb _ (le_max_left b (-t))).le
    ⟨neg_nonneg.2 ht, le_max_right b (-t)⟩⟩).2, hl.comp tendsto_neg_atBot_atTop⟩

omit [CompactSpace N] in
/-- Where the disc out of a zero of index one leaves the cut it is on a trace from the zero in the
cut or on the passage of one out of the band. -/
theorem mem_trace_of_mem_unstableIn {a : Fin F₀.size ⊕ ι} {z : N}
    (hz : z ∈ unstableIn h Z (Sum.elim F₀.low pl a)) (hz0 : h₀ z = 0) (hsz : 0 < s₀ z) :
    z ∈ backwardInside h₀ Φ₀ ∪
      passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} := by
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hz
  rcases a with i | k
  · exact Or.inl ((F₀.isEdgeFlow hB.cut.side hB.cut.contMDiff_sign hΦ₀).exitTrace_subset _
      (hB.mem_exitTrace hΦ₀ hz0 (fun t ht => (hp t ht).le) hl (F₀.low_zero i).1))
  refine Or.inr ?_
  rw [passage_congr F₀.contMDiff_field hB.cut.contMDiff_field hΦ₀ hB.cut.isFlow
    fun x hx => (hB.glued.field_eq x hx).symm]
  obtain ⟨c, -, hc⟩ := hB.cut.rate_edge
  have hlt : rateAlong Z h₀ (ψ 0 z) < 0 := by
    rw [hB.edge.isFlow.map_zero, (hc z hz0).2]
    exact neg_lt_zero.2 (mul_pos (hc z hz0).1 hsz)
  obtain ⟨r, hr1, hr0⟩ := ((((hB.cut.hasDerivAt_height z 0).tendsto_slope_zero_left).eventually
    (gt_mem_nhds hlt)).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  rw [zero_add, hB.edge.isFlow.map_zero, hz0, sub_zero, smul_eq_mul] at hr1
  have hrpos : 0 < h₀ (ψ r z) := by
    by_contra hle
    nlinarith [inv_lt_zero.2 (show r < 0 from hr0), not_lt.1 hle]
  obtain ⟨b, hb, hbr⟩ := ((hl.eventually ((hB.cut.side.contMDiff.continuous.tendsto _).eventually
    (gt_mem_nhds (hB.glued.low_outside k).1))).and (eventually_lt_atBot r)).exists
  obtain ⟨w, hw, hw0, hsw⟩ := hB.exists_entry_time hbr hb hrpos.le
  have hw' : w < 0 := hw.2.trans_lt hr0
  refine ⟨hz0, w, hw', ⟨hw0, hsw, k, ?_⟩, fun v hv => hB.glued.cut_nonneg_of_mem hB.cut.side
    hB.edge.isFlow (fun q hq => (hp q hq.2).le) hw0.ge
    (by rw [hB.edge.isFlow.map_zero, hz0]) hv⟩
  exact (flow_mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow fun q hq => hp q (by
    rw [uIcc_of_ge hw'.le] at hq; exact hq.2)).2 hz

/-- The orbits of a banded flow that cross the edge of the cut on no line at a zero of the wrong
index and transversally make a side flow. -/
theorem transverse_of_crossings [Finite ι]
    (hin : ∀ k, ∀ w ∈ unstableIn h Z (pl k), h₀ w = 0 → s₀ w ≤ 0 →
      (∀ i, w ∉ exitTrace h₀ (fun t => Φ₀ (-t)) (F₀.low i)) ∧
      (w ∈ backwardInside h₀ (fun t => Φ₀ (-t)) →
        ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, w ∈ c.source ∧ c w = 0 ∧
          ∀ z ∈ c.source, c z 0 = h₀ z ∧ (h₀ z = 0 →
            (z ∈ backwardInside h₀ (fun t => Φ₀ (-t)) → c z 1 = 0) ∧
            (c z 2 = 0 → s₀ z < 0 ∧ z ∈ unstableIn h Z (pl k)))))
    (hout : ∀ k, ∀ y ∈ stableIn h Z (ph k), h₀ y = 0 → 0 < s₀ y →
      (∀ j, y ∉ exitTrace h₀ Φ₀ (F₀.high j)) ∧
      (y ∈ backwardInside h₀ Φ₀ ∪
          passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} →
        ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, y ∈ c.source ∧ c y = 0 ∧
          ∀ z ∈ c.source, c z 0 = h₀ z ∧ (h₀ z = 0 →
            (z ∈ backwardInside h₀ Φ₀ ∪
                passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} →
              c z 1 = 0) ∧
            (c z 2 = 0 → 0 < s₀ z ∧ z ∈ stableIn h Z (ph k))))) :
    (∀ a b, a ≠ b → Disjoint (unstableIn h Z (Sum.elim F₀.low pl a))
      (stableIn h Z (Sum.elim F₀.low pl b))) ∧
    (∀ a b, a ≠ b → Disjoint (unstableIn h Z (Sum.elim F₀.high ph a))
      (stableIn h Z (Sum.elim F₀.high ph b))) ∧
    ∀ a b, ∀ p ∈ unstableIn h Z (Sum.elim F₀.low pl a) ∩ stableIn h Z (Sum.elim F₀.high ph b),
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
        (∃ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (v k) =
            EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
          v.orientation = o.toFun p) ∧
        (∀ x ∈ e.source, 0 < h x ∧
          mfderiv (𝓡 3) (𝓡 3) e x (Z x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
        ∀ x ∈ e.source, (x ∈ unstableIn h Z (Sum.elim F₀.low pl a) ↔ e x 1 = 0) ∧
          (x ∈ stableIn h Z (Sum.elim F₀.high ph b) ↔ e x 0 = 0) ∧
          (∀ k, k ≠ a → x ∉ unstableIn h Z (Sum.elim F₀.low pl k)) ∧
          (∀ k, k ≠ b → x ∉ stableIn h Z (Sum.elim F₀.high ph k)) := by
  have hZ := hB.edge.contMDiff_field
  have hφ := hB.edge.isFlow
  have hG := hB.glued
  have hh₀ := hB.cut.side
  have hs₀ := hB.cut.contMDiff_sign
  have hF := F₀.isEdgeFlow hh₀ hs₀ hΦ₀
  have hc₀ := hh₀.contMDiff.continuous
  have hlow : ∀ a, 0 < h (Sum.elim F₀.low pl a) ∧ IsLinearZero Z (Sum.elim F₀.low pl a) 1 ∧
      H (Sum.elim F₀.low pl a) < 0 := by
    rintro (i | k)
    exacts [⟨hB.pos_of_cut (F₀.low_zero i).1.le, hG.low_child i⟩, (hG.low_outside k).2]
  have hhigh : ∀ b, 0 < h (Sum.elim F₀.high ph b) ∧ IsLinearZero Z (Sum.elim F₀.high ph b) 2 ∧
      0 < H (Sum.elim F₀.high ph b) := by
    rintro (j | k)
    exacts [⟨hB.pos_of_cut (F₀.high_zero j).1.le, hG.high_child j⟩, (hG.high_outside k).2]
  have hzeros : ∀ x, 0 ≤ h x → Z x = 0 →
      x ∈ range (Sum.elim F₀.low pl) ∪ range (Sum.elim F₀.high ph) := fun x hx h0 => by
    rw [Sum.elim_range, Sum.elim_range]
    rcases lt_or_ge (h₀ x) 0 with hneg | hnn
    · exact (hG.zeros x hx hneg h0).imp Or.inr Or.inr
    · exact (F₀.zeros x hnn (hG.field_eq x hnn ▸ h0)).imp Or.inl Or.inl
  have hfin : {x | 0 ≤ h x ∧ Z x = 0}.Finite :=
    ((finite_range _).union (finite_range _)).subset fun x hx => hzeros x hx.1 hx.2
  have hlinj : Injective (Sum.elim F₀.low pl) := by
    refine Injective.sumElim (fun i k e => ?_) (fun i k e => ?_) fun i k e => ?_
    · simpa using @F₀.injective (.inl i) (.inl k) e
    · simpa using @hG.injective_outside (.inl i) (.inl k) e
    · linarith [congrArg h₀ e, (F₀.low_zero i).1, (hG.low_outside k).1]
  have hhinj : Injective (Sum.elim F₀.high ph) := by
    refine Injective.sumElim (fun i k e => ?_) (fun i k e => ?_) fun i k e => ?_
    · simpa using @F₀.injective (.inr i) (.inr k) e
    · simpa using @hG.injective_outside (.inr i) (.inr k) e
    · linarith [congrArg h₀ e, (F₀.high_zero i).1, (hG.high_outside k).1]
  -- an orbit between two zeros
  have horbit : ∀ {q q' x : N}, x ∈ unstableIn h Z q ∩ stableIn h Z q' →
      (∀ t, 0 < h (ψ t x)) ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q) ∧
        Tendsto (fun t => ψ t x) atTop (𝓝 q') := by
    rintro q q' x ⟨hu, hs⟩
    obtain ⟨h1, h2⟩ := (mem_unstableIn_iff hZ hφ).1 hu
    obtain ⟨h3, h4⟩ := (mem_stableIn_iff hZ hφ).1 hs
    exact ⟨fun t => (le_total t 0).elim (h1 t) (h3 t), h2, h4⟩
  have hmove : ∀ {q x : N} (t : ℝ), (∀ r, 0 < h (ψ r x)) →
      (ψ t x ∈ unstableIn h Z q ↔ x ∈ unstableIn h Z q) ∧
        (ψ t x ∈ stableIn h Z q ↔ x ∈ stableIn h Z q) := fun t hpos =>
    ⟨flow_mem_unstableIn_iff hZ hφ fun r _ => hpos r, flow_mem_stableIn_iff hZ hφ fun r _ => hpos r⟩
  have hpast : ∀ {x : N} (t : ℝ) {q : N}, Tendsto (fun r => ψ r x) atBot (𝓝 q) →
      Tendsto (fun r => ψ r (ψ t x)) atBot (𝓝 q) := fun t _ hl =>
    (hl.comp (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun r => hφ.map_add r t _
  have hfut : ∀ {x : N} (t : ℝ) {q : N}, Tendsto (fun r => ψ r x) atTop (𝓝 q) →
      Tendsto (fun r => ψ r (ψ t x)) atTop (𝓝 q) := fun t _ hl =>
    (hl.comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun r => hφ.map_add r t _
  have hll : ∀ a b, a ≠ b → Disjoint (unstableIn h Z (Sum.elim F₀.low pl a))
      (stableIn h Z (Sum.elim F₀.low pl b)) := by
    rintro (i | k) b hab
    · exact hG.disjoint_low_child hh₀ hs₀ hφ i hab
    rcases b with i | k'
    swap
    · exact hB.bandFlow.low_low k k' fun e => hab (by rw [e])
    refine disjoint_left.2 fun x hu hst => ?_
    obtain ⟨hpos, hbot, htop⟩ := horbit ⟨hu, hst⟩
    obtain ⟨t, ht⟩ := (htop.eventually ((hc₀.tendsto _).eventually
      (lt_mem_nhds (F₀.low_zero i).1))).exists
    obtain ⟨a, ha, hat⟩ := ((hbot.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.low_outside k).1))).and (eventually_lt_atBot t)).exists
    obtain ⟨w, -, hw, hsw⟩ := hB.exists_entry_time hat ha (le_of_lt ht)
    exact (hin k _ ((hmove w hpos).1.2 hu) hw hsw).1 i
      (hB.mem_entryTrace hΦ₀ hw (fun r _ => by rw [← hφ.map_add]; exact (hpos _).le)
        (hfut w htop) (F₀.low_zero i).1)
  have hhh : ∀ a b, a ≠ b → Disjoint (unstableIn h Z (Sum.elim F₀.high ph a))
      (stableIn h Z (Sum.elim F₀.high ph b)) := by
    rintro a (j | k) hab
    · exact hG.disjoint_high_child hh₀ hs₀ hφ j hab
    rcases a with j | k'
    swap
    · exact hB.bandFlow.high_high k' k fun e => hab (by rw [e])
    refine disjoint_left.2 fun x hu hst => ?_
    obtain ⟨hpos, hbot, htop⟩ := horbit ⟨hu, hst⟩
    obtain ⟨a, ha⟩ := (hbot.eventually ((hc₀.tendsto _).eventually
      (lt_mem_nhds (F₀.high_zero j).1))).exists
    obtain ⟨t, ht, hat⟩ := ((htop.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.high_outside k).1))).and (eventually_gt_atTop a)).exists
    obtain ⟨w, -, hw, hsw⟩ := hB.exists_exit_time hat (le_of_lt ha) ht
    have hex := hB.mem_exitTrace hΦ₀ hw (fun r _ => by rw [← hφ.map_add]; exact (hpos _).le)
      (hpast w hbot) (F₀.high_zero j).1
    exact (hout k _ ((hmove w hpos).2.2 hst) hw (hF.pos_of_mem (hF.exitTrace_subset _ hex)).1).1 j
      hex
  refine ⟨hll, hhh, ?_⟩
  -- no orbit in the side runs into a zero of index one or out of one of index two otherwise
  have hlno : ∀ a, ∀ w, w ≠ Sum.elim F₀.low pl a → (∀ t, 0 < h (ψ t w)) →
      ¬ Tendsto (fun t => ψ t w) atTop (𝓝 (Sum.elim F₀.low pl a)) := by
    intro a w hw hpos hl
    obtain ⟨q, hq, hZq, hbot, hlt⟩ :=
      hB.edge.exists_lower_zero hG.contMDiff_height hG.increases hfin hw hpos hl
    rcases hzeros q hq.le hZq with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact disjoint_left.1 (hll b a fun e => absurd hlt (by rw [e]; exact lt_irrefl _))
        ((mem_unstableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, hbot⟩)
        ((mem_stableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, hl⟩)
    · linarith [(hlow a).2.2, (hhigh b).2.2]
  have hhno : ∀ b, ∀ w, w ≠ Sum.elim F₀.high ph b → (∀ t, 0 < h (ψ t w)) →
      ¬ Tendsto (fun t => ψ t w) atBot (𝓝 (Sum.elim F₀.high ph b)) := by
    intro b w hw hpos hl
    obtain ⟨q, hq, hZq, hbot, hlt⟩ := hB.edge.reverse.exists_lower_zero hG.contMDiff_height.neg
      (fun y hy hne => by
        rw [rate_neg (hG.contMDiff_height.mdifferentiable (by simp) y)]
        exact hG.increases y hy (neg_ne_zero.1 hne))
      (hfin.subset fun y hy => ⟨hy.1, neg_eq_zero.1 hy.2⟩) hw (fun t => hpos (-t))
      (hl.comp tendsto_neg_atTop_atBot)
    have htop : Tendsto (fun t => ψ t w) atTop (𝓝 q) :=
      (hbot.comp tendsto_neg_atTop_atBot).congr fun t => by simp
    rcases hzeros q hq.le (neg_eq_zero.1 hZq) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · linarith [(hlow a).2.2, (hhigh b).2.2]
    · exact disjoint_left.1 (hhh b a fun e => absurd hlt (by rw [e]; exact lt_irrefl _))
        ((mem_unstableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, hl⟩)
        ((mem_stableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, htop⟩)
  intro a b p hp
  obtain ⟨hpos, hbot, htop⟩ := horbit hp
  have hseg : ∀ t r, 0 < h (ψ r (ψ t p)) := fun t r => by rw [← hφ.map_add]; exact hpos _
  -- the two forms of the criterion
  have mk : ∀ (t : ℝ) (f : N → ℝ) (c : OpenPartialHomeomorph N E3),
      rateAlong Z f (ψ t p) ≠ 0 → c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N → ψ t p ∈ c.source →
      c (ψ t p) = 0 → (∀ z ∈ c.source, c z 0 = f z) →
      (∀ z ∈ c.source, f z = 0 → z ∈ unstableIn h Z (Sum.elim F₀.low pl a) → c z 1 = 0) →
      (∀ z ∈ c.source, f z = 0 → c z 2 = 0 → z ∈ stableIn h Z (Sum.elim F₀.high ph b)) →
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
        (∃ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (v k) =
            EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
          v.orientation = o.toFun p) ∧
        (∀ x ∈ e.source, 0 < h x ∧
          mfderiv (𝓡 3) (𝓡 3) e x (Z x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
        ∀ x ∈ e.source, (x ∈ unstableIn h Z (Sum.elim F₀.low pl a) ↔ e x 1 = 0) ∧
          (x ∈ stableIn h Z (Sum.elim F₀.high ph b) ↔ e x 0 = 0) ∧
          (∀ k, k ≠ a → x ∉ unstableIn h Z (Sum.elim F₀.low pl k)) ∧
          (∀ k, k ≠ b → x ∉ stableIn h Z (Sum.elim F₀.high ph k)) := by
    intro t f c hf hc htc hc0 hcf h1 h2
    have hmk := hB.edge.exists_transverse_chart o (hlow a).1 (hlow a).2.1 (hlno a) (hhigh b).1
      (hhigh b).2.1 (hhno b) ⟨(hmove t hpos).1.2 hp.1, (hmove t hpos).2.2 hp.2⟩ hf hc htc hc0 hcf
      h1 h2 (t₀ := -t) fun r _ => hseg t r
    rw [← hφ.map_add, neg_add_cancel, hφ.map_zero] at hmk
    obtain ⟨e, he, hpe, hp0, hor, hv, hsets⟩ := hmk
    exact ⟨e, he, hpe, hp0, hor, hv, fun x hx => ⟨(hsets x hx).1, (hsets x hx).2.1,
      fun k hk hm => hk (hlinj ((hsets x hx).2.2.1 _ hm)),
      fun k hk hm => hk (hhinj ((hsets x hx).2.2.2 _ hm))⟩⟩
  have mk' : ∀ (t : ℝ) (f : N → ℝ) (c : OpenPartialHomeomorph N E3),
      rateAlong Z f (ψ t p) ≠ 0 → c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N → ψ t p ∈ c.source →
      c (ψ t p) = 0 → (∀ z ∈ c.source, c z 0 = f z) →
      (∀ z ∈ c.source, f z = 0 → z ∈ stableIn h Z (Sum.elim F₀.high ph b) → c z 1 = 0) →
      (∀ z ∈ c.source, f z = 0 → c z 2 = 0 → z ∈ unstableIn h Z (Sum.elim F₀.low pl a)) →
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
        (∃ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
          (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (v k) =
            EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
          v.orientation = o.toFun p) ∧
        (∀ x ∈ e.source, 0 < h x ∧
          mfderiv (𝓡 3) (𝓡 3) e x (Z x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
        ∀ x ∈ e.source, (x ∈ unstableIn h Z (Sum.elim F₀.low pl a) ↔ e x 1 = 0) ∧
          (x ∈ stableIn h Z (Sum.elim F₀.high ph b) ↔ e x 0 = 0) ∧
          (∀ k, k ≠ a → x ∉ unstableIn h Z (Sum.elim F₀.low pl k)) ∧
          (∀ k, k ≠ b → x ∉ stableIn h Z (Sum.elim F₀.high ph k)) := by
    intro t f c hf hc htc hc0 hcf h1 h2
    have hmk := hB.edge.reverse.exists_transverse_chart o (hhigh b).1 (hhigh b).2.1.neg
      (fun w hw hin hl => hhno b w hw (fun r => by simpa using hin (-r))
        ((hl.comp tendsto_neg_atBot_atTop).congr fun r => by simp))
      (hlow a).1 (hlow a).2.1.neg
      (fun w hw hin hl => hlno a w hw (fun r => by simpa using hin (-r))
        ((hl.comp tendsto_neg_atTop_atBot).congr fun r => by simp))
      (y := ψ t p) (by rw [unstableIn_neg, stableIn_neg]
                       exact ⟨(hmove t hpos).2.2 hp.2, (hmove t hpos).1.2 hp.1⟩)
      (f := f) (fun h0 => hf (by
        let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ψ t p)
        have h' : L (-Z (ψ t p)) = 0 := h0
        rwa [map_neg, neg_eq_zero] at h')) hc htc hc0 hcf
      (fun z hz hfz hm => h1 z hz hfz (by rwa [unstableIn_neg] at hm))
      (fun z hz hfz h' => by rw [stableIn_neg]; exact h2 z hz hfz h')
      (t₀ := t) fun r _ => hseg t (-r)
    rw [← hφ.map_add, neg_add_cancel, hφ.map_zero] at hmk
    obtain ⟨e, he, hpe, hp0, ⟨v, hv1, hv2⟩, hv, hsets⟩ := hmk
    obtain ⟨e', he', hsrc, he'0, hor, hvert, hcoord⟩ :=
      exists_swapped_chart (X := fun x => -Z x) he hpe hp0 v hv1 hv2
    refine ⟨e', he', hsrc ▸ hpe, he'0, hor, fun x hx => ⟨(hv x (hsrc ▸ hx)).1, ?_⟩, fun x hx => ?_⟩
    · simpa using hvert x (hsrc ▸ hx) (hv x (hsrc ▸ hx)).2
    · have hs := hsets x (hsrc ▸ hx)
      simp only [unstableIn_neg, stableIn_neg] at hs
      rw [(hcoord x).1, (hcoord x).2]
      exact ⟨hs.2.1, hs.1, fun k hk hm => hk (hlinj (hs.2.2.2 _ hm)),
        fun k hk hm => hk (hhinj (hs.2.2.1 _ hm))⟩
  obtain ⟨c₀, -, hrate⟩ := hB.cut.rate_edge
  have hrne : ∀ {y : N}, h₀ y = 0 → s₀ y ≠ 0 → rateAlong Z h₀ y ≠ 0 := fun hy hsy => by
    rw [(hrate _ hy).2, neg_ne_zero]; exact mul_ne_zero (hrate _ hy).1.ne' hsy
  -- crossings at the edge of the cut
  have hexit : ∀ (t : ℝ), h₀ (ψ t p) = 0 → 0 < s₀ (ψ t p) → ∀ k, b = Sum.inr k →
      (ψ t p ∈ backwardInside h₀ Φ₀ ∪
        passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)}) →
      ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, ψ t p ∈ c.source ∧ c (ψ t p) = 0 ∧
        (∀ z ∈ c.source, c z 0 = h₀ z) ∧
        (∀ z ∈ c.source, h₀ z = 0 → z ∈ unstableIn h Z (Sum.elim F₀.low pl a) → c z 1 = 0) ∧
        ∀ z ∈ c.source, h₀ z = 0 → c z 2 = 0 → z ∈ stableIn h Z (Sum.elim F₀.high ph b) := by
    rintro t hy hsy k rfl hX
    obtain ⟨c, hc, hyc, hc0, hsets⟩ := (hout k _ ((hmove t hpos).2.2 hp.2) hy hsy).2 hX
    have hSo : IsOpen {z | 0 < s₀ z} := isOpen_lt continuous_const hs₀.continuous
    refine ⟨c.restrOpen _ hSo, c.restrOpen _ hSo |>.mem_maximalAtlas_of_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hc).mono fun z hz => hz.1)
        ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun q hq => hq.1), ⟨hyc, hsy⟩, hc0,
      fun z hz => (hsets z hz.1).1,
      fun z hz hz0 hm => ((hsets z hz.1).2 hz0).1 (hB.mem_trace_of_mem_unstableIn hΦ₀ hm hz0 hz.2),
      fun z hz hz0 h' => (((hsets z hz.1).2 hz0).2 h').2⟩
  rcases a with i | k <;> rcases b with j | k'
  · -- both in the cut
    have hcut : ∀ t, 0 < h₀ (ψ t p) := fun t => by
      obtain ⟨a, ha, hat⟩ := ((hbot.eventually ((hc₀.tendsto _).eventually
        (lt_mem_nhds (F₀.low_zero i).1))).and (eventually_le_atBot t)).exists
      obtain ⟨b, hb, htb⟩ := ((htop.eventually ((hc₀.tendsto _).eventually
        (lt_mem_nhds (F₀.high_zero j).1))).and (eventually_ge_atTop t)).exists
      exact hG.cut_pos_of_mem hh₀ hs₀ hφ (fun r _ => (hpos r).le) ha hb ⟨hat, htb⟩
    have hp₀ : 0 < h₀ p := by simpa [hφ.map_zero] using hcut 0
    have hi := fun z => hG.mem_unstableIn_child hh₀ hs₀ hφ (x := z) (F₀.low_zero i).1
    have hj := fun z => hG.mem_stableIn_child hh₀ hs₀ hφ (x := z) (F₀.high_zero j).1
    obtain ⟨f, c, hf, hc, hpc, hc0, hsets⟩ :=
      F₀.exists_crossingChart (p := p) ⟨(hi p).1 ⟨hp.1, hp₀⟩, (hj p).1 ⟨hp.2, hp₀⟩⟩
    refine mk 0 f c ?_ hc (by rwa [hφ.map_zero]) (by rwa [hφ.map_zero])
      (fun z hz => (hsets z hz).2.1)
      (fun z hz hfz hm => ((hsets z hz).2.2 hfz).1 ((hi z).1 ⟨hm, (hsets z hz).1⟩))
      fun z hz hfz h' => ((hj z).2 (((hsets z hz).2.2 hfz).2 h')).1
    rwa [hφ.map_zero, rateAlong, hG.field_eq p hp₀.le]
  · -- out of the cut
    obtain ⟨a, ha⟩ := (hbot.eventually ((hc₀.tendsto _).eventually
      (lt_mem_nhds (F₀.low_zero i).1))).exists
    obtain ⟨t, ht, hat⟩ := ((htop.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.high_outside k').1))).and (eventually_gt_atTop a)).exists
    obtain ⟨w, -, hw, -⟩ := hB.exists_exit_time hat (le_of_lt ha) ht
    have hex := hF.exitTrace_subset _ (hB.mem_exitTrace hΦ₀ hw (fun r _ => (hseg w r).le)
      (hpast w hbot) (F₀.low_zero i).1)
    have hsw := (hF.pos_of_mem hex).1
    obtain ⟨c, hc, hwc, hc0, hcf, h1, h2⟩ := hexit w hw hsw k' rfl (Or.inl hex)
    exact mk w h₀ c (hrne hw hsw.ne') hc hwc hc0 hcf h1 h2
  · -- into the cut
    obtain ⟨t, ht⟩ := (htop.eventually ((hc₀.tendsto _).eventually
      (lt_mem_nhds (F₀.high_zero j).1))).exists
    obtain ⟨a, ha, hat⟩ := ((hbot.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.low_outside k).1))).and (eventually_lt_atBot t)).exists
    obtain ⟨w, -, hw, hsw⟩ := hB.exists_entry_time hat ha (le_of_lt ht)
    have hen := hF.reverse.exitTrace_subset _ (hB.mem_entryTrace hΦ₀ hw
      (fun r _ => (hseg w r).le) (hfut w htop) (F₀.high_zero j).1)
    obtain ⟨c, hc, hwc, hc0, hsets⟩ := (hin k _ ((hmove w hpos).1.2 hp.1) hw hsw).2 hen
    refine mk' w h₀ c (hrne hw (neg_pos.1 (hF.reverse.pos_of_mem hen).1).ne) hc hwc hc0
      (fun z hz => (hsets z hz).1) (fun z hz hz0 hm => ?_)
      fun z hz hz0 h' => (((hsets z hz).2 hz0).2 h').2
    obtain ⟨hp', hl'⟩ := (mem_stableIn_iff hZ hφ).1 hm
    exact ((hsets z hz).2 hz0).1 (hF.reverse.exitTrace_subset _
      (hB.mem_entryTrace hΦ₀ hz0 (fun r hr => (hp' r hr).le) hl' (F₀.high_zero j).1))
  · by_cases hcross : ∀ t, h₀ (ψ t p) < 0
    · -- in the band
      have hK : ∀ t, ψ t p ∈ K := fun t => by
        obtain ⟨a, ha, hat⟩ := ((hbot.eventually (mem_interior_iff_mem_nhds.1
          (hB.band.zeros_mem k).1)).and (eventually_le_atBot t)).exists
        obtain ⟨b, hb, htb⟩ := ((htop.eventually (mem_interior_iff_mem_nhds.1
          (hB.band.zeros_mem k').2)).and (eventually_ge_atTop t)).exists
        exact hB.convex p a b (fun r _ => ⟨(hpos r).le, (hcross r).le⟩) ha hb t ⟨hat, htb⟩
      obtain ⟨f, c, hf, hc, hpc, hc0, hsets⟩ := hB.bandFlow.crossing k k' p hp hK
      exact mk 0 f c (by rwa [hφ.map_zero]) hc (by rwa [hφ.map_zero]) (by rwa [hφ.map_zero])
        (fun z hz => (hsets z hz).1) (fun z hz hfz => ((hsets z hz).2 hfz).1)
        fun z hz hfz => ((hsets z hz).2 hfz).2
    -- across the cut
    push Not at hcross
    obtain ⟨t, ht⟩ := hcross
    obtain ⟨a, ha, hat⟩ := ((hbot.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.low_outside k).1))).and (eventually_lt_atBot t)).exists
    obtain ⟨b, hb, htb⟩ := ((htop.eventually ((hc₀.tendsto _).eventually
      (gt_mem_nhds (hG.high_outside k').1))).and (eventually_gt_atTop t)).exists
    obtain ⟨w, hwI, hw, hsw⟩ := hB.exists_entry_time hat ha ht
    obtain ⟨y, hyI, hy, hsy⟩ := hB.exists_exit_time htb ht hb
    have hsuture : ∀ r, h₀ (ψ r p) = 0 → s₀ (ψ r p) ≠ 0 := fun r hr hsr => by
      obtain ⟨v, hv, hrv⟩ := ((htop.eventually (mem_interior_iff_mem_nhds.1
        (hB.band.zeros_mem k').2)).and (eventually_ge_atTop r)).exists
      refine hB.notMem_band_of_suture hr hsr ((hmove r hpos).1.2 hp.1) (sub_nonneg.2 hrv) ?_
      rw [← hφ.map_add, sub_add_cancel]
      exact hv
    have hsy' : 0 < s₀ (ψ y p) := hsy.lt_of_ne' (hsuture y hy)
    have hX := hB.mem_trace_of_mem_unstableIn hΦ₀ (a := Sum.inr k) ((hmove y hpos).1.2 hp.1) hy hsy'
    obtain ⟨c, hc, hyc, hc0, hcf, h1, h2⟩ := hexit y hy hsy' k' rfl hX
    exact mk y h₀ c (hrne hy hsy'.ne') hc hyc hc0 hcf h1 h2

end IsBandedFlow

/-- **The glued flow twisted to a side flow.**  Off the band and outside a given neighbourhood of
the edge of the cut off its sutures the field is unchanged, it is glued with the same height and
keeps the level, and no orbit joins two zeros of one index while those from index one to index
two are transverse. -/
theorem IsGluedFlow.exists_transverse [Finite ι] [Finite κ]
    (hG : IsGluedFlow F₀ h s pl ph Z H) (hE : IsEdgeFlow h s Z ψ) (hE₀ : IsEdgeFlow h₀ s₀ Z ψ)
    (hseg : ∀ (x : N) (a b : ℝ), 0 ≤ h (ψ a x) → 0 ≤ h (ψ b x) →
      ∀ t ∈ Icc a b, 0 ≤ h (ψ t x))
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu₀ : ∀ y, h₀ y = 0 → (0 < u y ↔ 0 < s₀ y) ∧ (u y = 0 ↔ s₀ y = 0))
    (hlev : ∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong Z u y)
    (hK : IsGatedBand h s K Z pl ph up dn uk dk J) (hK₀ : ∀ x ∈ K, h₀ x < 0)
    (hconv : ∀ (x : N) (a b : ℝ), (∀ t ∈ Icc a b, 0 ≤ h (ψ t x) ∧ h₀ (ψ t x) ≤ 0) →
      ψ a x ∈ K → ψ b x ∈ K → ∀ t ∈ Icc a b, ψ t x ∈ K)
    {V : Set N} (hV : IsOpen V) (hcut : ∀ x, h₀ x = 0 → s₀ x ≠ 0 → x ∈ V) :
    ∃ (Z' : N → E3) (ψ' : ℝ → N → N),
      (∀ x ∈ K, Z' x = Z x) ∧ (∀ x ∉ V, Z' x = Z x) ∧
      IsGluedFlow F₀ h s pl ph Z' H ∧ IsEdgeFlow h s Z' ψ' ∧ IsEdgeFlow h₀ s₀ Z' ψ' ∧
      (∀ (x : N) (a b : ℝ), 0 ≤ h (ψ' a x) → 0 ≤ h (ψ' b x) →
        ∀ t ∈ Icc a b, 0 ≤ h (ψ' t x)) ∧
      (∀ y, 0 ≤ h y → h₀ y ≤ 0 → u y = 0 → 0 < rateAlong Z' u y) ∧
      (∀ a b, a ≠ b → Disjoint (unstableIn h Z' (Sum.elim F₀.low pl a))
        (stableIn h Z' (Sum.elim F₀.low pl b))) ∧
      (∀ a b, a ≠ b → Disjoint (unstableIn h Z' (Sum.elim F₀.high ph a))
        (stableIn h Z' (Sum.elim F₀.high ph b))) ∧
      ∀ a b, ∀ p ∈ unstableIn h Z' (Sum.elim F₀.low pl a) ∩
          stableIn h Z' (Sum.elim F₀.high ph b),
        ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ e.source ∧ e p = 0 ∧
          (∃ v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
            (∀ k, mfderiv (𝓡 3) (𝓡 3) e p (v k) =
              EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
            v.orientation = o.toFun p) ∧
          (∀ x ∈ e.source, 0 < h x ∧
            mfderiv (𝓡 3) (𝓡 3) e x (Z' x) = EuclideanSpace.single 2 (1 : ℝ)) ∧
          ∀ x ∈ e.source, (x ∈ unstableIn h Z' (Sum.elim F₀.low pl a) ↔ e x 1 = 0) ∧
            (x ∈ stableIn h Z' (Sum.elim F₀.high ph b) ↔ e x 0 = 0) ∧
            (∀ k, k ≠ a → x ∉ unstableIn h Z' (Sum.elim F₀.low pl k)) ∧
            (∀ k, k ≠ b → x ∉ stableIn h Z' (Sum.elim F₀.high ph k)) := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isFlowOf F₀.contMDiff_field
  have hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ :=
    ⟨hG, hE, hE₀, hseg, hu, hu₀, hlev, hK, hK₀, hconv⟩
  obtain ⟨Z₁, ψ₁, hB₁, hV₁, hK₁, hentry⟩ := hB.exists_entry_twist hΦ₀ hV hcut
  obtain ⟨Z₂, ψ₂, hB₂, hV₂, hK₂, hsame, hexit⟩ :=
    hB₁.exists_exit_twist hΦ₀ (fun k w hw hw0 hsw => (hentry k w hw hw0 hsw).1) hV hcut
  have hA : {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z₁ (pl k)} =
      {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z₂ (pl k)} := Set.ext fun w =>
    and_congr_right fun hw0 => and_congr_right fun hsw => exists_congr fun k =>
      (hsame k w hw0 hsw).symm
  rw [hA] at hexit
  obtain ⟨hll, hhh, htr⟩ := hB₂.transverse_of_crossings hΦ₀ (fun k w hw hw0 hsw => by
    obtain ⟨h1, h2⟩ := hentry k w ((hsame k w hw0 hsw).1 hw) hw0 hsw
    refine ⟨h1, fun hT => ?_⟩
    obtain ⟨c, hc, hwc, hc0, hsets⟩ := h2 hT
    exact ⟨c, hc, hwc, hc0, fun z hz => ⟨(hsets z hz).1, fun hz0 =>
      ⟨((hsets z hz).2 hz0).1, fun h' => ⟨(((hsets z hz).2 hz0).2 h').1,
        (hsame k z hz0 (((hsets z hz).2 hz0).2 h').1.le).2 (((hsets z hz).2 hz0).2 h').2⟩⟩⟩⟩)
    hexit
  exact ⟨Z₂, ψ₂, fun x hx => (hK₂ x hx).trans (hK₁ x hx), fun x hx => (hV₂ x hx).trans (hV₁ x hx),
    hB₂.glued, hB₂.edge, hB₂.cut, hB₂.segment, hB₂.level_rate, hll, hhh, htr⟩

end FurtherProofs.RationalSurgery.Canon.Sutured

end
