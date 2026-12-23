/-
The twist after the cut: discs into zeros of the band where orbits leave the cut.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.TransverseTwist
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.CutFlow
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.FiniteLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.LowTrace

/-!
# The twist after the cut

The discs out of the zeros of index one of the band enter the cut in a compact trace.  Next to the
sutures their orbits leave the cut at once and, as no orbit leaves the band and comes back, miss
the lower gates; away from there the trace ends in finitely many points.  A twist just after the
cut makes the orbits that leave the cut on the passage of the trace, or after staying in it
backwards, reach the lower gates off the lines out of the zeros of index two of the cut and
transversally.

## Main results

* `Canon.Sutured.IsBandedFlow.exists_exit_twist`
-/

noncomputable section

open Set Filter Function Topology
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

omit [CompactSpace N] in
/-- An orbit out of the band that touches the cut does not come back to the band. -/
theorem notMem_band_of_suture (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) {k : ι}
    {q : N} (hq : h₀ q = 0) (hsq : s₀ q = 0) (hqk : q ∈ unstableIn h Z (pl k)) {t : ℝ}
    (ht : 0 ≤ t) : ψ t q ∉ K := by
  intro htK
  obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hqk
  obtain ⟨a, ha0, haK⟩ := ((eventually_le_atBot (0 : ℝ)).and
    (hl.eventually (mem_interior_iff_mem_nhds.1 (hB.band.zeros_mem k).1))).exists
  have hfut : ∀ r ∈ Icc 0 t, 0 ≤ h (ψ r q) := hB.segment q 0 t
    (by rw [hB.edge.isFlow.map_zero]; exact (hB.pos_of_cut hq.ge).le) (hB.band.side _ htK)
  have hΩ : ∀ r ∈ Icc a t, 0 ≤ h (ψ r q) ∧ h₀ (ψ r q) ≤ 0 := fun r hr => by
    rcases le_total r 0 with h' | h'
    · exact ⟨(hp r h').le, hB.past_between hq hsq.le h' fun v hv => (hp v hv.2).le⟩
    · exact ⟨hfut r ⟨h', hr.2⟩, hB.future_between hq hsq.ge h' fun v hv =>
        hfut v ⟨hv.1, hv.2.trans hr.2⟩⟩
  have := hB.convex q a t hΩ haK htK 0 ⟨ha0, ht⟩
  rw [hB.edge.isFlow.map_zero] at this
  exact (hB.band_cut q this).ne hq

/-- **The twist after the cut.**  A change off the band, in a given neighbourhood of the edge of
the cut, after which the traces of the discs out of the band on the entering part are as before
and an orbit into a zero of index two of the band leaves the cut on no line out of a zero of index
two and, where it does on the trace of a disc out of a zero of index one or the passage of one
out of the band, in a chart with these in the first line and the disc into its zero containing
the second. -/
theorem exists_exit_twist [Finite ι] [Finite κ]
    (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) {Φ₀ : ℝ → N → N}
    (hΦ₀ : IsFlowOf Φ₀ F₀.field)
    (hlow : ∀ k, ∀ w ∈ unstableIn h Z (pl k), h₀ w = 0 → s₀ w ≤ 0 →
      ∀ i, w ∉ exitTrace h₀ (fun t => Φ₀ (-t)) (F₀.low i))
    {V : Set N} (hV : IsOpen V) (hVc : ∀ x, h₀ x = 0 → s₀ x ≠ 0 → x ∈ V) :
    ∃ (Z₂ : N → E3) (ψ₂ : ℝ → N → N), IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z₂ ψ₂ ∧
      (∀ x ∉ V, Z₂ x = Z x) ∧ (∀ x ∈ K, Z₂ x = Z x) ∧
      (∀ k z, h₀ z = 0 → s₀ z ≤ 0 → (z ∈ unstableIn h Z₂ (pl k) ↔ z ∈ unstableIn h Z (pl k))) ∧
      ∀ k, ∀ y ∈ stableIn h Z₂ (ph k), h₀ y = 0 → 0 < s₀ y →
        (∀ j, y ∉ exitTrace h₀ Φ₀ (F₀.high j)) ∧
        (y ∈ backwardInside h₀ Φ₀ ∪
            passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} →
          ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, y ∈ c.source ∧ c y = 0 ∧
            ∀ z ∈ c.source, c z 0 = h₀ z ∧ (h₀ z = 0 →
              (z ∈ backwardInside h₀ Φ₀ ∪
                  passage h₀ Φ₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} →
                c z 1 = 0) ∧
              (c z 2 = 0 → 0 < s₀ z ∧ z ∈ stableIn h Z₂ (ph k)))) := by
  classical
  have hF := F₀.isEdgeFlow hB.cut.side hB.cut.contMDiff_sign hΦ₀
  have hsc := hB.cut.contMDiff_sign.continuous
  set A := {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)}
  have hA : IsCompact A := hB.isCompact_lowTrace
  obtain ⟨τ₀, hτ₀, htime⟩ := hB.exists_time_bound
  set τ := 2 * (τ₀ + 1) with hτdef
  -- next to the sutures the orbits miss the band for the time of the twist
  set W := {z | ∀ t ∈ Icc (0 : ℝ) τ, ψ t z ∈ Kᶜ}
  have hopen : ∀ δ : ℝ, ∀ S : Set N, IsOpen S → IsOpen {z | ∀ t ∈ Icc (0 : ℝ) δ, ψ t z ∈ S} :=
    fun δ S hS => isOpen_iff_mem_nhds.2 fun z hz =>
      eventually_forall_mem (τ := fun q : N × ℝ => ψ q.2 q.1)
        (hB.edge.isFlow.continuous.comp continuous_swap) isCompact_Icc hS hz
  have hW : IsOpen W := hopen τ _ hB.band.isClosed.isOpen_compl
  have hAW : A ∩ {w | s₀ w = 0} ⊆ W := by
    rintro q ⟨⟨hq, -, k, hk⟩, hsq⟩ t ht
    exact hB.notMem_band_of_suture hq hsq hk ht.1
  obtain ⟨W', hW', hAW', hW'W⟩ := normal_exists_closure_subset
    (hA.isClosed.inter (isClosed_eq hsc continuous_const)) hW hAW
  set O := ⋃ δ ∈ Ioi (0 : ℝ), {z | ∀ r ∈ Icc 0 δ, ψ r z ∈ W'} ∩ {z | h₀ (ψ δ z) < 0}
  have hO : IsOpen O := isOpen_biUnion fun δ _ => (hopen δ W' hW').inter
    (isOpen_lt (hB.cut.side.contMDiff.continuous.comp (hB.cut.continuous_time δ)) continuous_const)
  have hAO : A ∩ {w | s₀ w = 0} ⊆ O := by
    rintro q ⟨hqA, hsq : s₀ q = 0⟩
    have hnb : ∀ᶠ r in 𝓝 (0 : ℝ), ψ r q ∈ W' := (hB.edge.continuous_orbit q).continuousAt
      (hW'.mem_nhds (by rw [hB.edge.isFlow.map_zero]; exact hAW' ⟨hqA, hsq⟩))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hnb
    obtain ⟨δ, hneg, hδ⟩ := ((hB.cut.eventually_neg_after hqA.1 hsq.ge).and
      (Ioo_mem_nhdsGT hδ₁)).exists
    refine mem_biUnion (show δ ∈ Ioi (0 : ℝ) from hδ.1) ⟨fun r hr => hball ?_, hneg⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt hδ.2
  have hOpass : ∀ {z : N} {t : ℝ}, t < 0 → (∀ r ∈ Icc t 0, 0 ≤ h₀ (Φ₀ r z)) →
      Φ₀ t z ∈ O → z ∈ W' := by
    intro z t ht hin htO
    obtain ⟨δ, hδ, hr, hneg⟩ := mem_iUnion₂.1 htO
    have he : ∀ r ∈ Icc 0 (-t), ψ r (Φ₀ t z) = Φ₀ (r + t) z := fun r hr' => by
      rw [hΦ₀.map_add]
      exact (flow_eq_of_side hB.edge.contMDiff_field hΦ₀ hB.edge.isFlow
        (fun x hx => (hB.glued.field_eq x hx).symm) fun v hv => by
          rw [uIcc_of_le hr'.1] at hv
          rw [← hΦ₀.map_add]
          exact hin _ ⟨by linarith [hv.1], by linarith [hv.2, hr'.2]⟩).symm
    rcases le_or_gt δ (-t) with hle | hlt
    · have hneg' : h₀ (ψ δ (Φ₀ t z)) < 0 := hneg
      rw [he δ ⟨le_of_lt hδ, hle⟩] at hneg'
      exact absurd (hin _ ⟨by linarith [show (0 : ℝ) < δ from hδ], by linarith⟩) hneg'.not_ge
    · have := hr (-t) ⟨by linarith, hlt.le⟩
      rwa [he _ ⟨by linarith, le_rfl⟩, neg_add_cancel, hΦ₀.map_zero] at this
  obtain ⟨σ₀, hσ₀, hfar⟩ : ∃ σ₀ > 0, ∀ w ∈ A, -σ₀ < s₀ w → w ∈ O := by
    rcases (A \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun w hw _ => not_not.1 fun hn => (he ▸ ⟨hw, hn⟩ : w ∈ (∅ : Set N))⟩
    obtain ⟨w₀, hw₀, hmax⟩ := (hA.diff hO).exists_isMaxOn hne hsc.continuousOn
    refine ⟨-s₀ w₀, neg_pos.2 (lt_of_le_of_ne hw₀.1.2.1 fun e => hw₀.2 (hAO ⟨hw₀.1, e⟩)),
      fun w hw hlt => not_not.1 fun hn => ?_⟩
    have : s₀ w ≤ s₀ w₀ := hmax ⟨hw, hn⟩
    linarith
  obtain ⟨σ, ⟨hσ, hσσ₀⟩, hfin⟩ := exists_finite_level hA
    hB.cut.contMDiff_sign (fun y hy hs => hB.exists_traceChart_lowTrace hy hs) hσ₀
  set A' := A ∩ {w | s₀ w ≤ -σ}
  have hA' : IsCompact A' := hA.inter_right (isClosed_le hsc continuous_const)
  have hA's : ∀ y ∈ A', s₀ y < 0 := fun y hy => by
    have : s₀ y ≤ -σ := hy.2
    linarith
  set E : Set N := {y ∈ A | s₀ y = -σ}
  set T := backwardInside h₀ Φ₀ ∪ passage h₀ Φ₀ A'
  set Q := (⋃ j, exitTrace h₀ Φ₀ (F₀.high j)) ∪ passage h₀ Φ₀ E
  have hT : IsCompact T := hF.isCompact_backwardInside_union_passage hA' hA's
  have hTs : ∀ y ∈ T, 0 < s₀ y := by
    rintro y (hy | ⟨hy, t, ht, -, hin⟩)
    · exact (hF.pos_of_mem hy).1
    · exact hF.pos_sign_of_segment hy ht hin
  have hT0 : ∀ y ∈ T, h₀ y = 0 := fun y hy => hy.elim (fun h' => h'.1) fun h' => h'.1
  have hQfin : Q.Finite :=
    (F₀.finite_exitTrace_high hB.cut.side hB.cut.contMDiff_sign hΦ₀).union (hF.finite_passage hfin)
  have hQT : Q ⊆ T := union_subset
    (iUnion_subset fun j => (hF.exitTrace_subset _).trans subset_union_left) <| by
    rintro y ⟨hy, t, ht, htE, hin⟩
    exact Or.inr ⟨hy, t, ht, ⟨htE.1, show s₀ (Φ₀ t y) ≤ -σ from htE.2.le⟩, hin⟩
  have hcharts : ∀ x ∈ T, x ∉ Q → ∃ e, IsTraceChart h₀ T e ∧ x ∈ e.source := fun x hx hxQ => by
    refine F₀.exists_traceChart_union_passage hB.cut.side hB.cut.contMDiff_sign hΦ₀ hA'
      (fun y hy => hy.1.1) hA's (disjoint_left.2 fun w hw hi => ?_) (E := E) (fun y hy hyE => ?_)
      hx hxQ
    · obtain ⟨⟨hw0, hsw, k, hk⟩, -⟩ := hw
      obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact hlow k w hk hw0 hsw i hi
    · obtain ⟨e, he, hye⟩ := hB.exists_traceChart_lowTrace hy.1 (hA's y hy)
      have hlt : s₀ y < -σ := lt_of_le_of_ne hy.2 fun e => hyE ⟨hy.1, e⟩
      have hSo : IsOpen {z | s₀ z < -σ} := isOpen_lt hsc continuous_const
      refine ⟨e.restrOpen _ hSo, ⟨?_, fun z hz => he.height z hz.1, fun z hz => ?_⟩, hye, hlt⟩
      · exact e.restrOpen _ hSo |>.mem_maximalAtlas_of_contMDiffOn
          ((contMDiffOn_of_mem_maximalAtlas he.mem_atlas).mono fun z hz => hz.1)
          ((contMDiffOn_symm_of_mem_maximalAtlas he.mem_atlas).mono fun p hp => hp.1)
      · exact ⟨fun h' => (he.mem_iff z hz.1).1 h'.1, fun h' => ⟨(he.mem_iff z hz.1).2 h',
          le_of_lt (show s₀ z < -σ from hz.2)⟩⟩
  set U : Set N := V ∩ {x | 0 < h x} ∩ {x | u x ≠ 0} ∩ Kᶜ ∩ {x | 0 < rateAlong Z H x}
  have hU : IsOpen U := (((hV.inter (isOpen_lt continuous_const
    hB.edge.side.contMDiff.continuous)).inter (isOpen_ne_fun hB.contMDiff_level.continuous
      continuous_const)).inter hB.band.isClosed.isOpen_compl).inter
    (isOpen_lt continuous_const
      (contMDiff_rateAlong hB.glued.contMDiff_height hB.edge.contMDiff_field).continuous)
  obtain ⟨c₀, -, hc₀⟩ := hB.cut.rate_edge
  have hTU : T ⊆ U := fun y hy => by
    have hy0 := hT0 y hy
    refine ⟨⟨⟨⟨hVc y hy0 (hTs y hy).ne', hB.pos_of_cut hy0.ge⟩, fun h0 =>
      (hTs y hy).ne' ((hB.level_sign y hy0).2.1 h0)⟩, fun hK => (hB.band_cut y hK).ne hy0⟩, ?_⟩
    refine hB.glued.increases y (hB.pos_of_cut hy0.ge).le fun h0 => ?_
    have h1 := (hc₀ y hy0).2
    rw [rateAlong, h0] at h1
    exact mul_ne_zero (hc₀ y hy0).1.ne' (hTs y hy).ne'
      (neg_eq_zero.1 (h1.symm.trans (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ y).map_zero))
  set D := (closure W')ᶜ ×ˢ (univ : Set N) ∪ (univ : Set N) ×ˢ W
  obtain ⟨Z₂, ψ₂, M, hψ₂, hZ₂, hMc, hMU, hMreach, heq, hUrate, -, hlate, hhit⟩ :=
    exists_transverseTwist (D := D) o hB.cut.isFlow hB.cut.contMDiff_field
      hB.cut.side.contMDiff hsc hB.glued.contMDiff_height hU (fun x hx => hx.2)
      hT hTU hT0 (fun y hy => (hTs y hy).ne')
      (fun y hy => by
        rw [(hc₀ y (hT0 y hy)).2]
        exact neg_lt_zero.2 (mul_pos (hc₀ y (hT0 y hy)).1 (hTs y hy)))
      hQfin hQT hcharts (τ := τ) (by positivity)
      (fun y hy t ht => hB.neg_after (hT0 y hy) (hTs y hy) ht.1)
      hB.band.contMDiff_dn hB.band.isCompact_times
      (fun l v hv => (hB.band_cut _ (hB.band.gates_mem l v hv).2).ne)
      ((isClosed_closure.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hW))
      fun x => (em (x ∈ closure W')).elim (fun hx => Or.inr ⟨mem_univ _, hW'W hx⟩)
        fun hx => Or.inl ⟨hx, mem_univ _⟩
  have hB₂ : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z₂ ψ₂ :=
    hB.congr hψ₂ hZ₂ hMc.isClosed (fun x hx => ⟨(hMU hx).1.1.1.2, (hMreach x hx).1,
      (hMU hx).1.2, (hMU hx).1.1.2⟩) (fun x hx => hUrate x (hMU hx)) heq fun x hx => by
      obtain ⟨-, y, -, hy, t, ht, hty, htube⟩ := hMreach x hx
      refine ⟨y, t, ht.1.ne', hty, hy, fun r hr => ?_⟩
      rw [uIcc_of_le ht.1.le] at hr
      exact ⟨(htube r hr).1.2, (htube r hr).1.1.2⟩
  -- a segment from the band between the edges misses the change
  have havoid : ∀ {x : N} {a b : ℝ}, ψ₂ a x ∈ K → (∀ r ∈ Icc a b, h₀ (ψ₂ r x) ≤ 0) →
      ∀ c ∈ Icc a b, ψ₂ c x ∉ M := by
    intro x a b ha hout c hc hm
    obtain ⟨-, y, hyU, hy, t, ht, hty, htube⟩ := hMreach _ hm
    refine hB₂.cut.notMem_of_tube (S := K) hy (fun h0 => hyU.1.1.2 ((hB.level_sign y hy).2.2 h0))
      ht.1 (fun r hr => (htube r hr).1.2) hc hty.symm hout ha
  have hsame : ∀ k z, h₀ z = 0 → s₀ z ≤ 0 →
      (z ∈ unstableIn h Z₂ (pl k) ↔ z ∈ unstableIn h Z (pl k)) := by
    intro k z hz hsz
    constructor
    · intro hzk
      obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hZ₂ hψ₂).1 hzk
      obtain ⟨a₀, ha₀⟩ := eventually_atBot.1
        (hl.eventually (mem_interior_iff_mem_nhds.1 (hB.band.zeros_mem k).1))
      have he : ∀ t ≤ (0 : ℝ), ψ₂ t z = ψ t z := fun t ht =>
        flow_eq_of_field_eq hB.edge.contMDiff_field hψ₂ hB.edge.isFlow fun r hr => by
          rw [uIcc_of_ge ht] at hr
          exact heq _ (havoid (a := min a₀ r) (b := 0) (ha₀ _ (min_le_left a₀ r))
            (fun v hv => hB₂.past_between hz hsz hv.2 fun v' hv' => (hp v' hv'.2).le)
            r ⟨min_le_right a₀ r, hr.2⟩)
      exact (mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).2
        ⟨fun t ht => he t ht ▸ hp t ht, hl.congr' ((eventually_le_atBot 0).mono he)⟩
    · intro hzk
      obtain ⟨hp, hl⟩ := (mem_unstableIn_iff hB.edge.contMDiff_field hB.edge.isFlow).1 hzk
      have hΩ : ∀ t ≤ (0 : ℝ), h₀ (ψ t z) ≤ 0 := fun t ht =>
        hB.past_between hz hsz ht fun r hr => (hp r hr.2).le
      obtain ⟨a₀, ha₀⟩ := eventually_atBot.1
        (hl.eventually (mem_interior_iff_mem_nhds.1 (hB.band.zeros_mem k).1))
      have hmiss : ∀ r ≤ (0 : ℝ), ψ r z ∉ M := by
        intro r hr hm
        set a := min a₀ r
        have haK : ψ a z ∈ K := ha₀ _ (min_le_left a₀ r)
        obtain ⟨c, ⟨hc, hcM⟩, hmin⟩ := (isCompact_Icc.inter_right
          (hMc.isClosed.preimage (hB.edge.continuous_orbit z))).exists_isLeast
          (⟨r, ⟨min_le_right a₀ r, hr⟩, hm⟩ : (Icc a 0 ∩ (fun t => ψ t z) ⁻¹' M).Nonempty)
        have hac : a < c := lt_of_le_of_ne hc.1 fun e =>
          (hMU (show ψ c z ∈ M from hcM)).1.2 (e ▸ haK)
        have hIco : EqOn (fun v => ψ₂ (v - a) (ψ a z)) (fun v => ψ v z) (Ico a c) := fun v hv => by
          show ψ₂ (v - a) (ψ a z) = ψ v z
          rw [← flow_eq_of_field_eq hZ₂ hB.edge.isFlow hψ₂ (y := ψ a z) (t := v - a)
            fun q hq => ?_, ← hB.edge.isFlow.map_add, sub_add_cancel]
          rw [uIcc_of_le (by linarith [hv.1])] at hq
          rw [← hB.edge.isFlow.map_add]
          refine (heq _ fun hqM => ?_).symm
          have hle := hmin ⟨⟨by linarith [hq.1], by linarith [hq.2, hv.2, hc.2]⟩, hqM⟩
          linarith [hq.2, hv.2]
        have hagree := hIco.closure
          (hψ₂.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const))
          (hB.edge.continuous_orbit z)
        rw [closure_Ico hac.ne] at hagree
        refine havoid (x := ψ a z) (a := 0) (b := c - a) (by rwa [hψ₂.map_zero]) (fun v hv => ?_)
          (c - a) ⟨by linarith, le_rfl⟩ ?_
        · have h1 : ψ₂ (v + a - a) (ψ a z) = ψ (v + a) z :=
            hagree ⟨by linarith [hv.1], by linarith [hv.2]⟩
          rw [add_sub_cancel_right] at h1
          rw [h1]
          exact hΩ _ (by linarith [hv.2, hc.2])
        · rw [show ψ₂ (c - a) (ψ a z) = ψ c z from hagree (right_mem_Icc.2 hac.le)]
          exact hcM
      have he : ∀ t ≤ (0 : ℝ), ψ t z = ψ₂ t z := fun t ht =>
        flow_eq_of_field_eq hZ₂ hB.edge.isFlow hψ₂ fun r hr => by
          rw [uIcc_of_ge ht] at hr
          exact (heq _ (hmiss r hr.2)).symm
      exact (mem_unstableIn_iff hZ₂ hψ₂).2
        ⟨fun t ht => he t ht ▸ hp t ht, hl.congr' ((eventually_le_atBot 0).mono he)⟩
  refine ⟨Z₂, ψ₂, hB₂, fun x hx => heq x fun hm => hx (hMU hm).1.1.1.1,
    fun x hx => heq x fun hm => (hMU hm).1.2 hx, hsame, fun k y hyk hy hsy => ?_⟩
  obtain ⟨hpos, -⟩ := (mem_stableIn_iff hZ₂ hψ₂).1 hyk
  have hΩ : ∀ t, (0 : ℝ) ≤ t → h₀ (ψ₂ t y) ≤ 0 := fun t ht =>
    hB₂.future_between hy hsy.le ht fun r hr => (hpos r hr.1).le
  obtain ⟨t₁, ht₁, l, v, hv, hgate, hlk, hoff⟩ :=
    hB₂.exists_high_gate hyk hΩ fun hK => (hB.band_cut y hK).ne hy
  obtain ⟨z₀, hzD, -, hold, hgates⟩ := hlate y hy fun t ht => hB.neg_after hy hsy ht.1
  have ht₁τ : t₁ ∈ Icc 0 τ := by
    refine ⟨ht₁.le, not_lt.1 fun hlong => ?_⟩
    have hle := htime z₀ (τ / 2) τ fun t ht => by
      rw [← hold t ht]
      exact ⟨(hpos t (by linarith [ht.1])).le, hΩ t (by linarith [ht.1]),
        fun hi => hoff t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (interior_subset hi)⟩
    linarith
  -- so it is not among the exits next to the sutures
  have hyW : y ∉ closure W' := fun hyW => by
    refine (hzD.resolve_left fun h' => h'.1 hyW).2 t₁ ht₁τ ?_
    rw [hgates t₁ ht₁τ l v hv hgate]
    exact (hB.band.gates_mem l v hv).2
  have hXT : ∀ z, z ∉ closure W' → z ∈ backwardInside h₀ Φ₀ ∪ passage h₀ Φ₀ A → z ∈ T := by
    rintro z hzW (hz | ⟨hz, t, ht, htA, hin⟩)
    · exact Or.inl hz
    refine Or.inr ⟨hz, t, ht, ⟨htA, show s₀ (Φ₀ t z) ≤ -σ from ?_⟩, hin⟩
    by_contra! hlt
    exact hzW (subset_closure (hOpass ht hin (hfar _ htA (by linarith))))
  refine ⟨fun j hj => ?_, fun hyX => ?_⟩
  · have hyQ : y ∈ Q := Or.inl (mem_iUnion.2 ⟨j, hj⟩)
    exact (hhit y (hQT hyQ) t₁ ht₁τ l v hv hgate).1 hyQ
  have hgpos : 0 < h (dn l v) := hgate ▸ hpos t₁ ht₁.le
  obtain ⟨O₁, hO₁sub, hO₁, hyO₁⟩ := mem_nhds_iff.1
    (hB₂.edge.eventually_orbit_pos isCompact_Icc (I := Icc 0 (t₁ + 1)) fun r hr => hpos r hr.1)
  obtain ⟨e, he, hye, hey, hsets⟩ := (hhit y (hXT y hyW hyX) t₁ ht₁τ l v hv hgate).2
    (interior J ∩ {v' | 0 < h (dn l v')})
    (inter_mem (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.2 ((hB.band.gates_nhds l v hv).2 hgpos)))
      ((isOpen_lt continuous_const (hB.edge.side.contMDiff.continuous.comp
        (hB.band.contMDiff_dn l).continuous)).mem_nhds hgpos))
    (min 1 t₁) (lt_min one_pos ht₁)
  set P := O₁ ∩ (closure W')ᶜ ∩ {z | 0 < s₀ z}
  have hP : IsOpen P := (hO₁.inter isClosed_closure.isOpen_compl).inter
    (isOpen_lt continuous_const hsc)
  refine ⟨e.restrOpen P hP, e.restrOpen P hP |>.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun z hz => hz.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun p hp => hp.1),
    ⟨hye, ⟨hyO₁, hyW⟩, hsy⟩, hey, fun z hz => ⟨(hsets z hz.1).1, fun hz0 => ?_⟩⟩
  refine ⟨fun hzX => ((hsets z hz.1).2 hz0).1 (hXT z hz.2.1.2 hzX), fun hz2 => ⟨hz.2.2, ?_⟩⟩
  obtain ⟨w', ⟨hw'J, hw'pos⟩, r, hr, hrz⟩ := ((hsets z hz.1).2 hz0).2 hz2
  have hr' := abs_lt.1 hr
  have hrI : ∀ q ∈ uIcc 0 r, 0 < h (ψ₂ q z) := fun q hq => hO₁sub hz.2.1.1 q (by
    rw [uIcc_of_le (by linarith [min_le_right 1 t₁])] at hq
    exact ⟨hq.1, by linarith [hq.2, min_le_left 1 t₁]⟩)
  refine (flow_mem_stableIn_iff hZ₂ hψ₂ hrI).1 ?_
  rw [hrz, ← hlk]
  exact hB₂.bandFlow.dn_mem l w' (interior_subset hw'J) hw'pos

end IsBandedFlow

end FurtherProofs.RationalSurgery.Canon.Sutured

end
