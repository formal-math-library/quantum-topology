/-
The traces on the edge of the cut of the discs out of the zeros of a band.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transversality
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Banded
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Passage

/-!
# The trace on the edge of the cut

The discs out of the zeros of index one of a band reach the entering part of the edge of the cut
in bounded time from the gates, so in a compact set, and off the sutures this is the trace of a
chart.

## Main results

* `Canon.Sutured.IsBandedFlow.isCompact_lowTrace`
* `Canon.Sutured.IsBandedFlow.exists_traceChart_lowTrace`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {h₀ s₀ h s u : N → ℝ} {F₀ : SideFlow o h₀ s₀}
  {K : Set N} {ι κ : Type} {pl ph : ι → N} {up dn : κ → ℝ → N} {uk dk : κ → ι} {J : Set ℝ}
  {H : N → ℝ} {Z : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N}

namespace IsBandedFlow

/-- The entering part of the edge of the cut meets the discs out of the zeros of index one of
the band in a compact set. -/
theorem isCompact_lowTrace [Finite κ] (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) :
    IsCompact {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} := by
  obtain ⟨τ, hτ, htime⟩ := hB.exists_time_bound
  have hφ := hB.edge.isFlow
  have hc₀ := hB.cut.side.contMDiff.continuous
  have hc := hB.edge.side.contMDiff.continuous
  set G := ⋃ l, up l '' J
  have hG : IsClosed G :=
    (isCompact_iUnion fun l => hB.band.isCompact_times.image
      (hB.band.contMDiff_up l).continuous).isClosed
  set P : Set (ℝ × N) := (Icc (-τ) 0 ×ˢ univ) ∩ (({p | h₀ p.2 = 0} ∩ {p | s₀ p.2 ≤ 0} ∩
    (fun p : ℝ × N => ψ p.1 p.2) ⁻¹' G) ∩
      ⋂ r ∈ Icc (0 : ℝ) 1, {p : ℝ × N | 0 ≤ h (ψ (r * p.1) p.2)})
  have hP : IsCompact P := (isCompact_Icc.prod isCompact_univ).inter_right
    ((((isClosed_eq (hc₀.comp continuous_snd) continuous_const).inter
      (isClosed_le (hB.cut.contMDiff_sign.continuous.comp continuous_snd) continuous_const)).inter
        (hG.preimage hφ.continuous)).inter (isClosed_biInter fun r _ =>
          isClosed_le continuous_const (hc.comp (hφ.continuous.comp
            ((continuous_const.mul continuous_fst).prodMk continuous_snd)))))
  suffices {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} = Prod.snd '' P from
    this ▸ hP.image continuous_snd
  refine Subset.antisymm ?_ ?_
  · rintro w ⟨hw, hsw, k, hk⟩
    obtain ⟨hp, -⟩ := (mem_unstableIn_iff hB.edge.contMDiff_field hφ).1 hk
    have hΩ : ∀ t ≤ (0 : ℝ), h₀ (ψ t w) ≤ 0 := fun t ht =>
      hB.past_between hw hsw ht fun r hr => (hp r hr.2).le
    obtain ⟨T, hT, l, v, hv, he, -, hoff⟩ :=
      hB.exists_low_gate hk hΩ fun hK => (hB.band_cut w hK).ne hw
    have hTτ : -τ ≤ T := by
      rw [neg_le]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := htime w (T + ε) 0 fun t ht => ⟨(hp t ht.2).le, hΩ t ht.2,
        fun hi => hoff t ⟨by linarith [ht.1], ht.2⟩ (interior_subset hi)⟩
      linarith
    refine ⟨(T, w), ⟨⟨⟨hTτ, hT.le⟩, trivial⟩, ⟨⟨hw, hsw⟩, mem_iUnion.2 ⟨l, v, hv, he.symm⟩⟩,
      mem_iInter₂.2 fun r hr => (hp _ (mul_nonpos_of_nonneg_of_nonpos hr.1 hT.le)).le⟩, rfl⟩
  · rintro _ ⟨⟨T, w⟩, ⟨⟨⟨-, hT⟩, -⟩, ⟨⟨hw, hsw⟩, hgate⟩, hin⟩, rfl⟩
    obtain ⟨l, v, hv, he : up l v = ψ T w⟩ := mem_iUnion.1 hgate
    have hgK : ψ T w ∈ K := he ▸ (hB.band.gates_mem l v hv).1
    have hT0 : T < 0 := lt_of_le_of_ne hT fun e => by
      rw [e, hφ.map_zero] at hgK; exact (hB.band_cut w hgK).ne hw
    have hside : ∀ r ∈ Icc T 0, 0 ≤ h (ψ r w) := fun r hr => by
      have := mem_iInter₂.1 hin (r / T) ⟨div_nonneg_of_nonpos hr.2 hT0.le,
        (div_le_one_of_neg hT0).2 hr.1⟩
      simpa [div_mul_cancel₀ r hT0.ne] using this
    have hgpos : 0 < h (ψ T w) := by
      refine (hside T (left_mem_Icc.2 hT)).lt_of_ne fun h0 => ?_
      obtain ⟨r, hneg, hr⟩ := ((hB.edge.eventually_neg_after h0.symm
        (he ▸ (hB.band.rim l v hv).1 (he ▸ h0.symm))).and (Ioo_mem_nhdsGT (neg_pos.2 hT0))).exists
      rw [← hφ.map_add] at hneg
      exact (hside _ ⟨by linarith [hr.1], by linarith [hr.2]⟩).not_gt hneg
    have hpos : ∀ r ∈ uIcc 0 T, 0 < h (ψ r w) := fun r hr => by
      rw [uIcc_of_ge hT] at hr
      rcases hr.1.eq_or_lt with h' | h'
      · rwa [← h']
      rcases hr.2.eq_or_lt with h'' | h''
      · rw [h'', hφ.map_zero]; exact hB.pos_of_cut hw.ge
      · exact hB.edge.pos_of_segment hside ⟨h', h''⟩
    refine ⟨hw, hsw, uk l, (flow_mem_unstableIn_iff hB.edge.contMDiff_field hφ hpos).1 ?_⟩
    exact he ▸ hB.bandFlow.up_mem l v hv (he ▸ hgpos)

/-- Off the sutures the entering part of the edge of the cut meets the discs out of the zeros of
index one of the band in the trace of a chart. -/
theorem exists_traceChart_lowTrace [Finite ι]
    (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) {w : N}
    (hw : w ∈ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)}) (hs : s₀ w < 0) :
    ∃ e, IsTraceChart h₀ {w | h₀ w = 0 ∧ s₀ w ≤ 0 ∧ ∃ k, w ∈ unstableIn h Z (pl k)} e ∧
      w ∈ e.source := by
  obtain ⟨hw0, -, k, hk⟩ := hw
  have hG := hB.glued
  have hφ := hB.edge.isFlow
  have hZ := hB.edge.contMDiff_field
  have hfin : {x | 0 ≤ h x ∧ Z x = 0}.Finite := by
    refine (((finite_range pl).union (finite_range ph)).union
      ((finite_range F₀.low).union (finite_range F₀.high))).subset fun x hx => ?_
    rcases lt_or_ge (h₀ x) 0 with hneg | hnn
    · exact Or.inl (hG.zeros x hx.1 hneg hx.2)
    · exact Or.inr (F₀.zeros x hnn (hG.field_eq x hnn ▸ hx.2))
  have hno : ∀ x, x ≠ pl k → (∀ t, 0 < h (ψ t x)) →
      ¬ Tendsto (fun t => ψ t x) atTop (𝓝 (pl k)) := by
    intro x hx hpos hl
    have hK : ∀ t, ψ t x ∈ K := fun t => hB.bandFlow.stable_low k
      ((mem_stableIn_iff hZ hφ).2 ⟨fun r _ => by rw [← hφ.map_add]; exact hpos _,
        (hl.comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun r => hφ.map_add r t x⟩)
    obtain ⟨q, hq, hZq, hbot, hlt⟩ :=
      hB.edge.exists_lower_zero hG.contMDiff_height hG.increases hfin hx hpos hl
    have hq₀ : h₀ q < 0 := hB.band_cut q (hB.band.isClosed.mem_of_tendsto hbot (.of_forall hK))
    rcases hG.zeros q hq.le hq₀ hZq with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact disjoint_left.1 (hB.bandFlow.low_low j k fun e =>
          absurd hlt (by rw [e]; exact lt_irrefl _))
        ((mem_unstableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, hbot⟩)
        ((mem_stableIn_iff hZ hφ).2 ⟨fun t _ => hpos t, hl⟩)
    · linarith [(hG.low_outside k).2.2.2, (hG.high_outside j).2.2.2]
  obtain ⟨U, g, hU, hwU, hgw, hgs, hgne, hXg, hval⟩ :=
    hB.edge.exists_discFun (hG.low_outside k).2.1 (hG.low_outside k).2.2.1 hno hk
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g w :=
    (hgs.contMDiffAt (hU.mem_nhds hwU)).mdifferentiableAt (by simp)
  have hhd := (hB.cut.side.contMDiff w).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hXh : rateAlong Z h₀ w ≠ 0 := by
    obtain ⟨c, -, hc⟩ := hB.cut.rate_edge
    rw [(hc w hw0).2, neg_ne_zero]
    exact mul_ne_zero (hc w hw0).1.ne' hs.ne
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h₀ y, g y)) w) := by
    intro v
    obtain ⟨v', hv⟩ := surjective_mfderiv_pair hgd hhd hgne (v := Z w) hXg hXh
      ((show ℝ × ℝ from v).2, (show ℝ × ℝ from v).1)
    refine ⟨v', (mfderiv_pair_apply hhd hgd v').trans ?_⟩
    have h' := (mfderiv_pair_apply hgd hhd v').symm.trans hv
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  obtain ⟨e, he, hwe, hsub, -, hev⟩ := exists_chart_two_functions
    (hU.inter (isOpen_lt hB.cut.contMDiff_sign.continuous continuous_const)) ⟨hwU, hs⟩
    hB.cut.side.contMDiff.contMDiffOn (hgs.mono inter_subset_left) hsurj
  refine ⟨e, ⟨he, fun y hy => (hev y hy).1, fun y hy => ?_⟩, hwe⟩
  obtain ⟨hyU, hys⟩ := hsub hy
  rw [(hev y hy).1, (hev y hy).2]
  refine ⟨fun ⟨hy0, _, j, hj⟩ => ⟨hy0, (hval y hyU).1.1 ((hval y hyU).2 _ hj ▸ hj)⟩,
    fun ⟨hy0, hgy⟩ => ⟨hy0, le_of_lt hys, k, (hval y hyU).1.2 hgy⟩⟩

end IsBandedFlow

end FurtherProofs.RationalSurgery.Canon.Sutured

end
