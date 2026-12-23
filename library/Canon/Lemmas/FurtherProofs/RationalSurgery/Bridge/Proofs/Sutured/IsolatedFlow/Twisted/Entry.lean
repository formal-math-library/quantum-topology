/-
The twist before the cut: discs out of zeros of the band where they enter the cut.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SideTrace
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transversality
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Banded
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.TransverseTwist

/-!
# The twist before the cut

The discs out of the zeros of index one of the band reach the entering part of the edge of the
cut a bounded time after the gates.  A twist just before the cut makes them miss there the lines
into the zeros of index one of the cut and cross the discs into those of index two.

## Main results

* `Canon.Sutured.IsBandedFlow.exists_entry_twist`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N} {h₀ s₀ h s u : N → ℝ} {F₀ : SideFlow o h₀ s₀}
  {K : Set N} {ι κ : Type} {pl ph : ι → N} {up dn : κ → ℝ → N} {uk dk : κ → ι} {J : Set ℝ}
  {H : N → ℝ} {Z : N → E3} {ψ : ℝ → N → N}

/-- **The twist before the cut.**  A change off the band, in a given neighbourhood of the edge of
the cut, after which an orbit out of a zero of index one of the band enters the cut on no line
into a zero of index one and, if it then stays in the cut, where a chart has the traces of such
orbits in the first line and the disc out of its zero containing the second. -/
theorem IsBandedFlow.exists_entry_twist [Finite κ]
    (hB : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z ψ) {Φ₀ : ℝ → N → N}
    (hΦ₀ : IsFlowOf Φ₀ F₀.field) {V : Set N} (hV : IsOpen V)
    (hVc : ∀ x, h₀ x = 0 → s₀ x ≠ 0 → x ∈ V) :
    ∃ (Z₁ : N → E3) (ψ₁ : ℝ → N → N), IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z₁ ψ₁ ∧
      (∀ x ∉ V, Z₁ x = Z x) ∧ (∀ x ∈ K, Z₁ x = Z x) ∧
      ∀ k, ∀ w ∈ unstableIn h Z₁ (pl k), h₀ w = 0 → s₀ w ≤ 0 →
        (∀ i, w ∉ exitTrace h₀ (fun t => Φ₀ (-t)) (F₀.low i)) ∧
        (w ∈ backwardInside h₀ (fun t => Φ₀ (-t)) →
          ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, w ∈ c.source ∧ c w = 0 ∧
            ∀ z ∈ c.source, c z 0 = h₀ z ∧ (h₀ z = 0 →
              (z ∈ backwardInside h₀ (fun t => Φ₀ (-t)) → c z 1 = 0) ∧
              (c z 2 = 0 → s₀ z < 0 ∧ z ∈ unstableIn h Z₁ (pl k)))) := by
  have hF := F₀.isEdgeFlow hB.cut.side hB.cut.contMDiff_sign hΦ₀
  set T := backwardInside h₀ fun t => Φ₀ (-t)
  set Q := ⋃ i, exitTrace h₀ (fun t => Φ₀ (-t)) (F₀.low i)
  have hTs : ∀ y ∈ T, s₀ y < 0 := fun y hy => neg_pos.1 (hF.reverse.pos_of_mem hy).1
  have hQT : Q ⊆ T := iUnion_subset fun i => hF.reverse.exitTrace_subset _
  obtain ⟨τ₀, hτ₀, htime⟩ := hB.exists_time_bound
  set τ := 2 * (τ₀ + 1) with hτdef
  have hZc := hB.edge.contMDiff_field
  set U : Set N := V ∩ {x | 0 < h x} ∩ {x | u x ≠ 0} ∩ Kᶜ ∩ {x | 0 < rateAlong Z H x}
  have hU : IsOpen U := (((hV.inter (isOpen_lt continuous_const
    hB.edge.side.contMDiff.continuous)).inter (isOpen_ne_fun hB.contMDiff_level.continuous
      continuous_const)).inter hB.band.isClosed.isOpen_compl).inter
    (isOpen_lt continuous_const
      (contMDiff_rateAlong hB.glued.contMDiff_height hZc).continuous)
  obtain ⟨c₀, -, hc₀⟩ := hB.cut.rate_edge
  have hTU : T ⊆ U := fun y hy => by
    refine ⟨⟨⟨⟨hVc y hy.1 (hTs y hy).ne, hB.pos_of_cut hy.1.ge⟩, fun h0 =>
      (hTs y hy).ne ((hB.level_sign y hy.1).2.1 h0)⟩, fun hK => (hB.band_cut y hK).ne hy.1⟩, ?_⟩
    refine hB.glued.increases y (hB.pos_of_cut hy.1.ge).le fun h0 => ?_
    have h1 := (hc₀ y hy.1).2
    rw [rateAlong, h0] at h1
    exact mul_ne_zero (hc₀ y hy.1).1.ne' (hTs y hy).ne
      (neg_eq_zero.1 (h1.symm.trans (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ y).map_zero))
  obtain ⟨Zr, ψr, M, hψr, hZr, hMc, hMU, hMreach, hMeq, hUrate, -, hlate, hhit⟩ :=
    exists_transverseTwist (D := univ) o hB.cut.reverse.isFlow hB.cut.reverse.contMDiff_field
      hB.cut.side.contMDiff (s := fun x => -s₀ x) (H := fun x => -H x)
      hB.cut.contMDiff_sign.continuous.neg hB.glued.contMDiff_height.neg hU
      (fun x hx => by
        rw [rate_neg (hB.glued.contMDiff_height.mdifferentiable (by simp) x)]; exact hx.2)
      hF.reverse.isCompact_backwardInside hTU (fun y hy => hy.1)
      (fun y hy => neg_ne_zero.2 (hTs y hy).ne)
      (fun y hy => by
        obtain ⟨c, -, hc⟩ := hB.cut.reverse.rate_edge
        rw [(hc y hy.1).2]
        exact neg_lt_zero.2 (mul_pos (hc y hy.1).1 (neg_pos.2 (hTs y hy))))
      (F₀.finite_entryTrace_low hB.cut.side hB.cut.contMDiff_sign hΦ₀) hQT
      (fun x hx hxQ => by
        obtain ⟨j, -, e, he, hxe, -, he0, hmem⟩ :=
          F₀.exists_chart_of_forwardInside hB.cut.side hB.cut.contMDiff_sign hΦ₀ hx hxQ
        exact ⟨e, ⟨he, he0, fun y hy => (hmem y hy).1⟩, hxe⟩)
      (τ := τ) (by positivity)
      (fun y hy t ht => hB.neg_before hy.1 (hTs y hy) (neg_neg_of_pos ht.1))
      hB.band.contMDiff_up hB.band.isCompact_times
      (fun l v hv => (hB.band_cut _ (hB.band.gates_mem l v hv).1).ne) isOpen_univ
      (fun x => mem_univ _)
  set Z₁ : N → E3 := fun x => -Zr x
  set ψ₁ : ℝ → N → N := fun t => ψr (-t)
  have hZ₁ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, Z₁ x⟩ : TangentBundle (𝓡 3) N) := fun x => (hZr x).neg_section
  have hψ₁ : IsFlowOf ψ₁ Z₁ := hψr.reverse
  have heq : ∀ x ∉ M, Z₁ x = Z x := fun x hx => by simp [Z₁, hMeq x hx]
  have hB₁ : IsBandedFlow F₀ h s u K pl ph up dn uk dk J H Z₁ ψ₁ := by
    refine hB.congr hψ₁ hZ₁ hMc.isClosed (fun x hx => ⟨(hMU hx).1.1.1.2, (hMreach x hx).1,
      (hMU hx).1.2, (hMU hx).1.1.2⟩) (fun x hx => ?_) heq fun x hx => ?_
    · have h1 := hUrate x (hMU hx)
      rw [← rate_neg (hB.glued.contMDiff_height.neg.mdifferentiable (by simp) x)] at h1
      simpa using h1
    · obtain ⟨-, y, -, hy, t, ht, hty, htube⟩ := hMreach x hx
      refine ⟨y, -t, neg_ne_zero.2 ht.1.ne', by simpa [ψ₁] using hty, hy, fun r hr => ?_⟩
      rw [uIcc_of_ge (neg_nonpos.2 ht.1.le)] at hr
      have := htube (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      exact ⟨this.1.2, this.1.1.2⟩
  refine ⟨Z₁, ψ₁, hB₁, fun x hx => heq x fun hm => hx (hMU hm).1.1.1.1,
    fun x hx => heq x fun hm => (hMU hm).1.2 hx, fun k w hwk hw hsw => ?_⟩
  obtain ⟨hpos, -⟩ := (mem_unstableIn_iff hZ₁ hψ₁).1 hwk
  have hΩ : ∀ t ≤ (0 : ℝ), h₀ (ψ₁ t w) ≤ 0 := fun t ht =>
    hB₁.past_between hw hsw ht fun r hr => (hpos r hr.2).le
  obtain ⟨t₁, ht₁, l, v, hv, hgate, hlk, hoff⟩ :=
    hB₁.exists_low_gate hwk hΩ fun hK => (hB.band_cut w hK).ne hw
  -- an orbit into the cut reaches it within the time of the twist
  have key : w ∈ T → ψr (-t₁) w = up l v ∧ -t₁ ∈ Icc 0 τ := by
    intro hwT
    refine ⟨hgate, by linarith, not_lt.1 fun hlong => ?_⟩
    obtain ⟨z, -, -, hold, -⟩ := hlate w hw fun t ht =>
      hB.neg_before hw (hTs w hwT) (neg_neg_of_pos ht.1)
    have hle := htime z (-τ) (-(τ / 2)) fun t ht => by
      have h2 : ψ₁ t w = ψ t z := by
        simpa using hold (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h0 : t ≤ 0 := by linarith [ht.2]
      rw [← h2]
      exact ⟨(hpos t h0).le, hΩ t h0,
        fun hi => hoff t ⟨by linarith [ht.1], h0⟩ (interior_subset hi)⟩
    linarith
  refine ⟨fun i hi => ?_, fun hwT => ?_⟩
  · have hwQ : w ∈ Q := mem_iUnion.2 ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := key (hQT hwQ)
    exact (hhit w (hQT hwQ) _ h2 l v hv h1).1 hwQ
  obtain ⟨h1, h2⟩ := key hwT
  have hgpos : 0 < h (up l v) := hgate ▸ hpos t₁ ht₁.le
  set I := Icc (t₁ - 1) 0
  have hI : ∀ r ∈ I, 0 < h (ψ₁ r w) := fun r hr => hpos r hr.2
  obtain ⟨O, hOsub, hO, hwO⟩ := mem_nhds_iff.1
    (hB₁.edge.eventually_orbit_pos isCompact_Icc hI)
  obtain ⟨-, e, he, hwe, hew, hsets⟩ := (hhit w hwT _ h2 l v hv h1).elim fun hq hc =>
    And.intro hq (hc (interior J ∩ {v' | 0 < h (up l v')})
      (inter_mem (mem_interior_iff_mem_nhds.2 ((hB.band.gates_nhds l v hv).1 hgpos) |>
        isOpen_interior.mem_nhds) (((isOpen_lt continuous_const
          (hB.edge.side.contMDiff.continuous.comp (hB.band.contMDiff_up l).continuous))).mem_nhds
            hgpos)) (min 1 (-t₁)) (lt_min one_pos (neg_pos.2 ht₁)))
  set P := O ∩ {z | s₀ z < 0}
  have hP : IsOpen P := hO.inter (isOpen_lt hB.cut.contMDiff_sign.continuous continuous_const)
  refine ⟨e.restrOpen P hP, e.restrOpen P hP |>.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun z hz => hz.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun p hp => hp.1),
    ⟨hwe, hwO, hTs w hwT⟩, hew, fun z hz => ⟨(hsets z hz.1).1, fun hz0 => ?_⟩⟩
  refine ⟨((hsets z hz.1).2 hz0).1, fun hz2 => ⟨hz.2.2, ?_⟩⟩
  obtain ⟨w', ⟨hw'J, hw'pos⟩, r, hr, hrz⟩ := ((hsets z hz.1).2 hz0).2 hz2
  have hr' := abs_lt.1 hr
  have hrI : ∀ q ∈ uIcc 0 (-r), 0 < h (ψ₁ q z) := fun q hq => hOsub hz.2.1 q (by
    rw [uIcc_of_ge (by linarith [min_le_right 1 (-t₁)])] at hq
    exact ⟨by linarith [hq.1, min_le_left 1 (-t₁)], hq.2⟩)
  refine (flow_mem_unstableIn_iff hZ₁ hψ₁ hrI).1 ?_
  rw [show ψ₁ (-r) z = up l w' by simpa [ψ₁] using hrz, ← hlk]
  exact hB₁.bandFlow.up_mem l w' (interior_subset hw'J) hw'pos

end FurtherProofs.RationalSurgery.Canon.Sutured

end
