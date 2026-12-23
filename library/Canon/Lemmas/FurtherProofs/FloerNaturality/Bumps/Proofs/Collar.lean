/-
The collar between two cuts of one flow.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Anchors

/-!
# The collar of a core

Two splittings of a function by one field have the same critical points below them, so their levels
cut the same orbits. The points above the one level and below the other lie on such orbits: they
move back along them to the first level and forward to the second one.

## Main results

* `FurtherProofs.FloerNaturality.exists_coreCollar`: the two motions.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- **The collar of a core.** The points above the level of `a` and below that of `h` are carried
along the orbits to the level of `h` by `r`, also a little below the level of `a`, and back to the
level of `a` by `H`. -/
theorem exists_coreCollar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] {f a h : M → ℝ}
    {Z : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M} {w : M} (hf : IsMorseFunction (𝓡 3) f)
    (hφ : IsFlowOf φ Z) (ha : IsSplitting f Z a) (hh : IsSplitting f Z h) (haw : a w = 0) :
    ∃ (r : M → M) (H : ℝ → M → M),
      (∃ O, IsOpen O ∧ {x | 0 ≤ a x} ⊆ O ∧ ContinuousOn r O ∧ ∀ x ∈ O, 0 ≤ h (r x)) ∧
      (∀ x, 0 ≤ h x → r x = x) ∧ (∀ x, 0 ≤ a x → h x ≤ 0 → h (r x) = 0) ∧
      (∀ x, h x ≤ 0 → ∀ t, h (φ t x) = 0 → r x = φ t x) ∧
      (∀ x, 0 ≤ a x → r x = w → x = w) ∧
      ContinuousOn (uncurry H) (univ ×ˢ {x | 0 ≤ a x ∧ h x ≤ 0}) ∧
      ∀ x, 0 ≤ a x → h x ≤ 0 → H 0 x = x ∧ a (H 1 x) = 0 ∧ (a x = 0 → ∀ t, H t x = x) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a (H t x) ∧ h (H t x) ≤ 0 ∧ r (H t x) = r x := by
  have hP := ha.pseudoGradient
  have hψ := hP.isLyapunovFlow hf hφ
  have hcross : ∀ x, 0 ≤ a x → h x ≤ 0 →
      x ∈ IsFlowCut.crossed φ a ∧ x ∈ IsFlowCut.crossed φ h := by
    intro x hax hhx
    obtain ⟨q, hq, htq⟩ := hψ.exists_tendsto x
    obtain ⟨p, hp, htp⟩ := hψ.reverse.exists_tendsto x
    replace htp : Tendsto (fun t => φ t x) atBot (𝓝 p) := by
      simpa [comp_def] using htp.comp tendsto_neg_atBot_atTop
    have hiff : ∀ z, Z z = 0 → (a z < 0 ↔ h z < 0) := fun z hz =>
      (ha.neg_iff z (hP.eq_zero_iff.1 hz)).trans (hh.neg_iff z (hP.eq_zero_iff.1 hz)).symm
    have hq0 : 0 < a q := by
      refine lt_of_le_of_ne (ge_of_tendsto ((ha.cut.contMDiff.continuous.tendsto q).comp htq)
        ((eventually_gt_atTop 0).mono fun t ht => ?_)) (ha.cut.ne_zero_of_field_eq_zero hq).symm
      exact (ha.cut.pos_of_lt hφ (s := 0) (by rwa [hφ.map_zero]) ht).le
    have hp0 : h p < 0 := by
      refine lt_of_le_of_ne (le_of_tendsto ((hh.cut.contMDiff.continuous.tendsto p).comp htp)
        ((eventually_lt_atBot 0).mono fun t ht => not_lt.1 fun h0 => hhx.not_gt ?_))
        (hh.cut.ne_zero_of_field_eq_zero hp)
      have := hh.cut.pos_of_lt hφ h0.le ht
      rwa [hφ.map_zero] at this
    rw [ha.cut.mem_crossed_iff hφ hp hq htp htq, hh.cut.mem_crossed_iff hφ hp hq htp htq]
    exact ⟨⟨(hiff p hp).2 hp0, hq0⟩, hp0, lt_of_le_of_ne (not_lt.1 fun h0 =>
      hq0.not_gt ((hiff q hq).2 h0)) (hh.cut.ne_zero_of_field_eq_zero hq).symm⟩
  have hca : ∀ x, x ∈ IsFlowCut.crossed φ a → 0 ≤ a x → 0 ≤ IsFlowCut.crossTime φ a x :=
    fun x hx hax => not_lt.1 fun hlt => (ha.cut.pos_of_lt hφ (s := 0) (by rwa [hφ.map_zero])
      (neg_pos.2 hlt)).ne' (IsFlowCut.apply_crossTime hx)
  have hch : ∀ x, x ∈ IsFlowCut.crossed φ h → (h x ≤ 0 ↔ 0 ≤ -IsFlowCut.crossTime φ h x) := by
    intro x hx
    have h0 := IsFlowCut.apply_crossTime hx
    refine ⟨fun hle => not_lt.1 fun hlt => hle.not_gt ?_, fun hle => not_lt.1 fun hlt => ?_⟩
    · have := hh.cut.pos_of_lt hφ h0.ge hlt
      rwa [hφ.map_zero] at this
    · rcases hle.eq_or_lt with he | hlt'
      · rw [← he, hφ.map_zero] at h0
        exact hlt.ne' h0
      · exact (hh.cut.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero]; exact hlt.le) hlt').ne' h0
  refine ⟨fun x => if h x ≤ 0 then φ (-IsFlowCut.crossTime φ h x) x else x,
    fun t x => φ (-(t * IsFlowCut.crossTime φ a x)) x,
    ⟨{x | 0 < h x} ∪ IsFlowCut.crossed φ h, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, fun x hax hhx => ?_, fun x hhx t ht => ?_, fun x hax hx => ?_, fun q hq => ?_,
    fun x hax hhx => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (isOpen_lt continuous_const hh.cut.contMDiff.continuous).union
      (isOpen_iff_mem_nhds.2 fun x hx => (hh.cut.contMDiffAt_crossTime hφ hx).1)
  · exact (lt_or_ge 0 (h x)).imp id fun hhx => (hcross x hx hhx).2
  · refine ContinuousAt.continuousWithinAt ?_
    rcases le_or_gt (h x) 0 with hhx | hhx
    · obtain ⟨hU, hc⟩ := hh.cut.contMDiffAt_crossTime hφ (hx.resolve_left hhx.not_gt)
      have h0 : ContinuousAt (fun y => max 0 (-IsFlowCut.crossTime φ h y)) x :=
        continuousAt_const.max hc.continuousAt.neg
      have h1 : ContinuousAt (fun y => φ (max 0 (-IsFlowCut.crossTime φ h y)) y) x :=
        hφ.continuous.continuousAt.comp (h0.prodMk continuousAt_id)
      refine h1.congr (eventually_of_mem hU fun y hy => ?_)
      by_cases hhy : h y ≤ 0
      · simp only [if_pos hhy, max_eq_right ((hch y hy).1 hhy)]
      · simp only [if_neg hhy, max_eq_left (not_le.1 ((hch y hy).not.1 hhy)).le, hφ.map_zero]
    · exact continuousAt_id.congr ((hh.cut.contMDiff.continuous.continuousAt.eventually
        (eventually_gt_nhds hhx)).mono fun y hy => (if_neg (not_le.2 hy)).symm)
  · by_cases hhx : h x ≤ 0
    · simp only [if_pos hhx]
      exact (IsFlowCut.apply_crossTime (hx.resolve_left hhx.not_gt)).ge
    · simp only [if_neg hhx]
      exact (not_le.1 hhx).le
  · by_cases hhx : h x ≤ 0
    · simp only [if_pos hhx]
      have h0 : h (φ (-0) x) = 0 := by rw [neg_zero, hφ.map_zero]; exact hhx.antisymm hx
      rw [hh.cut.crossTime_eq hφ h0, neg_zero, hφ.map_zero]
    · exact if_neg hhx
  · simp only [if_pos hhx]
    exact IsFlowCut.apply_crossTime (hcross x hax hhx).2
  · have h0 : h (φ (-(-t)) x) = 0 := by rwa [neg_neg]
    simp only [if_pos hhx, hh.cut.crossTime_eq hφ h0, neg_neg]
  · by_cases hhx : h x ≤ 0
    · simp only [if_pos hhx] at hx
      rcases ((hch x (hcross x hax hhx).2).1 hhx).eq_or_lt with he | hlt
      · rwa [← he, hφ.map_zero] at hx
      · exact absurd (hx ▸ haw) (ha.cut.pos_of_lt hφ (s := 0) (by rwa [hφ.map_zero]) hlt).ne'
    · simpa only [if_neg hhx] using hx
  · have hc := (ha.cut.contMDiffAt_crossTime hφ (hcross q.2 hq.2.1 hq.2.2).1).2.continuousAt
    exact (hφ.continuous.continuousAt.comp ((continuousAt_fst.mul
      (hc.comp continuousAt_snd)).neg.prodMk continuousAt_snd)).continuousWithinAt
  · simp [hφ.map_zero]
  · simpa using IsFlowCut.apply_crossTime (hcross x hax hhx).1
  · intro h0 t
    have h1 : a (φ (-0) x) = 0 := by rwa [neg_zero, hφ.map_zero]
    simp [ha.cut.crossTime_eq hφ h1, hφ.map_zero]
  · intro t ht
    obtain ⟨hxa, hxh⟩ := hcross x hax hhx
    have h0 := hca x hxa hax
    set c := IsFlowCut.crossTime φ a x
    have hy : h (φ (-(t * c)) x) ≤ 0 := not_lt.1 fun hlt => hhx.not_gt <| by
      rcases (mul_nonneg ht.1 h0).eq_or_lt with he | hlt'
      · rwa [← he, neg_zero, hφ.map_zero] at hlt
      · have := hh.cut.pos_of_lt hφ hlt.le (neg_lt_zero.2 hlt')
        rwa [hφ.map_zero] at this
    refine ⟨?_, hy, ?_⟩
    · show 0 ≤ a (φ (-(t * c)) x)
      rcases (mul_le_of_le_one_left h0 ht.2).eq_or_lt with he | hlt
      · rw [he]
        exact (IsFlowCut.apply_crossTime hxa).ge
      · exact (ha.cut.pos_of_lt hφ (IsFlowCut.apply_crossTime hxa).ge (neg_lt_neg hlt)).le
    · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hhx).symm)
      rw [(hh.cut.crossTime_flow hφ hxh _).2, ← hφ.map_add]
      congr 1
      ring

end FurtherProofs.FloerNaturality

end
