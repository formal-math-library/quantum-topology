/-
The boxes along a component and the box of a handle slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.ThinBoxes

/-!
# The boxes along a component in the box of a handle slide

A component over which another one slides runs through the box of the slide once.  So thin boxes
along the arcs of the component meet the box of the slide only near its two ends.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.eq_or_eq_of_drawn_eq`: the parameters
  of the tube in the box of the slide.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.IsArcs.exists_box`: the
  boxes meet the box of the slide only near their ends.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide FurtherNotions.KirbyCable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

/-- In the box of the slide the parameter of the tube is near `0` or near `1`. -/
theorem eq_or_eq_of_drawn_eq {q c : ℝ × ℝ × ℝ} (hq : q ∈ S.free) (hc : c ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h : S.drawn q = slidePoint S.centre S.scale c) :
    q.2.2 = 1 / 4 * (c.2.2 - 1 / 2) ∨ q.2.2 = 1 / 4 * (c.2.2 - 1 / 2) + 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hc
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  have hz : slideTube (5 / 11 * (slidePlane c).im, 1 / 2 - 2 * (slidePlane c).re) =
      slidePlane c := by
    rw [slideTube_of_abs_le (abs_le.2 ⟨?_, ?_⟩) ?_ ?_]
    · exact (congrArg₂ (fun a b : ℝ => (a : ℂ) + b * Complex.I) (by ring) (by ring)).trans
        (Complex.re_add_im _)
    all_goals simp only [slidePlane]; linarith
  have hy : (slidePlane c, c.1 - 1 / 2) ∈ slideBox := by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp only [slidePlane] <;>
      linarith
  obtain ⟨_, h7⟩ := S.mem_trace _ hy
  obtain ⟨_, h8⟩ := drawn_mem_trace hq
  have e : S.piece (slideTube (q.2.2, 3 / 4 - q.2.1), q.1) = S.piece (slidePlane c, c.1 - 1 / 2) :=
    h8.symm.trans (Eq.trans (congrArg V.region.toFront (Subtype.ext h)) h7)
  have h9 : slideTube (q.2.2, 3 / 4 - q.2.1) = slidePlane c := by
    refine congrArg Prod.fst (S.isPiece.injOn (mem_wideThick.2 ⟨slideTube_mem _, ?_⟩)
      (mem_wideThick.2 ⟨hz ▸ slideTube_mem _, ?_⟩) e)
    · exact hq.1.trans one_lt_two
    · exact hy.2.2.trans_lt one_lt_two
  obtain ⟨-, n, hn⟩ := slideTube_eq_slideTube (hz.trans h9.symm)
  replace hn : q.2.2 = 1 / 4 * (c.2.2 - 1 / 2) + n := hn.trans (by simp only [slidePlane]; ring)
  obtain ⟨h10, h11⟩ := hq.2.2.1
  have h12 : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
  have h13 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact .inl (by simpa using hn)
  · exact .inr (by simpa using hn)

namespace Crossings

variable {C : S.Crossings} {r a b : AttachingMap → Bool → ℝ}
  {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ}

/-- **Thin boxes along the arcs meet the box of the slide only near their ends.** -/
theorem IsArcs.exists_box (hL : C.IsArcs r a b L) : ∀ᶠ ε in 𝓝[>] 0, ∀ Ψ, C.IsThin L ε Ψ →
    ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ S.box '' Icc 0 1 →
      ∃ d, q ∈ endPart d ∧ C.side (k, d) = .inr (!d) := by
  have hcpt : ∀ e, IsCompact (Icc (0 : ℝ) 1 ×ˢ endHeights e) := fun e => by
    cases e <;> exact isCompact_Icc.prod isCompact_Icc
  have hfst : ∀ i : Fin C.count, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, 1 / 8 < L i.succ (ε * (x - 1 / 2), w) := fun i => by
    refine eventually_thin (isCompact_Icc.prod isCompact_singleton)
      ((isOpen_lt continuous_const (hL.contDiff _).continuous).mem_nhdsSet.2 ?_)
    rintro ⟨_, y, _⟩ ⟨rfl, hy, rfl⟩
    exact lt_trans (by linarith [(C.isCrossing i).lower_mem.1, (C.crossing_mem i hy).1.1])
      (hL.crossing_lt le_rfl hy ⟨le_rfl, zero_le_one⟩)
  have hlast : ∀ i : Fin C.count, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}, L i.castSucc (ε * (x - 1 / 2), w) < 7 / 8 := fun i => by
    refine eventually_thin (isCompact_Icc.prod isCompact_singleton)
      ((isOpen_lt (hL.contDiff _).continuous continuous_const).mem_nhdsSet.2 ?_)
    rintro ⟨_, y, _⟩ ⟨rfl, hy, rfl⟩
    exact (hL.lt_crossing le_rfl hy ⟨zero_le_one, le_rfl⟩).trans
      (by linarith [(C.isCrossing i).upper_mem.2, (C.crossing_mem i hy).1.2])
  have hend : ∀ x : Fin (C.count + 1) × Bool, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ endHeights x.2,
        toCube V.height (S.drawn (ε * (y - 1 / 2), w.1, L x.1 (ε * (y - 1 / 2), w))) =
          C.endChart r a b x (ε * (y - 1 / 2), w) := fun x =>
    eventually_thin (hcpt x.2) (hL.eq_end x)
  filter_upwards [eventually_all.2 hend, eventually_all.2 hfst, eventually_all.2 hlast]
    with ε h1 h2 h3 Ψ hΨ k q hq hqb
  obtain ⟨x, y, z⟩ := q
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1, hq.2.1⟩
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2.1, hq.2.2.1⟩
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨hq.1.2.2, hq.2.2.2⟩
  have hfree : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, thin L k ε (x, y, z) ∈ S.free := fun k z hz =>
    hΨ.mem_free k _ ⟨⟨hx.1, hy.1, hz.1⟩, hx.2, hy.2, hz.2⟩
  have hmono : ∀ k, StrictMonoOn (fun z => L k (ε * (x - 1 / 2), y, z)) (Icc 0 1) := fun k =>
    strictMonoOn_last (hL.contDiff k) fun z hz =>
      hΨ.deriv_pos k (x, y, z) ⟨⟨hx.1, hy.1, hz.1⟩, hx.2, hy.2, hz.2⟩
  -- the ends of the box of the slide
  have hside : ∀ u ∈ Icc (0 : ℝ) 1,
      ((ε * (x - 1 / 2) + 1 / 2, 3 / 8 + y / 2, u) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    intro u hu
    have h4 := mul_nonneg hΨ.pos.le hx.1
    have h5 := mul_nonneg hΨ.pos.le (sub_nonneg.2 hx.2)
    exact ⟨⟨by show (0 : ℝ) ≤ _; linarith [hΨ.le], by show (0 : ℝ) ≤ _; linarith [hy.1], hu.1⟩,
      by show _ ≤ (1 : ℝ); linarith [hΨ.le], by show _ ≤ (1 : ℝ); linarith [hy.2], hu.2⟩
  have hl : L 0 (ε * (x - 1 / 2), y, 1 / 3) = 1 / 8 := by
    have h4 := h1 (0, false) x hx (y, 1 / 3) ⟨hy, by norm_num [endHeights]⟩
    have h5 : C.endChart r a b (0, false) (ε * (x - 1 / 2), y, 1 / 3) =
        S.box (ε * (x - 1 / 2) + 1 / 2, 3 / 8 + y / 2, 1) := by
      refine congrArg S.box (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [side, endPlace, endWidth, sideUp, depthScale, level, outward, endMap] <;> ring
    have h6 := hfree 0 (1 / 3) (by norm_num)
    have h7 := h6.2.2.1.2
    have h8 := eq_or_eq_of_drawn_eq h6 (hside 1 (by simp)) (injective_toCube V (h4.trans h5))
    simp only [thin] at h7 h8
    obtain h8 | h8 := h8 <;> linarith
  have hr : L (Fin.last _) (ε * (x - 1 / 2), y, 2 / 3) = 7 / 8 := by
    have h4 := h1 (Fin.last _, true) x hx (y, 2 / 3) ⟨hy, by norm_num [endHeights]⟩
    have h5 : C.endChart r a b (Fin.last _, true) (ε * (x - 1 / 2), y, 2 / 3) =
        S.box (ε * (x - 1 / 2) + 1 / 2, 3 / 8 + y / 2, 0) := by
      simp only [endChart, side, Fin.lastCases_last]
      refine congrArg S.box (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [endPlace, endWidth, sideUp, depthScale, level, outward, endMap] <;> ring
    have h6 := hfree (Fin.last _) (2 / 3) (by norm_num)
    have h7 := h6.2.2.1.1
    have h8 := eq_or_eq_of_drawn_eq h6 (hside 0 (by simp)) (injective_toCube V (h4.trans h5))
    simp only [thin] at h7 h8
    obtain h8 | h8 := h8 <;> linarith
  obtain ⟨c, hc, hcq⟩ := hqb
  rw [(hΨ.eq k _ hq).self_of_nhds] at hcq
  have hc2 : c.2.2 ∈ Icc (0 : ℝ) 1 := ⟨hc.1.2.2, hc.2.2.2⟩
  obtain h | h := eq_or_eq_of_drawn_eq (hfree k z hz) hc (injective_toCube V hcq).symm
  · simp only [thin] at h
    obtain rfl : k = 0 := by
      by_contra hk
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hk
      have h4 := h2 i x hx (y, 0) ⟨hy, rfl⟩
      have h5 := (hmono i.succ).monotoneOn ⟨le_rfl, zero_le_one⟩ hz hz.1
      linarith [hc2.2]
    refine ⟨false, ⟨hq, ?_⟩, rfl⟩
    have h4 : z ≤ 1 / 3 := (hmono 0).le_iff_le hz (by norm_num) |>.1 (by linarith [hc2.2])
    simpa [outward, level] using h4
  · simp only [thin] at h
    obtain rfl : k = Fin.last _ := by
      by_contra hk
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hk
      have h4 := h3 i x hx (y, 1) ⟨hy, rfl⟩
      have h5 := (hmono i.castSucc).monotoneOn hz ⟨zero_le_one, le_rfl⟩ hz.2
      linarith [hc2.1]
    refine ⟨true, ⟨hq, ?_⟩, by simp [side]⟩
    have h4 : 2 / 3 ≤ z :=
      (hmono (Fin.last _)).le_iff_le (by norm_num) hz |>.1 (by linarith [hc2.1])
    norm_num [outward, level]
    linarith

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
