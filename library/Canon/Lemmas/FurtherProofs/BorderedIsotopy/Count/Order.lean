/-
Domains of moving curves order the generators.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.ChordDomain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.OrderLower

/-!
# The order of the generators at a birth

The domain of a moving curve without chords vanishes near the puncture and is not negative off the
disc of the birth.  If the diagram below is provincially admissible, no such domain other than zero
leads from a generator to itself, so a height on the generators that do not pass through the first
crossing of the finger increases along them.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.eq_zero_of_isPeriodicDomain`: no way round.
* `BorderedFloer.Isotopy.BirthDisc.IsFinger.exists_height`: the height.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y w : H.Generator} {n n' : H.Surface → ℤ}
  {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- Domains with corners and chords add. -/
theorem IsChordDomain.add (h : IsChordDomain H x w n ρs) (h' : IsChordDomain H w y n' σs) :
    IsChordDomain H x y (n + n') (ρs ++ σs) where
  eq_on_regions a ha b hb := by simp [h.eq_on_regions a ha b hb, h'.eq_on_regions a ha b hb]
  lt_of_mem ρ hρ := (List.mem_append.1 hρ).elim (h.lt_of_mem ρ) (h'.lt_of_mem ρ)
  eq_chordCount s hs t ht hoff := by
    rw [Pi.add_apply, h.eq_chordCount s hs t ht hoff, h'.eq_chordCount s hs t ht hoff]
    simp [EastInfinity.chordCount]
  corners := h.corners.add h'.eq_on_regions h'.corners

/-- The zero domain leads from a generator to itself. -/
theorem IsChordDomain.zero (x : H.Generator) : IsChordDomain H x x 0 [] where
  eq_on_regions _ _ _ _ := rfl
  lt_of_mem _ hρ := absurd hρ List.not_mem_nil
  eq_chordCount _ _ _ _ _ := rfl
  corners p hp := by
    obtain ⟨Ψ, hΨ, hax⟩ := FloerTheory.BorderedPairing.exists_straightening H hp
    exact ⟨Ψ, hΨ, hax, by simp [CornerChart.alternatingSum]⟩

/-- Without chords a domain vanishes near the puncture. -/
theorem IsChordDomain.eq_zero_of_mem_endChart (h : IsChordDomain H x y n []) {a : H.Surface}
    (ha : a ∈ H.endChart.source \ H.alphaSet) : n a = 0 := by
  obtain ⟨s, t, hs, ht, rfl, hoff⟩ :=
    EastInfinity.exists_polar ha.1 fun e => ha.2 (e ▸ Or.inl (Or.inl rfl))
  rw [h.eq_chordCount s hs t ht (hoff ha.2)]
  rfl

/-- Generators with a domain between them that vanishes off the curves agree. -/
theorem IsChordDomain.eq_of_eq_zero (h : IsChordDomain H x y n ρs)
    (h0 : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = 0) : x = y := by
  have key : ∀ p ∈ H.alphaSet ∩ H.betaSet, p ∈ x.1 ↔ p ∈ y.1 := fun p hp => by
    obtain ⟨Ψ, hΨ, hax, he⟩ := h.corners p hp
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hq : ∀ j, n (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := fun j =>
      h0 _ (hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
    simp only [CornerChart.alternatingSum, hq, sub_self, add_zero] at he
    by_cases hx : p ∈ x.1 <;> by_cases hy : p ∈ y.1
    · exact iff_of_true hx hy
    · rw [indicator_of_mem hx, indicator_of_notMem hy] at he
      simp at he
    · rw [indicator_of_notMem hx, indicator_of_mem hy] at he
      simp at he
    · exact iff_of_false hx hy
  exact Subtype.ext (Set.ext fun p =>
    ⟨fun hp => (key p ⟨(x.2.1 hp).1.1, (x.2.1 hp).2⟩).1 hp,
      fun hp => (key p ⟨(y.2.1 hp).1.1, (y.2.1 hp).2⟩).2 hp⟩)

namespace Isotopy.BirthDisc

variable {D : BirthDisc H}

/-- The parts of the disc other than the small bigon go on outside it. -/
private theorem IsFinger.of_far (hD : D.IsFinger) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) {P : ℤ → Prop}
    (hP : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, P (n a)) :
    P (n D.above) ∧ P (n D.below) ∧ ∀ s : ℝ, s = 1 ∨ s = -1 → P (n (D.beside s)) := by
  have hsize := D.one_lt_size
  have key : ∀ s t : ℝ, (s = 1 ∨ s = -1) → t ≠ 0 → t ≠ 1 → ∃ z : ℂ, 0 < s * z.re ∧ z.im = t ∧
      D.profile z.re = 0 ∧ P (n (D.chart.symm z)) := by
    intro s t hs h0 h1
    have hlt : D.size < |s * (D.size + 1)| := by
      rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul,
        abs_of_pos (by linarith)]
      linarith
    have hp := D.profile_eq_zero hlt
    refine ⟨⟨s * (D.size + 1), t⟩, by rcases hs with rfl | rfl <;> norm_num <;> linarith, rfl, hp,
      hP _ ?_⟩
    rintro ((h | h) | ⟨z, hz, e⟩)
    · exact h1 ((D.symm_mem_alphaSet_iff _).1 h)
    · exact h0 (((D.symm_mem_betaSet_iff _).1 h).trans hp)
    · rw [D.chart.symm.injOn (D.mem_target _) (D.mem_target _) e] at hz
      exact absurd (hlt.trans_le hz.1) (lt_irrefl _)
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · obtain ⟨z, -, h2, h3, h4⟩ := key 1 2 (.inl rfl) (by norm_num) (by norm_num)
    rwa [hD.apply_above hn (by rw [h2, h3]; norm_num)] at h4
  · obtain ⟨z, -, h2, h3, h4⟩ := key 1 (-1) (.inl rfl) (by norm_num) (by norm_num)
    rwa [hD.apply_below hn (by rw [h2, h3]; norm_num)] at h4
  · obtain ⟨z, h1, h2, h3, h4⟩ := key s (1 / 2) hs (by norm_num) (by norm_num)
    rwa [hD.apply_beside hn hs ⟨h1, by rw [h2, h3]; norm_num⟩] at h4

/-- A domain that vanishes off the disc and in the small bigon is zero. -/
private theorem IsFinger.eq_zero_of_far (hD : D.IsFinger) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (h0 : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, n a = 0)
    (hB : n D.above + n D.below = n D.inside + n (D.beside (-1))) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : n a = 0 := by
  obtain ⟨hT, hU, hS⟩ := hD.of_far hn (P := fun m => m = 0) h0
  rw [hT, hU, hS _ (.inr rfl)] at hB
  by_cases hs : a ∈ D.chart.source
  swap
  · exact h0 a fun h => h.elim ha fun h => hs (D.disc_subset h)
  have hα : (D.chart a).im ≠ 1 := fun h => ha (.inl ((D.mem_alphaSet_iff a hs).2 h))
  have hβ : (D.chart a).im ≠ D.profile (D.chart a).re := fun h =>
    ha (.inr ((D.mem_betaSet_iff a hs).2 h))
  rw [← D.chart.left_inv hs]
  rcases lt_or_gt_of_ne hα with h1 | h1 <;> rcases lt_or_gt_of_ne hβ with h2 | h2
  · rw [hD.apply_below hn ⟨h1, h2⟩, hU]
  · rcases lt_trichotomy (D.chart a).re 0 with h3 | h3 | h3
    · rw [hD.apply_beside hn (.inr rfl) ⟨by linarith, h2, h1⟩, hS _ (.inr rfl)]
    · have h4 := hD.profile_eq 0 (by norm_num)
      rw [h3] at h2
      linarith
    · rw [hD.apply_beside hn (.inl rfl) ⟨by linarith, h2, h1⟩, hS _ (.inl rfl)]
  · rw [hD.apply_inside hn ⟨h1, h2⟩]
    linarith
  · rw [hD.apply_above hn ⟨h1, h2⟩, hT]

/-- **No way round.**  The periodic domains that vanish near the puncture and are not negative off
the disc vanish. -/
theorem IsFinger.eq_zero_of_isPeriodicDomain (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) (h : H.IsPeriodicDomain n)
    (hend : ∀ a ∈ H.endChart.source \ H.alphaSet, n a = 0)
    (hpos : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n a) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : n a = 0 := by
  have hn := eq_on_regions h
  obtain ⟨hT, hU, hS⟩ := hD.of_far hn (P := fun m => 0 ≤ m) hpos
  refine hD.eq_zero_of_far hn (fun b hb => ?_) (hD.corner_eq_zero h (.inr rfl)) ha
  have hb' : b ∉ H.alphaSet ∪ H.betaSet ∧ b ∉ D.disc := not_or.1 hb
  have key := hadm _ (hD.isPeriodicDomain_lowerDomain h) (fun b hb => ?_) (fun b hb => ?_) b
    fun h' => hb'.1 (h'.imp id (mem_betaSet_lower_iff_of_notMem hb'.2).1)
  · rwa [hD.lowerDomain_eq h hb'.1 hb'.2] at key
  · exact (if_neg fun h => disjoint_left.1 D.disjoint_source h hb.1).trans (hend b hb)
  · by_cases hs : b ∈ D.chart.source
    · refine le_of_le_of_eq ?_ (if_pos hs).symm
      split_ifs
      exacts [hT, hS 1 (.inl rfl), hU]
    · have hbd : b ∉ D.disc := fun h' => hs (D.disc_subset h')
      exact (hpos b fun h' => h'.elim
        (fun h' => hb (h'.imp id (mem_betaSet_lower_iff_of_notMem hbd).2)) hbd).trans_eq
          (if_neg hs).symm

/-- Only the zero domain leads from a generator to itself. -/
theorem IsFinger.eq_zero_of_isChordDomain (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) (h : IsChordDomain H x x n [])
    (hpos : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n a) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : n a = 0 := by
  have hper := (IsChordDomain.zero x).isPeriodicDomain_sub h
  rw [sub_zero] at hper
  exact hD.eq_zero_of_isPeriodicDomain hadm hper (fun b hb => h.eq_zero_of_mem_endChart hb) hpos ha

/-- The corner of a domain at a crossing of the finger. -/
theorem IsFinger.corner_eq (hD : D.IsFinger) (h : IsChordDomain H x y n ρs) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : s * (n D.above + n D.below - n D.inside - n (D.beside s)) =
      x.1.indicator 1 (D.corner s) - y.1.indicator 1 (D.corner s) := by
  have hn := h.eq_on_regions
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hD.exists_quarterSums hs
  have hp := hax _ hΨ.mem_source
  rw [hΨ.map_self] at hp
  obtain ⟨Ψ', hΨ', hax', he⟩ := h.corners _ ⟨hp.1.2 rfl, hp.2.2 rfl⟩
  rw [← (hsum n hn).2, ← he]
  exact CornerChart.alternatingSum_eq_of_isStraightening hn one_ne_zero one_ne_zero hΨ hΨ' hax hax'

/-- Domains there and back join a generator to itself. -/
theorem IsFinger.eq_of_isChordDomain (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) (h : IsChordDomain H x y n [])
    (hpos : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n a) (h' : IsChordDomain H y x n' [])
    (hpos' : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n' a) (hx : D.corner (-1) ∉ x.1)
    (hy : D.corner (-1) ∉ y.1) : x = y := by
  refine h.eq_of_eq_zero fun a ha => hD.eq_zero_of_far h.eq_on_regions (fun b hb => ?_) ?_ ha
  · have h1 := hD.eq_zero_of_isChordDomain hadm (h.add h')
      (fun b hb => add_nonneg (hpos b hb) (hpos' b hb)) fun h1 => hb (.inl h1)
    have h2 := hpos b hb
    have h3 := hpos' b hb
    rw [Pi.add_apply] at h1
    omega
  · have hB := hD.corner_eq h (.inr rfl)
    push_cast at hB
    rw [indicator_of_notMem hx, indicator_of_notMem hy] at hB
    linarith

/-- **A height on the generators off the first crossing.** -/
theorem IsFinger.exists_height (hD : D.IsFinger)
    (hadm : D.twisted.lower.IsProvinciallyAdmissible) :
    ∃ r : H.Generator → ℝ, ∀ x y n, D.corner (-1) ∉ x.1 → D.corner (-1) ∉ y.1 → x ≠ y →
      IsChordDomain H x y n [] → (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n a) → r x < r y := by
  classical
  have := finite_generators (H := H)
  have := Fintype.ofFinite H.Generator
  set R : H.Generator → H.Generator → Prop := fun x y =>
    D.corner (-1) ∉ x.1 ∧ D.corner (-1) ∉ y.1 ∧ x ≠ y ∧ ∃ n, IsChordDomain H x y n [] ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.disc, 0 ≤ n a
  have htrans : ∀ {x y w}, R x y → R y w → R x w := by
    rintro x y w ⟨hx, hy, hxy, n, h, hpos⟩ ⟨-, hw, -, n', h', hpos'⟩
    exact ⟨hx, hw, fun e => hxy (hD.eq_of_isChordDomain hadm h hpos (e ▸ h') hpos' hx hy), _,
      h.add h', fun b hb => add_nonneg (hpos b hb) (hpos' b hb)⟩
  refine ⟨fun y => ((Finset.univ.filter fun x => R x y).card : ℝ),
    fun x y n hx hy hxy h hpos => ?_⟩
  have hR : R x y := ⟨hx, hy, hxy, n, h, hpos⟩
  refine Nat.cast_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2
    ⟨x, by simpa using hR, fun h => ((Finset.mem_filter.1 h).2).2.2.1 rfl⟩))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact htrans hw hR

end Isotopy.BirthDisc

end BorderedFloer
