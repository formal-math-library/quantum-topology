/-
Domains of a diagram with a finger as domains of the diagram without it.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BirthEdge
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.OrderCorners
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Basic

/-!
# Domains below a finger

When the finger is pulled back, a periodic domain becomes one of the diagram below: it keeps its
multiplicities above and below both curves, and beside the small bigon, where those on the left and
on the right agree.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.lowerDomain`: the domain below.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.isPeriodicDomain_lowerDomain`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- The β-circles below are the real line. -/
theorem mem_betaSet_lower_iff {a : H.Surface} (ha : a ∈ D.chart.source) :
    a ∈ D.twisted.lower.betaSet ↔ (D.chart a).im = 0 := by
  have hbot : ∀ b, D.twist.bot 0 b = (D.isotopy 1).symm b := fun b => by
    simpa using D.twist_bot 0 b
  rw [TwistedDiagram.betaSet_lower]
  constructor
  · rintro ⟨b, hb, hba⟩
    obtain rfl : (D.isotopy 1).symm b = a := (hbot b).symm.trans hba
    exact D.straight b hb ha
  · intro h
    set b := D.chart.symm ((D.chart a).re + D.profile (D.chart a).re * Complex.I)
    have hb : D.chart b = (D.chart a).re + D.profile (D.chart a).re * Complex.I :=
      D.chart.right_inv (D.mem_target _)
    have hbs : b ∈ D.chart.source := D.chart.map_target (D.mem_target _)
    have hbβ : b ∈ H.betaSet := by
      rw [D.symm_mem_betaSet_iff]
      simp
    have hs : (D.isotopy 1).symm b ∈ D.chart.source := by
      by_contra h1
      have h2 := D.isotopy_of_notMem 1 _ fun h3 => h1 (D.disc_subset h3)
      rw [Diffeomorph.apply_symm_apply] at h2
      exact h1 (h2 ▸ hbs)
    refine ⟨b, hbβ, (hbot b).trans <| D.chart.injOn hs ha
      (Complex.ext ?_ ((D.straight b hbβ hs).trans h.symm))⟩
    rw [← D.re_isotopy 1 _ hs, Diffeomorph.apply_symm_apply, hb]
    simp

/-- Off the disc they are those above. -/
theorem mem_betaSet_lower_iff_of_notMem {a : H.Surface} (ha : a ∉ D.disc) :
    a ∈ D.twisted.lower.betaSet ↔ a ∈ H.betaSet := by
  rw [TwistedDiagram.betaSet_lower]
  exact D.twist.bot.mem_image_iff ha

section Domain

variable {n : H.Surface → ℤ}

/-- **The corners at the two crossings of a finger.** -/
theorem IsFinger.corner_eq_zero (hD : D.IsFinger) (h : H.IsPeriodicDomain n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : n D.above + n D.below = n D.inside + n (D.beside s) := by
  obtain ⟨e, he, rfl⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) = s := by
    rcases hs with rfl | rfl
    exacts [⟨1, .inl rfl, by norm_num⟩, ⟨-1, .inr rfl, by norm_num⟩]
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hD.exists_quarterSums he
  have hp := hax _ hΨ.mem_source
  rw [hΨ.map_self] at hp
  have h0 := h.2.2 _ ⟨hp.1.2 rfl, hp.2.2 rfl⟩ _
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
    (quadrantPoint (CornerChart.onUniv Ψ)) fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
  have h1 := (hsum n fun a ha b hb =>
    h.1 a ⟨mem_univ _, ha⟩ b (by rwa [← compl_eq_univ_sdiff])).2
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h0
  simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at h0
  rw [CornerChart.alternatingSum] at h1
  rcases he with rfl | rfl <;> push_cast at h1 ⊢ <;> linarith

variable (D n) in
open Classical in
/-- The domain below: in the disc only the height of a point counts. -/
def lowerDomain (a : H.Surface) : ℤ :=
  if a ∈ D.chart.source then
    if 1 < (D.chart a).im then n D.above
    else if 0 < (D.chart a).im then n (D.beside 1) else n D.below
  else n a

variable (h : H.IsPeriodicDomain n)
include h

omit D in
/-- A periodic domain is constant on the regions. -/
theorem eq_on_regions : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a :=
  fun a ha b hb => h.1 a ⟨mem_univ _, ha⟩ b (by rwa [← compl_eq_univ_sdiff])

/-- Off the box and the curves the domain below is that above. -/
theorem IsFinger.lowerDomain_eq (hD : D.IsFinger) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet)
    (had : a ∉ D.disc) : D.lowerDomain n a = n a := by
  have hn := eq_on_regions h
  by_cases hs : a ∈ D.chart.source
  swap
  · exact if_neg hs
  have hα : (D.chart a).im ≠ 1 := fun h => ha (.inl ((D.mem_alphaSet_iff a hs).2 h))
  have hβ : (D.chart a).im ≠ D.profile (D.chart a).re := fun h =>
    ha (.inr ((D.mem_betaSet_iff a hs).2 h))
  have hbox : ¬(|(D.chart a).re| ≤ D.size ∧ |(D.chart a).im| ≤ D.size) := fun h =>
    had ⟨_, h, D.chart.left_inv hs⟩
  have hsize := D.one_lt_size
  rw [lowerDomain, if_pos hs]
  conv_rhs => rw [← D.chart.left_inv hs]
  rcases le_or_gt |(D.chart a).re| D.size with h | h'
  · have h1 := lt_abs.1 (not_le.1 fun h1 => hbox ⟨h, h1⟩)
    have h2 := abs_lt.1 (D.abs_profile_lt _ h)
    rcases h1 with h1 | h1
    · rw [if_pos (by linarith), hD.apply_above hn ⟨by linarith, by linarith⟩]
    · rw [if_neg (by linarith), if_neg (by linarith), hD.apply_below hn ⟨by linarith, by linarith⟩]
  · rw [D.profile_eq_zero h'] at hβ
    split_ifs with h1 h2
    · rw [hD.apply_above hn ⟨h1, by rw [D.profile_eq_zero h']; linarith⟩]
    · have h3 : (D.chart a).im < 1 := (not_lt.1 h1).lt_of_ne hα
      rcases lt_abs.1 h' with h4 | h4
      · rw [hD.apply_beside hn (.inl rfl) ⟨by linarith, by rwa [D.profile_eq_zero h'], h3⟩]
      · rw [hD.apply_beside hn (.inr rfl) ⟨by linarith, by rwa [D.profile_eq_zero h'], h3⟩]
        linarith [hD.corner_eq_zero h (.inl rfl), hD.corner_eq_zero h (.inr rfl)]
    · have h3 : (D.chart a).im < 0 := (not_lt.1 h2).lt_of_ne hβ
      rw [hD.apply_below hn ⟨by linarith, by rwa [D.profile_eq_zero h']⟩]

/-- **A periodic domain gives one below.** -/
theorem IsFinger.isPeriodicDomain_lowerDomain (hD : D.IsFinger) :
    D.twisted.lower.IsPeriodicDomain (D.lowerDomain n) := by
  have := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  refine isPeriodicDomain_of_isSplit (fun p => ?_) fun a ha =>
    (if_neg fun hs => disjoint_left.1 D.disjoint_source hs
      (DomainFiniteness.baseRay_subset H ha).1).trans (h.2.1 a ha)
  by_cases hp : p ∈ D.chart.source
  · refine ⟨D.chart.source, D.chart.open_source, hp,
      fun a => if 0 < (D.chart a).im - 1 then n D.above - n (D.beside 1) else 0,
      fun a => if 0 < (D.chart a).im then n (D.beside 1) else n D.below, ?_, ?_, ?_⟩
    · exact continuousOn_ite_pos ((Complex.continuous_im.comp_continuousOn
        (D.chart.continuousOn.mono sdiff_subset)).sub continuousOn_const)
        (fun a ha h => ha.2 ((D.mem_alphaSet_iff a ha.1).2 (sub_eq_zero.1 h))) _ _
    · exact continuousOn_ite_pos (Complex.continuous_im.comp_continuousOn
        (D.chart.continuousOn.mono sdiff_subset))
        (fun a ha h => ha.2 ((mem_betaSet_lower_iff ha.1).2 h)) _ _
    · intro a ha
      refine (if_pos ha.1).trans ?_
      dsimp only
      split_ifs <;> linarith
  · obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := isSplit_of_isPeriodicDomain
      (DomainFiniteness.isClosed_alphaSet H) (DomainFiniteness.isClosed_betaSet H)
      (fun q hq => by
        obtain ⟨Ψ, hΨ, hax⟩ := FloerTheory.BorderedPairing.exists_straightening H hq
        exact ⟨_, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax⟩)
      h p
    refine ⟨U \ D.disc, hU.sdiff D.isClosed_disc, ⟨hpU, fun h => hp (D.disc_subset h)⟩, f, g,
      hf.mono fun a ha => ⟨ha.1.1, ha.2⟩,
      hg.mono fun a ha => ⟨ha.1.1, fun h => ha.2 ((mem_betaSet_lower_iff_of_notMem ha.1.2).2 h)⟩,
      fun a ha => ?_⟩
    have ha' : a ∉ H.alphaSet ∪ H.betaSet := fun h =>
      ha.2 (h.imp id (mem_betaSet_lower_iff_of_notMem ha.1.2).2)
    rw [hD.lowerDomain_eq h ha' ha.1.2]
    exact hfg a ⟨ha.1.1, ha'⟩

end Domain

end BorderedFloer.Isotopy.BirthDisc
