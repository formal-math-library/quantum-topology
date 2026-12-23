/-
The domain of the small bigon of a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingPairs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.Order

/-!
# The small bigon

The small bigon leads from the generators through the first crossing of a finger to those through
the second one.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.bigon`, `BorderedFloer.Isotopy.BirthDisc.bigonDomain`: the bigon
  and its domain.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.isChordDomain_bigonDomain`: its corners.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

variable (D) in
/-- The small bigon: the points of the disc between the line of the α-curves and the β-circles. -/
def bigon : Set H.Surface := D.chart.symm '' {z | 1 < z.im ∧ z.im < D.profile z.re}

variable (D) in
/-- Its domain. -/
def bigonDomain : H.Surface → ℤ := D.bigon.indicator 1

/-- Points of the plane in the bigon. -/
theorem symm_mem_bigon_iff (z : ℂ) :
    D.chart.symm z ∈ D.bigon ↔ 1 < z.im ∧ z.im < D.profile z.re :=
  ⟨fun ⟨_, hw, e⟩ => D.chart.symm.injOn (D.mem_target _) (D.mem_target _) e ▸ hw,
    fun h => ⟨z, h, rfl⟩⟩

/-- The bigon is the part between the line and the parabola. -/
theorem IsFinger.bigon_eq (hD : D.IsFinger) : D.bigon =
    D.chart.symm '' {z | z.re ∈ Ioo (-1 : ℝ) 1 ∧ 1 < z.im ∧ z.im < 2 - z.re ^ 2} := by
  refine congrArg (D.chart.symm '' ·) (Subset.antisymm (fun z hz => ?_) fun z hz => ⟨hz.2.1, ?_⟩)
  · have h1 : z.re ^ 2 < 1 := lt_of_not_ge fun h => by
      rcases h.eq_or_lt with h | h
      · linarith [hD.profile_eq z.re (by rw [← h]; norm_num), hz.1, hz.2]
      · linarith [hD.profile_lt _ h, hz.1, hz.2]
    exact ⟨abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1), hz.1,
      hz.2.trans_eq (hD.profile_eq _ (by linarith))⟩
  · exact hz.2.2.trans_eq (hD.profile_eq _ (by nlinarith [hz.1.1, hz.1.2])).symm

/-- The bigon lies in the disc. -/
theorem IsFinger.bigon_subset (hD : D.IsFinger) : D.bigon ⊆ D.disc := by
  rintro _ ⟨z, hz, rfl⟩
  have hre : z.re ^ 2 ≤ 1 := not_lt.1 fun h => by linarith [hD.profile_lt _ h, hz.1, hz.2]
  have h1 : |z.re| ≤ D.size := ((sq_le_one_iff_abs_le_one _).1 hre).trans D.one_lt_size.le
  have h2 := abs_lt.1 (D.abs_profile_lt _ h1)
  exact ⟨z, ⟨h1, abs_le.2 ⟨by linarith [hz.1, D.one_lt_size], by linarith [hz.2]⟩⟩, rfl⟩

/-- Its domain is constant on the regions. -/
theorem IsFinger.bigonDomain_eq_on_regions (hD : D.IsFinger) : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, D.bigonDomain b = D.bigonDomain a := by
  have hcont : ContinuousOn D.bigonDomain (H.alphaSet ∪ H.betaSet)ᶜ := by
    intro a ha
    by_cases hs : a ∈ D.chart.source
    · have hc := D.chart.continuousAt hs
      have him : ContinuousAt (fun b => (D.chart b).im) a :=
        Complex.continuous_im.continuousAt.comp hc
      have hf : ContinuousAt (fun b => D.profile (D.chart b).re) a :=
        (D.contDiff_profile.continuous.comp Complex.continuous_re).continuousAt.comp hc
      have hmem : ∀ᶠ b in 𝓝 a, b ∈ D.chart.source := D.chart.open_source.mem_nhds hs
      have hα : (D.chart a).im ≠ 1 := fun h => ha (.inl ((D.mem_alphaSet_iff a hs).2 h))
      have hβ : (D.chart a).im ≠ D.profile (D.chart a).re := fun h =>
        ha (.inr ((D.mem_betaSet_iff a hs).2 h))
      have hiff : ∀ b ∈ D.chart.source,
          b ∈ D.bigon ↔ 1 < (D.chart b).im ∧ (D.chart b).im < D.profile (D.chart b).re :=
        fun b hb => by rw [← symm_mem_bigon_iff, D.chart.left_inv hb]
      have key : ∀ᶠ b in 𝓝 a, (b ∈ D.bigon ↔ a ∈ D.bigon) := by
        have h1 : ∀ᶠ b in 𝓝 a, (1 < (D.chart b).im ↔ 1 < (D.chart a).im) := by
          rcases lt_or_gt_of_ne hα with h | h
          · filter_upwards [him.eventually (eventually_lt_nhds h)] with b hb
            exact iff_of_false hb.asymm h.asymm
          · filter_upwards [him.eventually (eventually_gt_nhds h)] with b hb
            exact iff_of_true hb h
        have h2 : ∀ᶠ b in 𝓝 a, ((D.chart b).im < D.profile (D.chart b).re ↔
            (D.chart a).im < D.profile (D.chart a).re) := by
          rcases lt_or_gt_of_ne hβ with h | h
          · filter_upwards [him.eventually_lt hf h] with b hb
            exact iff_of_true hb h
          · filter_upwards [hf.eventually_lt him h] with b hb
            exact iff_of_false hb.asymm h.asymm
        filter_upwards [hmem, h1, h2] with b hb h3 h4
        rw [hiff b hb, hiff a hs, h3, h4]
      refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := D.bigonDomain a)).congr ?_)
      filter_upwards [key] with b hb
      by_cases h : a ∈ D.bigon
      · exact (indicator_of_mem h 1).trans (indicator_of_mem (hb.2 h) 1).symm
      · exact (indicator_of_notMem h 1).trans (indicator_of_notMem (fun h' => h (hb.1 h')) 1).symm
    · refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℤ))).congr ?_)
      filter_upwards [D.isClosed_disc.isOpen_compl.mem_nhds fun h => hs (D.disc_subset h)] with b hb
      exact (indicator_of_notMem (fun h => hb (hD.bigon_subset h)) _).symm
  exact fun a ha b hb => eq_of_continuousOn_of_isPreconnected hcont
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hb
    (mem_connectedComponentIn ha)

/-- Its values at the points of the parts of the disc. -/
theorem IsFinger.bigonDomain_apply (hD : D.IsFinger) :
    D.bigonDomain D.inside = 1 ∧ D.bigonDomain D.above = 0 ∧ D.bigonDomain D.below = 0 ∧
      ∀ s, D.bigonDomain (D.beside s) = 0 := by
  have h0 := hD.profile_eq 0 (by norm_num)
  have hout : ∀ z : ℂ, ¬(1 < z.im ∧ z.im < D.profile z.re) →
      D.bigonDomain (D.chart.symm z) = 0 := fun z hz =>
    indicator_of_notMem (fun h => hz ((symm_mem_bigon_iff z).1 h)) 1
  exact ⟨indicator_of_mem ((symm_mem_bigon_iff _).2 (by norm_num [h0])) 1,
    hout _ (by norm_num [h0]), hout _ (by norm_num), fun s => hout _ (by norm_num)⟩

/-- The quarters at the crossings off the disc are outside the bigon. -/
theorem IsFinger.bigonDomain_quadrantPoint (hD : D.IsFinger) {p : H.Surface} (hp : p ∉ D.disc)
    {Ψ : OpenPartialHomeomorph H.Surface ℂ} (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ a ∈ Ψ.source, (a ∈ H.alphaSet ↔ (Ψ a).im = 0) ∧ (a ∈ H.betaSet ↔ (Ψ a).re = 0))
    (j : ZMod 4) : D.bigonDomain (quadrantPoint (CornerChart.onUniv Ψ) j) = 0 := by
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨hw, hw1, hw2⟩ := (Manifold3.mem_sector_iff j _).1 (CornerChart.middle_mem_sector j)
  set w : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
  have hlim : Tendsto (fun t : ℝ => Ψ.symm (t * w)) (𝓝[>] 0) (𝓝 p) := by
    have h1 : ContinuousAt (fun t : ℝ => Ψ.symm (t * w)) 0 := by
      refine ContinuousAt.comp' (g := Ψ.symm) ?_ (by fun_prop)
      refine Ψ.symm.continuousAt (x := ((0 : ℝ) : ℂ) * w) ?_
      rw [Complex.ofReal_zero, zero_mul, ← hΨ.map_self]
      exact Ψ.map_source hΨ.mem_source
    have h2 := h1.tendsto
    rw [Complex.ofReal_zero, zero_mul, ← hΨ.map_self, Ψ.left_inv hΨ.mem_source] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := ((hlim.eventually (D.isClosed_disc.isOpen_compl.mem_nhds hp)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hts : (t : ℂ) * w ∈ sector j := by
    refine (Manifold3.mem_sector_iff j _).2 ⟨?_, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_of_nonneg ht1.1.le]
      nlinarith [norm_nonneg w, ht1.1, ht1.2]
    · rw [Complex.re_ofReal_mul, mul_left_comm]
      exact mul_pos ht1.1 hw1
    · rw [Complex.im_ofReal_mul, mul_left_comm]
      exact mul_pos ht1.1 hw2
  rw [← CornerChart.apply_eq_quadrantPoint hD.bigonDomain_eq_on_regions hc hts]
  exact indicator_of_notMem (fun h => ht (hD.bigon_subset h)) 1

/-- **The corners of the small bigon.** -/
theorem IsFinger.isChordDomain_bigonDomain (hD : D.IsFinger) (x : D.PairIndex) :
    IsChordDomain H (hD.unpair (.inr x)) x.1 D.bigonDomain [] where
  eq_on_regions := hD.bigonDomain_eq_on_regions
  lt_of_mem ρ hρ := absurd hρ List.not_mem_nil
  eq_chordCount s hs t ht hoff := by
    refine indicator_of_notMem (fun h => disjoint_left.1 D.disjoint_source
      (D.disc_subset (hD.bigon_subset h)) (H.endChart.map_target ?_)) 1
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hs.1.le]
    exact hs.2
  corners p hp := by
    by_cases hpd : p ∈ D.disc
    · obtain ⟨s, hs, rfl, he'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ p = D.corner s ∧
          (D.swapSet x.1.1).indicator 1 p - x.1.1.indicator 1 p = -s := by
        have h1 := hD.corner_notMem x.1.2 x.2
        have h2 : D.corner 1 ∉ D.swapSet x.1.1 := fun h => h1 (corner_mem_swapSet_iff.1.1 h)
        rcases (hD.mem_curves_iff (D.disc_subset hpd)).1 hp with rfl | rfl
        · exact ⟨1, .inl rfl, by simp, by simp [indicator_of_mem x.2, indicator_of_notMem h2]⟩
        · exact ⟨-1, .inr rfl, by simp, by
            simp [indicator_of_notMem h1, indicator_of_mem (corner_mem_swapSet_iff.2.2 x.2)]⟩
      obtain ⟨Ψ, hΨ, hax, he⟩ := hD.exists_quarterSums hs
      obtain ⟨h1, h2, h3, h4⟩ := hD.bigonDomain_apply
      refine ⟨Ψ, hΨ, hax, Eq.trans ?_ he'.symm⟩
      rw [(he _ hD.bigonDomain_eq_on_regions).2, h1, h2, h3, h4]
      ring
    · obtain ⟨Ψ, hΨ, hax⟩ := FloerTheory.BorderedPairing.exists_straightening H hp
      have hne : ∀ s : ℝ, (s = 1 ∨ s = -1) → p ≠ D.corner s := fun s hs h =>
        hpd (h ▸ corner_mem_disc hs)
      have hmem : p ∈ D.swapSet x.1.1 ↔ p ∈ x.1.1 :=
        mem_swapSet_iff (hne _ (.inl rfl)) (hne _ (.inr rfl))
      refine ⟨Ψ, hΨ, hax, ?_⟩
      simp only [CornerChart.alternatingSum, hD.bigonDomain_quadrantPoint hpd hΨ hax]
      refine Eq.symm (sub_eq_zero.2 ?_)
      by_cases h : p ∈ x.1.1
      · exact (indicator_of_mem (hmem.2 h) 1).trans (indicator_of_mem h 1).symm
      · exact (indicator_of_notMem (fun h' => h (hmem.1 h')) 1).trans (indicator_of_notMem h 1).symm

end BorderedFloer.Isotopy.BirthDisc
