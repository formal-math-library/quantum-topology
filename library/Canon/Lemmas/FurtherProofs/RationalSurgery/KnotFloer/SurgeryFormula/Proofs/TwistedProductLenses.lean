/-
The lenses of two families of waves over the tunnels.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.PairIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCorners

/-!
# The lenses of two families of waves

Let two families have two different waves in the halved bands of the tunnels and curves at the
meridian that stay out of these closed bands.  Then the points off both families and outside the
halved bands mark all regions but the two lenses over each tunnel, the crossings of the two curves
at the meridian see no lens, and the tops are the upper crossings.

## Main definitions

* `KnotFloer.SurgeryFormula.IsWavePair`: the two families.
* `KnotFloer.SurgeryFormula.tunnelOutside`: the marked points.
* `KnotFloer.SurgeryFormula.IsWaveTable`: the table.

## Main results

* `KnotFloer.SurgeryFormula.IsWavePair.exists_table`: it exists.
* `KnotFloer.SurgeryFormula.IsWaveTable.choice`: a generator takes one crossing in every tunnel.
* `KnotFloer.SurgeryFormula.IsWaveTable.lowerCount_top`: a tuple of tops has no lower crossing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsBandFamily wave topPoint bandLenses lensQuarter)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable (IsBandChoice lowerCount)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The tunnels. -/
@[reducible] def Tunnel (F : WindingFrame S (t + 1)) : Type :=
  {j : Fin (t + 1) // j ≠ F.μ}

/-- *Two families of waves*: transverse smooth families that have the waves `v` and `v'` in the
halved bands of the tunnels and at the meridian curves out of these closed bands. -/
structure IsWavePair [RiemannSurface S] (F : WindingFrame S (t + 1)) (v v' : ℝ × ℝ)
    (a b : Fin (t + 1) → Circle → S) : Prop where
  small : |v.1| + |v.2| < 1
  small' : |v'.1| + |v'.2| < 1
  ne : v ≠ v'
  family : IsCurveFamily a
  family' : IsCurveFamily b
  crosses : Crosses a b
  smooth : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a k (Circle.exp θ)
  smooth' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ)
  apply_tunnel : ∀ j, j ≠ F.μ → ∀ s, a j (Circle.exp s) = tunnelBand F j (s, wave v s)
  apply_tunnel' : ∀ j, j ≠ F.μ → ∀ s, b j (Circle.exp s) = tunnelBand F j (s, wave v' s)
  notMem : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → tunnelBand F j p ∉ range (a F.μ)
  notMem' : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 → tunnelBand F j p ∉ range (b F.μ)

/-- *The marked points*: off both families and outside the open halved bands of the tunnels. -/
def tunnelOutside (F : WindingFrame S (t + 1)) (a b : Fin (t + 1) → Circle → S) : Set S :=
  {x ∈ offCurves (range ∘ a) (range ∘ b) |
    ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → tunnelBand F j p ≠ x}

variable {F : WindingFrame S (t + 1)} {v v' : ℝ × ℝ} {a b : Fin (t + 1) → Circle → S}

/-- *The table of two families of waves*: its bands are the tunnels, the upper crossings are the
tops, the others are the common points of the curves at the meridian and see no lens. -/
structure IsWaveTable (F : WindingFrame S (t + 1)) (v v' : ℝ × ℝ)
    (a b : Fin (t + 1) → Circle → S)
    (T : RegionTable (range ∘ a) (range ∘ b) (tunnelOutside F a b) (Tunnel F × Bool)
      ((Tunnel F × Bool) ⊕ ↥(range (a F.μ) ∩ range (b F.μ)))) : Prop where
  crossing_mem : ∀ c, (T.crossing (.inl c) : S) ∈ range (a c.1) ∩ range (b c.1)
  crossing_top : ∀ j, (T.crossing (.inl (j, true)) : S) = topPoint (tunnelBand F) v v' j
  crossing_meet : ∀ p, (T.crossing (.inr p) : S) = p
  quarter : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)
  quarter_meet : ∀ p j, T.quarter (.inr p) j = none
  closed : ∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1)

variable [RiemannSurface S]

namespace IsWavePair

variable (h : IsWavePair F v v' a b)

include h

/-- In the closed band of a tunnel the first family is the first wave and the second the second. -/
theorem mem_circleSet_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    (tunnelBand F j p ∈ circleSet a ↔ p.2 = wave v p.1) ∧
      (tunnelBand F j p ∈ circleSet b ↔ p.2 = wave v' p.1) := by
  have key : ∀ {a : Fin (t + 1) → Circle → S} {v : ℝ × ℝ}, |v.1| + |v.2| < 1 →
      (∀ j, j ≠ F.μ → ∀ s, a j (Circle.exp s) = tunnelBand F j (s, wave v s)) →
      tunnelBand F j p ∉ range (a F.μ) →
      (tunnelBand F j p ∈ circleSet a ↔ p.2 = wave v p.1) := by
    intro a v hv hA hμ
    refine ⟨fun hm => ?_, fun e => mem_iUnion.2 ⟨j, Circle.exp p.1, by rw [hA j hj, ← e]⟩⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i F.μ with rfl | hi
    · exact absurd ⟨u, hu⟩ hμ
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hA i hi] at hu
    have h1 : |wave v s / 2| < 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(Isotopy.abs_wave_le v s).trans_lt hv]
    have h2 : |p.2 / 2| < 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    obtain rfl := F.band_disjoint i j (s, wave v s / 2) (p.1, p.2 / 2) h1 h2 hu
    obtain ⟨he, k, hk⟩ := (F.isBand i).injective (s, wave v s / 2) (p.1, p.2 / 2) h1 h2 hu
    simp only at he hk
    rw [show p.1 = s + (-k : ℤ) * (2 * π) by push_cast; linarith,
      (Isotopy.periodic_wave v).int_mul (-k) s]
    linarith
  exact ⟨key h.small h.apply_tunnel (h.notMem j hj p hp),
    key h.small' h.apply_tunnel' (h.notMem' j hj p hp)⟩

/-- **The table exists.** -/
theorem exists_table : ∃ T, IsWaveTable F v v' a b T := by
  classical
  set K : Set S := (⋃ j : Tunnel F, tunnelBand F j '' {p | |p.2| < 1})ᶜ
  have hG : IsBandFamily K fun j : Tunnel F => tunnelBand F j :=
    ⟨fun j => (isBandFamily_tunnelBand (F := F)).isBand j.1,
      fun i j p r hp hr e =>
      Subtype.ext ((isBandFamily_tunnelBand (F := F)).eq_of_apply_eq i.1 j.1 p r hp hr e),
      fun j p hp hK => hK (mem_iUnion.2 ⟨j, p, hp, rfl⟩)⟩
  obtain ⟨H, hH, hpos, hH0, hH1, htop, hbet⟩ := hG.exists_waveBands h.small h.small' h.ne
  have hwave : ∀ {v : ℝ × ℝ}, |v.1| + |v.2| < 1 → ∀ s, |wave v s| < 1 :=
    fun hv s => (Isotopy.abs_wave_le _ s).trans_lt hv
  -- a point of a new band is one of the old one
  have hto : ∀ (i : Tunnel F) (p : ℝ × ℝ), |p.2| < 1 →
      ∃ r : ℝ × ℝ, |r.2| < 1 ∧ tunnelBand F i r = H i p := by
    intro i p hp
    obtain ⟨j, r, hr, he⟩ := mem_iUnion.1 (not_not.1 (hH.notMem i p hp) :
      H i p ∈ ⋃ j : Tunnel F, tunnelBand F j '' {p | |p.2| < 1})
    obtain ⟨u, hu⟩ : H i (0, 0) ∈ range fun u => H i (u, 0) := ⟨0, rfl⟩
    suffices hij : j = i from ⟨r, hr, hij ▸ he⟩
    have hc : Continuous fun τ : ℝ => H i (τ * p.1, τ * p.2) :=
      (hH.isBand i).contMDiff.continuous.comp (by fun_prop)
    set U : Tunnel F → Set S := fun j => tunnelBand F j '' {p | |p.2| < 1}
    have hUo : ∀ j, IsOpen (U j) := fun j => (hG.isBand j).isOpen_image
      (isOpen_lt (continuous_snd.abs) continuous_const) fun x hx => hx
    have hin : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ j, H i (τ * p.1, τ * p.2) ∈ U j := fun τ hτ =>
      mem_iUnion.1 (not_not.1 (hH.notMem i _ (by
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt hp)))
    have h0 : H i (0 * p.1, 0 * p.2) ∈ U i := by
      rw [zero_mul, zero_mul, htop, topPoint]
      exact ⟨_, hwave h.small _, rfl⟩
    have hsub : (fun τ : ℝ => H i (τ * p.1, τ * p.2)) '' Icc 0 1 ⊆ U i ∪ ⋃ j ∈
      {j | j ≠ i}, U j := by
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨j, hj⟩ := hin τ hτ
      rcases eq_or_ne j i with rfl | hne
      exacts [Or.inl hj, Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)]
    have hdis : ∀ j x, x ∈ U i → x ∈ U j → j = i := by
      rintro j _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, he⟩
      exact hG.eq_of_apply_eq j i r₂ r₁ hr₂ hr₁ he
    by_contra hne
    obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_Icc.image _ hc.continuousOn) (U i)
      (⋃ j ∈ {j | j ≠ i}, U j) (hUo i) (isOpen_biUnion fun j _ => hUo j) hsub
      ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, h0⟩
      ⟨_, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, mem_iUnion₂.2 ⟨j, hne, r, hr, by simpa using he⟩⟩
    obtain ⟨j', hj', hx'⟩ := mem_iUnion₂.1 hx2
    exact hj' (hdis j' x hx1 hx')
  have hlens : FloerAnalysis.Isotopy.IsLensFamily (curveUnion (range ∘ a))
      (curveUnion (range ∘ b)) H := by
    refine ⟨hH.isBand, hH.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      refine ⟨fun hm => ?_, fun e => ?_⟩
      · obtain ⟨r, hr, he⟩ := hto i p hp1
        rw [← he] at hm
        have hrv := (h.mem_circleSet_iff i.2 hr.le).1.1 hm
        have : H i p ∈ range fun u => H i (u, 0) := by
          rw [hH0, hG.range_bandCurve, ← he]
          exact ⟨r.1, by simp only; rw [← hrv]⟩
        obtain ⟨u, hu⟩ := this
        exact ((hH.isBand i).injective (u, 0) p (by simp) hp1 hu).1.symm
      · have : H i p ∈ range fun u => H i (u, 0) := ⟨p.1, by simp only; rw [← e]⟩
        rw [hH0, hG.range_bandCurve] at this
        obtain ⟨s, hs⟩ := this
        rw [← hs]
        exact (h.mem_circleSet_iff i.2 (hwave h.small s).le).1.2 rfl
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      refine ⟨fun hm => ?_, fun e => ?_⟩
      · obtain ⟨r, hr, he⟩ := hto i p hp1
        rw [← he] at hm
        have hrv := (h.mem_circleSet_iff i.2 hr.le).2.1 hm
        have : H i p ∈ range fun u => H i (u, Isotopy.lensHeight u) := by
          rw [hH1, hG.range_bandCurve, ← he]
          exact ⟨r.1, by simp only; rw [← hrv]⟩
        obtain ⟨u, hu⟩ := this
        have hl : |Isotopy.lensHeight u| < 1 :=
          (Isotopy.abs_lensHeight_lt u).trans (by norm_num)
        obtain ⟨h2, k, hk⟩ := (hH.isBand i).injective (u, Isotopy.lensHeight u) p hl hp1 hu
        simp only at h2 hk
        rw [← h2, show u = p.1 + k * (2 * π) by linarith, Isotopy.lensHeight, Isotopy.lensHeight,
          Real.sin_add_int_mul_two_pi]
      · have : H i p ∈ range fun u => H i (u, Isotopy.lensHeight u) :=
          ⟨p.1, by simp only; rw [← e]⟩
        rw [hH1, hG.range_bandCurve] at this
        obtain ⟨s, hs⟩ := this
        rw [← hs]
        exact (h.mem_circleSet_iff i.2 (hwave h.small' s).le).2.2 rfl
  set W := tunnelOutside F a b
  set X := offCurves (range ∘ a) (range ∘ b)
  have hW : ∀ (i : Tunnel F) (p : ℝ × ℝ), |p.2| < 1 → H i p ∉ W := by
    intro i p hp hm
    obtain ⟨r, hr, he⟩ := hto i p hp
    exact hm.2 i i.2 r hr he
  have hout : ∀ x ∈ X, (∀ (i : Tunnel F) (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x) →
      ∃ w ∈ W, w ∈ connectedComponentIn X x := by
    intro x hx hoff
    by_cases hx' : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → tunnelBand F j p ≠ x
    · exact ⟨x, ⟨hx, hx'⟩, mem_connectedComponentIn hx⟩
    push Not at hx'
    obtain ⟨j, hj, ⟨s, y⟩, hy, rfl⟩ := hx'
    have hn : y ∉ uIcc (wave v s) (wave v' s) := fun hm => by
      obtain ⟨p, hp, he⟩ := hbet ⟨j, hj⟩ s y hm
      exact hoff ⟨j, hj⟩ p hp he
    obtain ⟨e, he, hseg⟩ : ∃ e : ℝ, |e| = 1 ∧
        ∀ τ ∈ uIcc y e, |τ| ≤ 1 ∧ τ ≠ wave v s ∧ τ ≠ wave v' s := by
      obtain ⟨hy1, hy2⟩ := abs_lt.1 (show |y| < 1 from hy)
      rcases lt_or_ge y (min (wave v s) (wave v' s)) with hlo | hlo
      · refine ⟨-1, by norm_num, fun τ hτ => ?_⟩
        rw [uIcc_of_ge hy1.le] at hτ
        exact ⟨abs_le.2 ⟨hτ.1, by linarith [hτ.2]⟩,
          (hτ.2.trans_lt (hlo.trans_le (min_le_left _ _))).ne,
          (hτ.2.trans_lt (hlo.trans_le (min_le_right _ _))).ne⟩
      · have hhi : max (wave v s) (wave v' s) < y := not_le.1 fun h' => hn ⟨hlo, h'⟩
        refine ⟨1, abs_one, fun τ hτ => ?_⟩
        rw [uIcc_of_le hy2.le] at hτ
        exact ⟨abs_le.2 ⟨by linarith [hτ.1], hτ.2⟩,
          ((le_max_left _ _).trans_lt (hhi.trans_le hτ.1)).ne',
          ((le_max_right _ _).trans_lt (hhi.trans_le hτ.1)).ne'⟩
    have hoffτ : ∀ τ ∈ uIcc y e, tunnelBand F j (s, τ) ∈ X := by
      intro τ hτ hm
      obtain ⟨h1, h2, h3⟩ := hseg τ hτ
      rcases hm with hm | hm
      · exact h2 ((h.mem_circleSet_iff hj (p := (s, τ)) h1).1.1 hm)
      · exact h3 ((h.mem_circleSet_iff hj (p := (s, τ)) h1).2.1 hm)
    have hend : tunnelBand F j (s, e) ∈ W := by
      refine ⟨hoffτ e right_mem_uIcc, fun i _ p hp hpe => ?_⟩
      have h1 : |p.2 / 2| < 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg p.2]
      have h2 : |e / 2| < 1 := by rw [abs_div, he]; norm_num
      obtain rfl := F.band_disjoint i j (p.1, p.2 / 2) (s, e / 2) h1 h2 hpe
      have h3 := ((F.isBand i).injective (p.1, p.2 / 2) (s, e / 2) h1 h2 hpe).1
      simp only at h3
      rw [show p.2 = e by linarith, he] at hp
      exact lt_irrefl _ hp
    refine ⟨_, hend, (isPreconnected_uIcc.image (fun τ => tunnelBand F j (s, τ))
      ((isBandFamily_tunnelBand.isBand j).contMDiff.continuous.comp
        (by fun_prop)).continuousOn).subset_connectedComponentIn
      ⟨y, left_mem_uIcc, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact hoffτ τ hτ) ⟨e, right_mem_uIcc, rfl⟩⟩
  have hqband : ∀ (i : Tunnel F) (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → H i p ∉ range (a F.μ) := by
    intro i p hp hm
    obtain ⟨r, hr, he⟩ := hto i p (hp.trans_lt (by norm_num))
    exact h.notMem i i.2 r hr.le (he ▸ hm)
  have hqmem : ∀ x, (∃ u : ↥(range (a F.μ) ∩ range (b F.μ)), (u : S) = x) ↔
      x ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b) ∧
        ∀ (i : Tunnel F) (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x := by
    refine fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxa, hxb⟩, rfl⟩
      exact ⟨⟨mem_iUnion.2 ⟨_, hxa⟩, mem_iUnion.2 ⟨_, hxb⟩⟩,
        fun i p hp he => hqband i p hp.le (he ▸ hxa)⟩
    · rintro ⟨⟨hxa, hxb⟩, hoff⟩
      have key : ∀ {A : Fin (t + 1) → Circle → S} {w : ℝ × ℝ}, |w.1| + |w.2| < 1 →
          (∀ j, j ≠ F.μ → ∀ s, A j (Circle.exp s) = tunnelBand F j (s, wave w s)) →
          x ∈ curveUnion (range ∘ A) →
          x ∈ range (A F.μ) ∨ ∃ j, j ≠ F.μ ∧ ∃ s, x = tunnelBand F j (s, wave w s) := by
        intro A w _ hA hm
        obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hm
        rcases eq_or_ne i F.μ with rfl | hi
        · exact Or.inl (mem_range_self u)
        · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
          exact Or.inr ⟨i, hi, s, hA i hi s⟩
      rcases key h.small h.apply_tunnel hxa with ha | ⟨j, hj, s, hs⟩
      · rcases key h.small' h.apply_tunnel' hxb with hb | ⟨j, hj, s, hs⟩
        · exact ⟨⟨x, ha, hb⟩, rfl⟩
        · exact absurd (hs ▸ ha) (h.notMem j hj (s, _) (hwave h.small' s).le)
      · exfalso
        obtain ⟨p, hp, he⟩ := hbet ⟨j, hj⟩ s (wave v s) left_mem_uIcc
        exact hoff ⟨j, hj⟩ p hp (he.trans hs.symm)
  have hchart : ∀ u : ↥(range (a F.μ) ∩ range (b F.μ)), ∃ Φ : OpenPartialHomeomorph S ℂ,
      IsStraightening 1 (u : S) Φ ∧
      (∀ z ∈ Φ.source, (z ∈ curveUnion (range ∘ a) ↔ (Φ z).im = 0) ∧
        (z ∈ curveUnion (range ∘ b) ↔ (Φ z).re = 0)) ∧
      ∀ j, ∃ w ∈ W, w ∈ connectedComponentIn X (quadrantPoint (CornerChart.onUniv Φ) j) := by
    rintro ⟨x, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective u₁
    obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective u₂
    have hU : (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 x := by
      refine (isClosed_iUnion_of_finite fun i =>
        (hH.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
      rintro hm
      obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hm
      exact hqband i p (abs_le.2 hp) (he ▸ ⟨_, hu₁⟩)
    obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ :=
      exists_straightening_crossing (n := 1) one_ne_zero h.family h.family' h.crosses h.smooth
        h.smooth' (hu₁.trans hu₂.symm)
        (U := (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ) (hu₁.symm ▸ hU)
    rw [hu₁] at hΨ
    refine ⟨Ψ, hΨ, hax, fun j => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) j)
      fun i p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) j ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector j).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i, p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  obtain ⟨T, hreg, hcr, hcq, hq, hq'⟩ :=
    hlens.exists_table hW hout Subtype.val Subtype.val_injective hqmem hchart
  refine ⟨T, fun c => ?_, fun j => ?_, hcq, hq, hq', fun c => ?_⟩
  · obtain ⟨hxa, hxb⟩ := (T.crossing (.inl c)).2
    obtain ⟨r, hr, he⟩ := hto c.1 (Isotopy.cornerAngle c.2, 0) (by simp)
    rw [hcr, ← he] at hxa hxb ⊢
    have e1 := (h.mem_circleSet_iff c.1.2 hr.le).1.1 hxa
    have e2 := (h.mem_circleSet_iff c.1.2 hr.le).2.1 hxb
    exact ⟨⟨Circle.exp r.1, by rw [h.apply_tunnel _ c.1.2, ← e1]⟩,
      ⟨Circle.exp r.1, by rw [h.apply_tunnel' _ c.1.2, ← e2]⟩⟩
  · rw [hcr]
    exact htop j
  · rw [hreg]
    exact (hH.isBand c.1).nonempty_homeomorph_closure_lenses c.2

end IsWavePair

namespace IsWaveTable

variable {T : RegionTable (range ∘ a) (range ∘ b) (tunnelOutside F a b) (Tunnel F × Bool)
  ((Tunnel F × Bool) ⊕ ↥(range (a F.μ) ∩ range (b F.μ)))}
  (hT : IsWaveTable F v v' a b T) (ha : IsCurveFamily a)

include hT ha

omit [RiemannSurface S] in
/-- Where a tuple on the first family takes a crossing of a tunnel it is its point there. -/
theorem count_crossing {f : Fin (t + 1) → S} (hf : ∀ k, f k ∈ range (a k)) (c : Tunnel F × Bool) :
    open scoped Classical in
    (SymmetricProductSpace.points (SymmetricProductSpace.mk f)).count (T.crossing (.inl c) : S) =
      if f c.1 = (T.crossing (.inl c) : S) then 1 else 0 := by
  classical
  rw [DomainBoundary.count_points_mk]
  have hk : ∀ k, f k = (T.crossing (.inl c) : S) → k = c.1 := fun k e => by
    by_contra hne
    exact disjoint_left.1 (ha.disjoint hne) (e ▸ hf k) (hT.crossing_mem c).1
  split_ifs with hc
  · rw [Finset.card_eq_one]
    exact ⟨c.1, Finset.ext fun k => by simpa using ⟨hk k, fun e => e ▸ hc⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun k _ e => hc (hk k e ▸ e)

omit [RiemannSurface S] in
/-- **A generator takes one crossing in every tunnel.** -/
theorem choice {x : SymmetricProductSpace S (t + 1)}
    (hx : x ∈ HeegaardFloer.torus (range ∘ a) ∩ HeegaardFloer.torus (range ∘ b)) :
    IsBandChoice T Sum.inl x := by
  classical
  have hmem : ∀ {c : Fin (t + 1) → Circle → S}, x ∈ HeegaardFloer.torus (range ∘ c) →
      ∀ p ∈ SymmetricProductSpace.points x, p ∈ circleSet c := fun {c} hc p hp => by
    obtain ⟨g, hg, rfl⟩ := hc
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨k, hg k⟩
  refine ⟨fun p hp => (T.crossing.surjective ⟨p, hmem hx.1 p hp, hmem hx.2 p hp⟩).imp fun c hc =>
    congrArg Subtype.val hc, fun i => ?_⟩
  obtain ⟨f, hf, rfl⟩ := hx.1
  have hinj : (T.crossing (.inl (i, true)) : S) ≠ T.crossing (.inl (i, false)) := fun e => by
    simpa using T.crossing.injective (Subtype.ext e)
  obtain ⟨⟨⟨j, s⟩ | ⟨q, hq⟩, hc⟩⟩ : Nonempty {c // (T.crossing c : S) = f i} :=
    (T.crossing.surjective ⟨f i, mem_iUnion.2 ⟨i, hf i⟩,
      hmem hx.2 _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)⟩).elim
      fun c hc => ⟨⟨c, congrArg Subtype.val hc⟩⟩
  · obtain rfl : i = j := Subtype.ext (by
      by_contra hne
      exact disjoint_left.1 (ha.disjoint hne) (hf i) (hc ▸ (hT.crossing_mem (j, s)).1))
    rw [hT.count_crossing ha hf, hT.count_crossing ha hf]
    cases s
    · rw [if_neg fun e => hinj (e.symm.trans hc.symm), if_pos hc.symm]
    · rw [if_pos hc.symm, if_neg fun e => hinj (hc.trans e)]
  · rw [hT.crossing_meet] at hc
    exact absurd (hf i) (fun hi => disjoint_left.1 (ha.disjoint i.2) hi (hc ▸ hq.1))

omit [RiemannSurface S] in
/-- **A tuple of tops has no lower crossing.** -/
theorem lowerCount_top {f : Fin (t + 1) → S} (hf : ∀ k, f k ∈ range (a k))
    (htop : ∀ j, j ≠ F.μ → f j = topPoint (tunnelBand F) v v' j) :
    lowerCount T Sum.inl (SymmetricProductSpace.mk f) = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hT.count_crossing ha hf, if_neg fun e => ?_]
  rw [htop i i.2, ← hT.crossing_top i] at e
  simpa using T.crossing.injective (Subtype.ext e)

end IsWaveTable

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
