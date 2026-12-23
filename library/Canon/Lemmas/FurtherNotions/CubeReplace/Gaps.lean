/-
The gaps of a finite set of numbers, and a change of parameter of the unit interval onto a gap.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Gaps of a finite set of numbers

The neighbours in a finite set `S` of numbers bound the gaps of `S`.  A gap is parametrised by the
unit interval with unit speed near the ends.

## Main definitions

* `FurtherNotions.CubeReplace.IsGap`: two neighbours.

## Main results

* `FurtherNotions.CubeReplace.exists_isGap`: the gaps cover the places between points of the set.
* `FurtherNotions.CubeReplace.exists_gapParam`: the parameter.
-/

open Set Filter RibbonGraphB
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherNotions.CubeReplace

/-- The points `a < b` of `S` are neighbours in `S`. -/
def IsGap (S : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, x ≤ a ∨ b ≤ x

variable {S : Set ℝ} {a b x : ℝ}

/-- A point of a finite set which is not its greatest point is the left end of a gap. -/
theorem exists_isGap_right (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ c, IsGap S a c := by
  obtain ⟨c, ⟨hc, hac⟩, hmin⟩ := exists_min_image (S ∩ Ioi a) id (hS.inter_of_left _)
    ⟨b, hb, hab⟩
  exact ⟨c, ha, hc, hac, fun x hx => (le_or_gt x a).imp_right fun h => hmin x ⟨hx, h⟩⟩

/-- A point of a finite set which is not its least point is the right end of a gap. -/
theorem exists_isGap_left (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ c, IsGap S c b := by
  obtain ⟨c, ⟨hc, hac⟩, hmax⟩ := exists_max_image (S ∩ Iio b) id (hS.inter_of_left _)
    ⟨a, ha, hab⟩
  exact ⟨c, hc, hb, hac, fun x hx => (lt_or_ge x b).imp_left fun h => hmax x ⟨hx, h⟩⟩

/-- A place between two points of a finite set, not in the set, lies in a gap. -/
theorem exists_isGap (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S) (hxa : a < x) (hxb : x < b)
    (hx : x ∉ S) : ∃ c d, IsGap S c d ∧ x ∈ Ioo c d := by
  obtain ⟨c, ⟨hc, hcx⟩, hmax⟩ := exists_max_image (S ∩ Iio x) id (hS.inter_of_left _)
    ⟨a, ha, hxa⟩
  obtain ⟨d, h⟩ := exists_isGap_right hS hc hb (lt_trans hcx hxb)
  refine ⟨c, d, h, hcx, ?_⟩
  by_contra hdx
  have h1 : d < x := lt_of_le_of_ne (not_lt.1 hdx) fun h' => hx (h' ▸ h.2.1)
  exact absurd (hmax d ⟨h.2.1, h1⟩) (not_le.2 h.2.2.1)

/-- Two gaps with a common interior point, or which share an end on the same side, are equal. -/
theorem IsGap.eq_of_lt {a' b' : ℝ} (h : IsGap S a b) (h' : IsGap S a' b') (h1 : a < b')
    (h2 : a' < b) : a = a' ∧ b = b' := by
  obtain ⟨ha, hb, hab, hn⟩ := h
  obtain ⟨ha', hb', hab', hn'⟩ := h'
  have e1 : a' ≤ a := (hn a' ha').resolve_right (not_le.2 h2)
  have e2 : a ≤ a' := (hn' a ha).resolve_right (not_le.2 h1)
  have e3 : b ≤ b' := (hn b' hb').resolve_left (not_le.2 h1)
  have e4 : b' ≤ b := (hn' b hb).resolve_left (not_le.2 h2)
  exact ⟨le_antisymm e2 e1, le_antisymm e3 e4⟩

/-- A smooth increasing change of parameter of the unit interval onto `[a, b]` with unit speed near
the ends. -/
theorem exists_gapParam (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ BijOn f (Icc 0 1) (Icc a b) ∧
      ∀ e, ∀ᶠ u in 𝓝 (0 : ℝ), f (fromEnd e u) = (if e then b else a) + outward e * u := by
  set m := min (b - a) 1 / 4 with hm
  have hm' : 0 < min (b - a) 1 := lt_min (by linarith) one_pos
  obtain ⟨f, hmono, hf, hf₀, hf₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := m) (b := 1 - m) (α₀ := 1) (β₀ := a) (α₁ := 1) (β₁ := b - 1)
    (by linarith [min_le_right (b - a) 1]) one_pos one_pos
    (by linarith [min_le_left (b - a) 1])
  have h0 : f 0 = a := by simpa using hf₀ 0 (by linarith)
  have h1 : f 1 = b := by simpa using hf₁ 1 (by linarith)
  have hs : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  refine ⟨f, hs, hf, ⟨fun s hs => ?_, hmono.injective.injOn, fun t ht => ?_⟩, fun e => ?_⟩
  · exact ⟨h0 ▸ hmono.monotone hs.1, h1 ▸ hmono.monotone hs.2⟩
  · have := intermediate_value_Icc zero_le_one hs.continuous.continuousOn
    rw [h0, h1] at this
    exact this ht
  · cases e
    · filter_upwards [Ioi_mem_nhds (show -m < 0 by linarith)] with u hu
      have : f (fromEnd false u) = 1 * (fromEnd false u) + a := hf₀ _ (by
        simp only [fromEnd, level, outward, Bool.false_eq_true, if_false]
        linarith [mem_Ioi.1 hu])
      rw [this]
      simp [fromEnd, level, outward]
      ring
    · filter_upwards [Ioi_mem_nhds (show -m < 0 by linarith)] with u hu
      have : f (fromEnd true u) = 1 * (fromEnd true u) + (b - 1) := hf₁ _ (by
        simp only [fromEnd, level, outward, if_true]
        linarith [mem_Ioi.1 hu])
      rw [this]
      simp [fromEnd, level, outward]
      ring

end FurtherNotions.CubeReplace

end
