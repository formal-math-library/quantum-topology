/-
The class of a framed tangle in which some strands pass in front of others near the bottom.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.Layers
import Canon.Lemmas.Tangle.CurveLevels
import Canon.Lemmas.Tangle.Ribbon.SlabSplit

/-!
# Strands that pass each other at the bottom of a framed tangle

Two framed tangles agree above a low level.  Below it the first one is vertical, and in the second
one some strands pass in front of a block of strands.  The class of the second is the class of the
braid, followed by the class of the first.

## Main results

* `FurtherNotions.KirbySteps.eq_comp_of_isLayered`
-/

open Set TangleB
open scoped ContDiff

namespace FurtherNotions.KirbySteps

open FramedHom RibbonCat in
/-- **The class of a framed tangle with strands that pass each other near the bottom.** -/
theorem eq_comp_of_isLayered {a c a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {L K B R : List (ℝ × Bool)} {P : ℝ × Bool → ℝ → ℝ × ℝ} {ζ₀ ζ ζ₁ : ℝ} (hw : T'.width = T.width)
    (hh : T'.height = T.height) (h0 : 0 < ζ) (h01 : ζ₀ < ζ) (h12 : ζ < ζ₁) (h1 : ζ < T.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T'.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T'.framing ↔ q ∈ T.framing))
    (hv : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf : ∀ q ∈ T.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height)
    (hP : IsLayered T.width ζ (K ++ (L ++ (B ++ R))) P)
    (hbot : (L ++ (K ++ (B ++ R))).Pairwise fun a b => (P a 0).1 < (P b 0).1)
    (htop : (L ++ (B ++ (K ++ R))).Pairwise fun a b => (P a ζ).1 < (P b ζ).1)
    {ε : ℝ} (hε : 0 < ε) (hPε : ∀ a ∈ K ++ (L ++ (B ++ R)), ∀ z ∈ Ico 0 ε, P a z = P a 0)
    (hcar' : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ ζ → (p ∈ T'.toTangleB.carrier ↔
      0 ≤ p.2.2 ∧ ∃ a ∈ K ++ (L ++ (B ++ R)), (p.1, p.2.1) = P a p.2.2))
    (hf' : ∀ q ∈ T'.framing, q.1.2.2 ≤ ζ → q.2 = (0, -1, 0)) {w : List Bool}
    {f : FramedHom
      (L.map Prod.snd ++ (B.map Prod.snd ++ (K.map Prod.snd ++ R.map Prod.snd))) w}
    {g : FramedHom
      (L.map Prod.snd ++ (K.map Prod.snd ++ (B.map Prod.snd ++ R.map Prod.snd))) w}
    (hfT : f.IsClassOf T) (hgT : g.IsClassOf T') :
    g = stacking.comp (stacking.wordClass
      (braidSlabs (L.map Prod.snd) (K.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_braidSlabs _ _ _ _)) f := by
  have hz : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, (0 : ℝ)) = p := fun p => by simp
  refine (stacking.isComp_iff _ _ _).1 (isComp_of_lower_slab_of_topWord (T := T') (T' := T)
    hw.symm hh.symm h0 h01 h12 (hh ▸ h1) hoc hfr hv hf ?_ ?_ ?_ ?_ (fun X hX hXb hXt hXv => ?_)
    hfT hgT)
  · refine T'.toTangleB.isVerticalAt_zero_of_lines (lt_min hε h0) fun q hq hqz => ?_
    obtain ⟨h2, a, ha, e⟩ := (hcar' q (hqz.trans_le (min_le_right _ _)).le).1 hq
    have hqε := hqz.trans_le (min_le_left _ _)
    rw [hPε a ha _ ⟨h2, hqε⟩] at e
    refine ⟨(congrArg Prod.snd e).trans (hP.bot a ha), fun z hz0 hz1 => (hcar' _ (hz1.trans_le
      (min_le_right _ _)).le).2 ⟨hz0.le, a, ha, ?_⟩⟩
    show (q.1, (0 : ℝ)) = P a z
    rw [hPε a ha _ ⟨hz0.le, hz1.trans_le (min_le_left _ _)⟩, ← e]
    exact Prod.ext rfl ((congrArg Prod.snd e).trans (hP.bot a ha)).symm
  · exact ⟨ζ, h0, fun q hq hqz => hf' q hq (by
      rw [sub_zero] at hqz
      exact (abs_lt.1 hqz).2.le)⟩
  · rw [hh]
    exact FramedTangleB.isVerticalAt_of_orientedCarrier_iff (h01.trans h1)
      (fun q hq => (hoc q hq).symm) hvtop
  · rw [hh]
    exact FramedTangleB.isFlatAt_of_framing_iff (h01.trans h1) (fun q hq => (hfr q hq).symm) hftop
  · refine hP.isClassOf_braidSlabs stacking hbot htop (hX.isBlackboard fun q hq hqz =>
      hf' q hq hqz.2) (hX.1.trans hw) (hX.2.1.trans (sub_zero ζ)) (fun p => ?_) hXb hXt
    rw [← X.toTangleB.image_fst_orientedCarrier]
    constructor
    · rintro ⟨⟨p, v⟩, hp, rfl⟩
      obtain ⟨hp, hpz⟩ := (hX.2.2.1 p v).1 hp
      rw [hz] at hp
      rw [sub_zero] at hpz
      refine ⟨hpz, ((hcar' p hpz.2).1 ?_).2⟩
      rw [← T'.toTangleB.image_fst_orientedCarrier]
      exact ⟨_, hp, rfl⟩
    · rintro ⟨hpz, h2⟩
      have h3 := (hcar' p hpz.2).2 ⟨hpz.1, h2⟩
      rw [← T'.toTangleB.image_fst_orientedCarrier] at h3
      obtain ⟨⟨p, v⟩, hp, rfl⟩ := h3
      refine ⟨(p, v), (hX.2.2.1 p v).2 ?_, rfl⟩
      rw [hz, sub_zero]
      exact ⟨hp, hpz⟩

end FurtherNotions.KirbySteps
