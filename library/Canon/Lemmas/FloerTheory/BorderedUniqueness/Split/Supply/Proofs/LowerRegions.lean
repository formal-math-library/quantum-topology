/-
Lemmas only: the thin regions of the left circles in a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.UpperStep
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Regions

/-!
# The regions of a lower step

At a crossing on each left circle of the other arc and the left piece, for a narrow band sum and
then a small wave, the two regions of the slide lie in the left band core: the circles of the left
piece stay in the left core, and the crossing of the arc is in the left half, as is the segment
from it to either zero.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.mem_Ioo_of_crossing`: the half of the crossing.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_lowerRegions`: the two families of regions.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Filter HeegaardFloer FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Lower (IsBandPath IsBandSum)
open FloerAnalysis.Isotopy (bandCurve)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The left circles are the other arc and the circles of the left piece. -/
theorem pieceLower_inl (i : Fin 2) (l : Fin L.genus) :
    pieceLower L H i (Sum.inl l) = arcPlace L H (Fin.rev i) ∨
      ∃ a, lowerIndex L H (pieceLower L H i (Sum.inl l)) = Sum.inl (Sum.inl a) := by
  have h : lowerIndex L H (pieceLower L H i (Sum.inl l)) = lowerPlace L H i (Sum.inl l) :=
    (lowerIndex L H).apply_symm_apply _
  rcases hl : finSumFinEquiv.symm l with x | a
  · refine Or.inl ((lowerIndex L H).injective (h.trans ?_))
    rw [arcPlace, Equiv.apply_symm_apply]
    simp [lowerPlace, hl]
  · exact Or.inr ⟨a, h.trans (by simp [lowerPlace, hl])⟩

namespace IsNeckBands

variable {K₀ : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  (hG : IsNeckBands L H K₀ G) (i : Fin 2)

include hG

/-- A crossing of the other arc with a left upper circle is in the left half. -/
theorem mem_Ioo_of_crossing {m : Fin L.genus} {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (huπ : u ≠ π)
    (hx : G (arcPlace L H (Fin.rev i)) (u, 0) ∈ range (leftUpper L H m)) : u ∈ Ioo 0 π := by
  refine ⟨hu.1, lt_of_le_of_ne (not_lt.1 fun h => ?_) huπ⟩
  exact disjoint_left.1 (disjoint_leftPart_rightPart L H)
    ((cores_subset_parts L H).1 ((upper_subset_cores L H i).2 m hx))
    (hG.mem_rightPart _ u ⟨h, hu.2⟩)

/-- Bands of width `r` round the circles of the left piece lie in the left core. -/
theorem exists_leftStrip :
    ∃ r > 0, ∀ k a, lowerIndex L H k = Sum.inl (Sum.inl a) → ∀ s t : ℝ, |t| ≤ r →
      G k (s, t) ∈ interior (leftCore L H) := by
  set E : Set (GluedSurface L H) := ⋃ a, range (lowerCircle L H (Sum.inl (Sum.inl a)))
  have hE : IsClosed E := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((lowerCircle_spec L H).1 _).isEmbedding.continuous).isClosed
  have hEO : E ⊆ interior (leftCore L H) := iUnion_subset fun a => by
    rintro _ ⟨z, rfl⟩
    exact left_mem_interior_leftCore L H
      (notMem_disc L (alpha_notMem L a z) (closedBall_subset_ball (by norm_num)))
  obtain ⟨r, hr, h⟩ := hG.exists_margin hE isOpen_interior hEO
  refine ⟨r, hr, fun k a hk s t ht => h k s 0 t (by norm_num) ?_ (by simpa using ht)⟩
  have := (hG.core k).subset ⟨s, rfl⟩
  rw [hk] at this
  exact mem_iUnion.2 ⟨a, this⟩

/-- **The regions of the left circles in a slide.**  At a crossing on each left circle, for a
narrow band sum and then a small wave there is one crossing of the wave nearby on each, with the
regions from it through the zero at `π` along the band sum and back through the zero at `0`; they
lie in the left band core, one on each circle. -/
theorem exists_lowerRegions {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H}
    {u₀ w₀ d : ℝ} (hψ : IsBandPath G (circleSet (gluedBased L H).upper) s j ψ u₀ w₀ d)
    (σ : Equiv.Perm (Fin L.genus)) {u : Fin L.genus → ℝ}
    (hu : ∀ l, u l ∈ Ioo 0 (2 * π) ∧ u l ≠ π)
    (hx : ∀ l, G (pieceLower L H i (Sum.inl l)) (u l, 0) ∈ range (leftUpper L H (σ l)))
    {N : Fin L.genus → Set (GluedSurface L H)}
    (hN : ∀ l, N l ∈ 𝓝 (G (pieceLower L H i (Sum.inl l)) (u l, 0))) {ε₁ δ₁ : ℝ} (hε₁ : 0 < ε₁)
    (hδ₁ : 0 < δ₁) :
    ∃ N₁ : Fin L.genus → Set (GluedSurface L H),
      (∀ l, N₁ l ∈ 𝓝 (G (pieceLower L H i (Sum.inl l)) (u l, 0)) ∧ N₁ l ⊆ N l) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          let k := fun l => pieceLower L H i (Sum.inl l)
          let M := fun l => bandCurve G (τ, 0) (k l)
          let c' := fun l => c (k l)
          ∃ y : Fin L.genus → GluedSurface L H,
            (∀ l, y l ∈ N₁ l ∧ range (M l) ∩ range (leftUpper L H (σ l)) ∩ N₁ l = {y l}) ∧
            (∃ (S E : Fin L.genus → Set (GluedSurface L H))
              (Φ : Fin L.genus → GluedSurface L H → ℂ) (Ψ : Fin L.genus → ℂ → GluedSurface L H)
              (φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ),
              (∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l)) (M l)
                (c' l) (S l) (E l) (Φ l) (Ψ l) (φ l)) ∧
              Pairwise (onFun Disjoint S) ∧ (∀ l, S l ⊆ leftBandCore L H G i ε₁ δ₁) ∧
              (∀ l, ∀ p ∈ S l, p ∈ circleSet M ∪ circleSet c' → p ∈ range (M l) ∪ range (c' l)) ∧
              ∀ l, Ψ l (-Complex.I) = y l ∧ Ψ l Complex.I = G (k l) (u l, 0) ∧
                Ψ l (-1) = G (k l) (π, 0)) ∧
            ∃ (S E : Fin L.genus → Set (GluedSurface L H))
              (Φ : Fin L.genus → GluedSurface L H → ℂ) (Ψ : Fin L.genus → ℂ → GluedSurface L H)
              (φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ),
              (∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l))
                (leftLower L H i l) (M l) (S l) (E l) (Φ l) (Ψ l) (φ l)) ∧
              Pairwise (onFun Disjoint S) ∧ (∀ l, S l ⊆ leftBandCore L H G i ε₁ δ₁) ∧
              (∀ l, ∀ p ∈ S l, p ∈ circleSet (leftLower L H i) ∪ circleSet M →
                p ∈ range (leftLower L H i l) ∪ range (M l)) ∧
              ∀ l, Ψ l (-Complex.I) = G (k l) (u l, 0) ∧ Ψ l Complex.I = y l ∧
                Ψ l (-1) = G (k l) (0, 0) := by
  set k := fun l => pieceLower L H i (Sum.inl l) with hk
  have hkinj : Injective k := (pieceLower L H i).injective.comp Sum.inl_injective
  have hup : ∀ l, (gluedBased L H).upper (pieceUpper L H (Sum.inl (σ l))) = leftUpper L H (σ l) :=
    fun l => upper_pieceUpper L H _
  have hcore : ∀ k, range ((gluedBased L H).lower k) = range fun t => G k (t, 0) :=
    fun k => (hG.core k).symm
  have hlow : ∀ l, (gluedBased L H).lower (k l) = leftLower L H i l := fun l =>
    congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _)
  choose N₁ hN₁ hN₁sub hev using fun l => Lower.exists_slideRegions (D := gluedBased L H) hG.bands
    hcore hψ (k l) (pieceUpper L H (Sum.inl (σ l))) (hu l).1 (hu l).2
    (by rw [hup]; exact hx l) (hN l) hε₁
  refine ⟨N₁, fun l => ⟨hN₁ l, hN₁sub l⟩, ?_⟩
  filter_upwards [eventually_all.2 hev] with ε hε
  filter_upwards [eventually_all.2 hε] with η hη c hc
  obtain ⟨r, hr, hstrip⟩ := hG.exists_leftStrip
  filter_upwards [eventually_all.2 fun l => hη l c hc, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < min (min r δ₁) 1 / 3 by positivity))]
    with τ hτ hτ0 hτs
  obtain ⟨hτr, hτδ, hτ1⟩ : 3 * τ < r ∧ 3 * τ < δ₁ ∧ 3 * τ < 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [mem_Iio.1 hτs, min_le_left (min r δ₁) 1,
      min_le_right (min r δ₁) 1, min_le_left r δ₁, min_le_right r δ₁]
  rw [mem_Ioi] at hτ0
  choose y hyN hy h₁ h₂ using hτ
  choose S₁ E₁ Φ₁ Ψ₁ φ₁ hR₁ hS₁ hc₁ hx₁ hv₁ ht₁ using h₁
  choose S₂ E₂ Φ₂ Ψ₂ φ₂ hR₂ hS₂ hx₂ hv₂ ht₂ using h₂
  -- only one band meets a strip, and the strips are in the left band core
  have hstripDisj : ∀ {I I' : Set ℝ} (l l' : Fin L.genus) {p : GluedSurface L H},
      p ∈ G (k l) '' (I ×ˢ Icc (-(3 * τ)) (3 * τ)) → ∀ q : ℝ × ℝ, |q.2| < 1 → G (k l') q = p →
        l' = l := by
    rintro I I' l l' _ ⟨⟨t, t'⟩, ⟨-, ht⟩, rfl⟩ q hq he
    exact hkinj (hG.bands.eq_of_apply_eq (k l') (k l) q (t, t') hq
      ((abs_le.2 ht).trans_lt hτ1) he)
  have hcoreIn : ∀ (l : Fin L.genus) (I : Set ℝ),
      (k l = arcPlace L H (Fin.rev i) → I ⊆ Icc (-ε₁) (π + ε₁)) →
      G (k l) '' (I ×ˢ Icc (-(3 * τ)) (3 * τ)) ⊆ leftBandCore L H G i ε₁ δ₁ := by
    rintro l I hI _ ⟨⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩
    rcases pieceLower_inl (H := H) i l with h | ⟨a, ha⟩
    · refine Or.inr ⟨(t, t'), ⟨hI h ht, ?_, ?_⟩, by simp [hk, h]⟩ <;> linarith [ht'.1, ht'.2]
    · exact Or.inl (interior_subset (hstrip _ a ha t t' ((abs_le.2 ht').trans hτr.le)))
  have hwave : ∀ l' p, p ∈ range (bandCurve G (τ, 0) (k l')) →
      ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G (k l') q = p := fun l' p hp => by
    obtain ⟨t, ht⟩ := (hG.bands.range_bandCurve (τ, 0) (k l')).le hp
    refine ⟨_, ?_, ht⟩
    exact (Isotopy.abs_wave_le _ t).trans_lt (by simp [abs_of_pos hτ0]; linarith)
  have hcoreMem : ∀ l' p, p ∈ range (leftLower L H i l') →
      ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G (k l') q = p := fun l' p hp => by
    obtain ⟨t, ht⟩ := (hcore (k l')).subset (show p ∈ range ((gluedBased L H).lower (k l')) by
      rwa [hlow])
    exact ⟨(t, 0), by simp, ht⟩
  have hangle : ∀ l, k l = arcPlace L H (Fin.rev i) → u l ∈ Ioo 0 π := fun l h =>
    hG.mem_Ioo_of_crossing i (hu l).1 (hu l).2 (m := σ l) (by
      rw [← show pieceLower L H i (Sum.inl l) = _ from h]
      exact hx l)
  have hrest : ∀ {A : Set (GluedSurface L H)}, circleSet (leftUpper L H) ⊆ A →
      ∀ {a b e : Circle → GluedSurface L H} {R F : Set (GluedSurface L H)}
      {Φ : GluedSurface L H → ℂ} {Ψ : ℂ → GluedSurface L H}
      {φ : OpenPartialHomeomorph (GluedSurface L H) ℂ},
      HS.IsTranslateRegion A a b e R F Φ Ψ φ →
      HS.IsTranslateRegion (circleSet (leftUpper L H)) a b e R F Φ Ψ φ :=
    fun {A} hA {a b e R F Φ Ψ φ} h =>
    { h with
      isClosed_rest := by
        have he : (circleSet (leftUpper L H) ∩ R) \ F =
            circleSet (leftUpper L H) ∩ ((A ∩ R) \ F) := by
          refine Subset.antisymm ?_ fun p hp => ⟨⟨hp.1, hp.2.1.2⟩, hp.2.2⟩
          rintro p ⟨⟨hp, hpR⟩, hpF⟩
          exact ⟨hp, ⟨hA hp, hpR⟩, hpF⟩
        rw [he]
        exact (isClosed_iUnion_of_finite fun a => (isCompact_range
          ((upperCircle_spec L H).1 _).isEmbedding.continuous).isClosed).inter h.isClosed_rest }
  have hleft : circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper :=
    iUnion_subset fun a p hp =>
      mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl a)).symm).subset hp⟩
  refine ⟨y, fun l => ⟨hyN l, by rw [← hup l]; exact hy l⟩,
    ⟨S₁, E₁, Φ₁, Ψ₁, φ₁, fun l => hrest hleft (by rw [← hup l]; exact hR₁ l), ?_, ?_, ?_,
    fun l => ⟨hx₁ l, hv₁ l, ht₁ l⟩⟩, S₂, E₂, Φ₂, Ψ₂, φ₂, fun l =>
      hrest hleft (by rw [← hup l, ← hlow l]; exact hR₂ l), ?_, ?_, ?_,
    fun l => ⟨hx₂ l, hv₂ l, ht₂ l⟩⟩
  · refine fun l l' hll => disjoint_left.2 fun p hp hp' => hll ?_
    obtain ⟨⟨t, t'⟩, ⟨-, ht⟩, he⟩ := hS₁ l hp
    exact hstripDisj (I' := univ) l' l (hS₁ l' hp') _ ((abs_le.2 ht).trans_lt hτ1) he
  · refine fun l => (hS₁ l).trans (hcoreIn l _ fun h => ?_)
    have := hangle l h
    exact Icc_subset_Icc (by linarith [le_min this.1.le Real.pi_pos.le])
      (by linarith [max_le this.2.le (le_refl π)])
  · rintro l p hp (h | h) <;> obtain ⟨l', hl'⟩ := mem_iUnion.1 h
    · obtain ⟨q, hq, he⟩ := hwave l' p hl'
      exact Or.inl (hstripDisj (I' := univ) l l' (hS₁ l hp) q hq he ▸ hl')
    · exact Or.inr (hkinj (hc₁ l (k l') ⟨p, hp, hl'⟩) ▸ hl')
  · refine fun l l' hll => disjoint_left.2 fun p hp hp' => hll ?_
    obtain ⟨⟨t, t'⟩, ⟨-, ht⟩, he⟩ := hS₂ l hp
    exact hstripDisj (I' := univ) l' l (hS₂ l' hp') _ ((abs_le.2 ht).trans_lt hτ1) he
  · refine fun l => (hS₂ l).trans (hcoreIn l _ fun h => ?_)
    have := hangle l h
    rw [if_pos this.2]
    exact Icc_subset_Icc le_rfl (by linarith [this.2])
  · rintro l p hp (h | h) <;> obtain ⟨l', hl'⟩ := mem_iUnion.1 h
    · obtain ⟨q, hq, he⟩ := hcoreMem l' p hl'
      exact Or.inl (hstripDisj (I' := univ) l l' (hS₂ l hp) q hq he ▸ hl')
    · obtain ⟨q, hq, he⟩ := hwave l' p hl'
      exact Or.inr (hstripDisj (I' := univ) l l' (hS₂ l hp) q hq he ▸ hl')

end IsNeckBands

end FloerTheory.BorderedUniqueness.Cap

end
