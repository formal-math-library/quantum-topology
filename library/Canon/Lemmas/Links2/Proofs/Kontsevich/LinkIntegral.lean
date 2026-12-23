import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Links2.Proofs.Kontsevich.Normalized

/-!
# The Kontsevich integral of links

`Canon.Link.IsKontsevichIntegral` and `Canon.Link.IsRenormalizedKontsevichIntegral` are relations
between a link of period one and a series of unframed chord diagrams. A link that is not a Morse
link is related to no series, a Morse link to exactly one: the official `Kontsevich.integral` and
`Kontsevich.normalizedIntegral` of the same link with period `2π`.

## Main results

* `Published2.Links.Kontsevich.isKontsevichIntegral_iff`
* `Published2.Links.Kontsevich.isRenormalizedKontsevichIntegral_iff`
-/

open scoped Manifold
open Canon.FiniteType (Skeleton ChordSpace)
open Knot.Link (ofPeriodOne)

namespace Published2.Links.Kontsevich

section

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
  {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}

/-- The series related to an official link, read in period one, by
`Canon.Link.IsKontsevichIntegral` is the official Kontsevich integral if the link is a Morse link,
and there is none otherwise. -/
theorem isKontsevichIntegral_toPeriodOne_iff :
    L.toPeriodOne.IsKontsevichIntegral Z ↔
      L.IsMorse ∧ ChordDiagram.unframedSeriesEquiv Z = _root_.Kontsevich.integral L := by
  have key : ∀ {Z}, L.toPeriodOne.IsKontsevichIntegral Z →
      L.IsMorse ∧ ChordDiagram.unframedSeriesEquiv Z = _root_.Kontsevich.integral L := fun h ↦
    have hL := (Knot.Link.isMorse_toPeriodOne_iff L).1 h.1
    ⟨hL, _root_.Kontsevich.ofUnframedTerms_eq_integral L hL h⟩
  refine ⟨key, fun ⟨hL, hZ⟩ ↦ ?_⟩
  obtain ⟨Z', hZ'⟩ := Canon.Link.exists_isKontsevichIntegral
    ((Knot.Link.isMorse_toPeriodOne_iff L).2 hL)
  obtain rfl : Z = Z' := ChordDiagram.unframedSeriesEquiv.injective (hZ.trans (key hZ').2.symm)
  exact hZ'

/-- The series related to an official link, read in period one, by
`Canon.Link.IsRenormalizedKontsevichIntegral` is the official normalised Kontsevich integral if the
link is a Morse link, and there is none otherwise. -/
theorem isRenormalizedKontsevichIntegral_toPeriodOne_iff :
    L.toPeriodOne.IsRenormalizedKontsevichIntegral Z ↔
      L.IsMorse ∧ ChordDiagram.unframedSeriesEquiv Z = _root_.Kontsevich.normalizedIntegral L := by
  have key : L.toPeriodOne.IsRenormalizedKontsevichIntegral Z ↔
      Z ∈ Canon.Kontsevich.normalizedIntegrals fun i s ↦ L i (2 * Real.pi * s) := by
    constructor
    · rintro ⟨Y, H, hY, hH, e⟩
      exact ⟨Y, H, Canon.Kontsevich.isMorseCurves_curve hY.1, hH, hY.2, e⟩
    · rintro ⟨Y, H, hL, hH, hY, e⟩
      exact ⟨Y, H, ⟨fun i ↦ hL.morse i, hY⟩, hH, e⟩
  have hs : L.IsMorse → (L.toPeriodOne.IsRenormalizedKontsevichIntegral Z ↔
      ChordDiagram.unframedSeriesEquiv Z = _root_.Kontsevich.normalizedIntegral L) := fun hL ↦ by
    rw [key, normalizedIntegrals_eq_singleton L hL, Set.mem_singleton_iff,
      LinearEquiv.eq_symm_apply]
  constructor
  · intro h
    obtain ⟨_, _, hY, _⟩ := id h
    have hL := (Knot.Link.isMorse_toPeriodOne_iff L).1 hY.1
    exact ⟨hL, (hs hL).1 h⟩
  · exact fun ⟨hL, h⟩ ↦ (hs hL).2 h

end

variable (M : Canon.Link) {Z : ∀ m, ChordSpace ℂ (Skeleton.circles M.numComponents) m}

/-- The series `Canon.Link.IsKontsevichIntegral` relates to a link of period one is the official
Kontsevich integral of the link, reparametrised to period `2π`, if it is a Morse link. Otherwise
there is none. -/
theorem isKontsevichIntegral_iff :
    M.IsKontsevichIntegral Z ↔ (ofPeriodOne M (Equiv.refl _)).IsMorse ∧
      ChordDiagram.unframedSeriesEquiv Z =
        _root_.Kontsevich.integral (ofPeriodOne M (Equiv.refl _)) := by
  obtain ⟨n, L, rfl⟩ : ∃ n, ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.toPeriodOne = M := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne M⟩
  rw [Knot.Link.ofPeriodOne_toPeriodOne]
  exact isKontsevichIntegral_toPeriodOne_iff L

/-- The series `Canon.Link.IsRenormalizedKontsevichIntegral` relates to a link of period one is the
official normalised Kontsevich integral of the link, reparametrised to period `2π`, if it is a Morse
link. Otherwise there is none. -/
theorem isRenormalizedKontsevichIntegral_iff :
    M.IsRenormalizedKontsevichIntegral Z ↔ (ofPeriodOne M (Equiv.refl _)).IsMorse ∧
      ChordDiagram.unframedSeriesEquiv Z =
        _root_.Kontsevich.normalizedIntegral (ofPeriodOne M (Equiv.refl _)) := by
  obtain ⟨n, L, rfl⟩ : ∃ n, ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.toPeriodOne = M := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne M⟩
  rw [Knot.Link.ofPeriodOne_toPeriodOne]
  exact isRenormalizedKontsevichIntegral_toPeriodOne_iff L

end Published2.Links.Kontsevich
