/-
The framed Kontsevich integral of a framed link: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.CircleAlgebra
import Canon.Lemmas.Links2.Proofs.Kontsevich.Modified
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition

/-!
# The framed Kontsevich integral of a framed link

The relation `Canon.SpatialFramedLink.IsFramedKontsevichIntegral` of the proofs, between a framed
link of period one and a series of chord diagrams, holds for Morse links only.  For a Morse link it
holds for exactly one series, the official framed Kontsevich integral
`Kontsevich.framedLinkIntegral` of the link.  The official integral is defined for the other links
too, by isotopy.

The correction `Canon.Link.maximaCorrection` for the maxima of the height, which the proofs use in
the definition, consists of official connected sums, for every link and all series.  The correction
of the integral of a Morse link by the inverse of the integral of the hump is the official
`Kontsevich.finalIntegral`.

## Main statements

* `Published2.Links.FramedKontsevich.isFramedKontsevichIntegral_iff`
* `Published2.Links.FramedKontsevich.unframedSeriesEquiv_maximaCorrection`
* `Published2.Links.FramedKontsevich.maximaCorrection_eq_finalIntegral`
-/

open scoped Manifold
open Canon.FiniteType (Skeleton ChordSpace FramedChordSpace UnframedCircleSeries)
open Knot.Link (ofPeriodOne)

namespace Published2.Links.FramedKontsevich

/-- **A series is the framed Kontsevich integral of a framed link in the sense of the proofs exactly
if the link is a Morse link and the series is the official framed Kontsevich integral.** -/
theorem isFramedKontsevichIntegral_iff (F : Canon.SpatialFramedLink)
    (J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    F.IsFramedKontsevichIntegral J ↔ F.toLink.IsMorse ∧ Kontsevich.framedSeriesEquiv J =
      _root_.Kontsevich.framedLinkIntegral (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)) := by
  rw [Kontsevich.isFramedKontsevichIntegral_iff, ← Kontsevich.isMorse_ofPeriodOne_iff]
  refine and_congr_right fun h => ?_
  rw [← SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse h]
  rfl

/-- **The correction of a series of chord diagrams for the maxima of a link** is the official
connected sum along each circle with a power of the correcting series, the exponent being half the
official number of critical points, for every link and all series. -/
theorem unframedSeriesEquiv_maximaCorrection (L : Canon.Link) (ν : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    ChordDiagram.unframedSeriesEquiv (L.maximaCorrection ν Y) =
      (List.finRange L.numComponents).foldr
        (fun i => ChordDiagram.Completed.connectedSum i (CircleAlgebra.unframedSeriesEquiv ℂ ν ^
          (_root_.Kontsevich.numCritical (ofPeriodOne L (Equiv.refl _)) i / 2)))
        (ChordDiagram.unframedSeriesEquiv Y) := by
  obtain ⟨n, L, rfl⟩ : ∃ n, ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L'.toPeriodOne = L := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne L⟩
  rw [Knot.Link.ofPeriodOne_toPeriodOne]
  refine (_root_.ChordDiagram.Completed.ofUnframedTerms_foldr (k := n)
    (fun i => ν ^ (L.toPeriodOne.numCriticalPoints i / 2)) (List.finRange n) Y).trans ?_
  simp only [_root_.ChordDiagram.Completed.ofCircleSeries_pow,
    Knot.Link.numCriticalPoints_toPeriodOne]
  rfl

/-- **The integral of a Morse link, corrected for the maxima by the inverse of the integral of the
hump, is the official final Kontsevich integral.** -/
theorem maximaCorrection_eq_finalIntegral {L : Canon.Link}
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m} (hZ : L.IsKontsevichIntegral Z)
    {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1) :
    ChordDiagram.unframedSeriesEquiv (L.maximaCorrection ν Z) =
      _root_.Kontsevich.finalIntegral (ofPeriodOne L (Equiv.refl _)) :=
  (Kontsevich.ofUnframedTerms_maximaCorrection_ofPeriodOne L hZ hH hν).trans
    (_root_.Kontsevich.finalIntegral_of_isMorse
      ((Kontsevich.isMorse_ofPeriodOne_iff L).2 hZ.1)).symm

end Published2.Links.FramedKontsevich
