/-
The Khovanov spectrum and the third Reidemeister move, through a bigon and a lens.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Diagram.LensFlip
import Canon.Lemmas.Diagram.LensMove
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.SpectrumBigon
import Canon.Lemmas.Khovanov.SpectrumIndependent
import Canon.Lemmas.Khovanov.SpectrumLens
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The Khovanov spectrum and the third Reidemeister move

Let the oriented diagram code `Y` be the oriented code `X` with a strand moved across a
crossing.  The Khovanov spectra of `X` and `Y` are compared through a third code `B`: the code
`X` with one of the two lower strands of the triangle pushed once more over the other, beyond
the third strand (`Diagram.PD.FlipsOrientedTriangle.exists_isLensAt`).  The code `B` is `X` with
a bigon added, so the second Reidemeister move compares the spectra of `X` and of `B`
(`KhovanovB.exists_stablyEquivalent_of_orientedBigon`).  In `B` the two strands bound a lens
through which the third strand passes (`Diagram.PD.IsLensAt`), and `B` with the two crossings of
the lens smoothed along the braid (`Diagram.PD.lensSmoothed`) is a relabelling of `Y`; the
spectra of `B` and of `Y` are compared in `Canon/Lemmas/Khovanov/SpectrumLens.lean`.  The
orientation of `Y` enters only through the numbers of its positive and of its negative
crossings, which are those of `X`, and one less than those of `B`.  The two comparisons are
joined by the independence of the spectrum of `B` from the choices
(`KhovanovB.IsSpectrum.stablyEquivalent`).

## Main results

* `KhovanovB.exists_stablyEquivalent_of_flipsOrientedTriangle`: in every quantum grading, some
  Khovanov spectrum of a diagram is stably equivalent to some Khovanov spectrum of the diagram
  with a strand moved across a crossing.
-/

namespace KhovanovB

open Diagram

/-- **The Khovanov spectrum and the third Reidemeister move.**  Let the oriented code `Y` be
the oriented code `X` with a strand moved across a crossing.  Then, in every quantum grading
`j`, some Khovanov spectrum of `X` is stably equivalent to some Khovanov spectrum of `Y`.

The two codes are compared through the code `B` in which one of the two lower strands of the
triangle is pushed once more over the other, beyond the third strand: `B` is `X` with a bigon
added, and `Y` is `B` with the two crossings of a lens smoothed. -/
theorem exists_stablyEquivalent_of_flipsOrientedTriangle {tm tb mb : Bool}
    {X Y : Σ D : PD, D.Orientation} (h : PD.FlipsOrientedTriangle tm tb mb X Y) (j : ℤ) :
    ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T := by
  obtain ⟨B, ⟨parallel, firstPositive⟩, mirror, a, hpq, hXB, hlens, hiso⟩ := h.exists_isLensAt
  obtain ⟨S, T, hS, hT, hST⟩ := exists_stablyEquivalent_of_orientedBigon hXB j
  have hXY : PD.IsOrientedMove (.inr (.inr (tm, tb, mb))) X Y := h
  have hB := card_filter_sign_of_orientedBigon hXB
  have hp : (Finset.univ.filter fun c => B.1.sign B.2 c = 1).card =
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card + 1 := by
    rw [hB.1, PD.card_filter_sign_eq_of_isOrientedMove_triangle hXY 1]
  have hn : (Finset.univ.filter fun c => B.1.sign B.2 c = -1).card =
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card + 1 := by
    rw [hB.2, PD.card_filter_sign_eq_of_isOrientedMove_triangle hXY (-1)]
  obtain ⟨S', T', hS', hT', hST'⟩ :=
    Lens.exists_stablyEquivalent_of_isLensAt hlens hpq hiso hp hn j
  exact ⟨S, T', hS, hT', hST.trans ((hT.stablyEquivalent hS').trans hST')⟩

end KhovanovB
