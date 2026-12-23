/-
Seifert's algorithm for positive diagrams.
-/
import Canon.Diagram.Positive
import Canon.Lemmas.Knot.SeifertAlgorithm.Main
import Canon.Lemmas.Knot.SeifertAlgorithm.BandModel
import Canon.Lemmas.Knot.SeifertAlgorithm.Planar
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Diagram.CircleCard

/-!
# Seifert's algorithm for positive diagrams

A knot of the 3-sphere with a positive diagram of `n` crossings whose smoothing along the
orientation has `O` circles is isotopic to the image of a knot of `ℝ³` with a Seifert surface of
genus `g` such that `2 g + O = n + 1`.

## Main statements

* `Knot.exists_isSeifertSurface_of_isPositive`.
-/

open Set Metric
open scoped ContDiff Manifold

namespace Knot

open SeifertAlgorithm in
/-- **Seifert's algorithm for a positive diagram.**  A knot `K` of the 3-sphere with a positive
diagram `(P, o)` is isotopic to the image of a knot `L` of `ℝ³` which has a Seifert surface of
some genus `g` such that `2 g` plus the number of circles of the all-`A` state of `P` is the
number of crossings of `P` plus one. -/
theorem exists_isSeifertSurface_of_isPositive
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
    (o : P.Orientation) (hD : P.IsDiagramOfSphere o K) (hpos : P.IsPositive o) :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (g : ℕ), K.IsotopicB L.toSphere ∧ IsSeifertSurface L F ∧ Surface.IsOfType F g 1 0 ∧
        2 * g + P.numCircles (fun _ => false) = P.numCrossings + 1 := by
  obtain ⟨L, hKL, hPL⟩ := hD
  obtain ⟨S, L', hS, hedge, hiso⟩ := exists_seifertPicture bandModel hPL
  obtain ⟨F, g, hF, hg, hcount⟩ := hS.exists_isSeifertSurface L' hedge
  refine ⟨L', F, g, hKL.trans hiso.toSphere, hF, hg, ?_⟩
  have hstate : P.seifertResolution o = fun _ => false := funext fun c => by
    rw [Diagram.PD.seifertResolution, hpos c]
    rfl
  rw [Diagram.PD.card_circle, Fintype.card_fin, hstate] at hcount
  exact hcount

end Knot
