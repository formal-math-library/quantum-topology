/-
The explicit knot `5_2` and the official knots `5_2` are the same up to isotopy.
-/
import Canon.Knot.SmallTwistKnots
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TwistKnotPlats

/-!
# The knot `5_2` as an explicit curve

The knots `5_2` of the 3-sphere are defined by their diagrams.  They are the knots isotopic to the
image of the explicit closed curve `Knot.fiveTwoPlat` or to its mirror image, up to direction.

## Main results

* `Published3.Links.FiveTwoPlat.exists_isDiagramOfSphere_iff`: the links of the 3-sphere with a
  given undirected diagram are those isotopic to one of them.
* `Published3.Links.FiveTwoPlat.isFiveTwo_iff`: the knots `5_2`.
-/

open scoped Manifold
open Diagram Knot

namespace Published3.Links.FiveTwoPlat

/-- If `P` is a diagram of the link `L` of `ℝ³`, then it is, with some directions, a diagram of just
those links of the 3-sphere that are isotopic to `L` up to the numbering and the directions of the
components. -/
theorem exists_isDiagramOfSphere_iff {P : PD} {o : P.Orientation} {k : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} (h : P.IsDiagramOf o L)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    (∃ o' : P.Orientation, P.IsDiagramOfSphere o' K) ↔ L.toSphere.UnorientedEquivalent K := by
  constructor
  · rintro ⟨o', L', hK, hL'⟩
    obtain ⟨ε, hε⟩ := h.exists_reorient o'
    have h1 : L.UnorientedEquivalent (L.reorient ε) := ⟨1, ε, .refl _⟩
    obtain ⟨σ, ε', h2⟩ := h1.trans (hε.equivalent hL').unorientedEquivalent
    exact ⟨σ, ε', h2.toSphere.trans hK.symm⟩
  · rintro ⟨σ, ε, hK⟩
    obtain ⟨o', ho'⟩ := Skein.KauffmanSphere.isDiagramOf_reorient (h.reindex σ) ε
    refine ⟨o', (L.reindex σ).reorient ε, ?_, ho'⟩
    rw [Link.toSphere_reorient, Link.toSphere_reindex]
    exact hK.symm

set_option maxRecDepth 100000 in
/-- The mirror image of the explicit curve `Knot.fiveTwoPlat` has, with some direction, the diagram
of the double twist knot `J(-2, 3)`. -/
private theorem exists_isDiagramOf_mirror :
    ∃ o, (doubleTwistDiagram (-2) 3).IsDiagramOf o fiveTwoPlat.mirror := by
  have hi : (doubleTwistDiagram 2 (-3)).mirror.Iso (doubleTwistDiagram (-2) 3) := by decide
  obtain ⟨D, hD, hL⟩ := PD.IsDiagramOf.mirror isDiagramOf_fiveTwoPlat
  obtain ⟨o, ho⟩ := hD.of_iso hi
  exact ⟨o, D, ho, hL⟩

/-- **The knots `5_2`.** A knot of the 3-sphere is the knot `5_2` exactly if, up to its direction,
it is isotopic to the image of the explicit curve `Knot.fiveTwoPlat` or of its mirror image. -/
theorem isFiveTwo_iff (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsFiveTwo K ↔ fiveTwoPlat.toSphere.UnorientedEquivalent K ∨
      fiveTwoPlat.mirror.toSphere.UnorientedEquivalent K := by
  obtain ⟨o, ho⟩ := exists_isDiagramOf_mirror
  exact or_congr (exists_isDiagramOfSphere_iff isDiagramOf_fiveTwoPlat K)
    (exists_isDiagramOfSphere_iff ho K)

end Published3.Links.FiveTwoPlat
