import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance

/-!
# The total linking number read from a diagram

`Canon.LinkDiagram.totalLinkingNumber` is half the sum of the signs of the crossings of a code
between different components. The official `Knot.Link.totalLinkingNumber` is the sum of the linking
numbers of a link in space over its pairs of components. They are equal whenever the code is a
diagram of the link.

## Main results

* `Published2.Links.Diagram.totalLinkingNumber_eq_of_isDiagramOf`: for every link that a planar code
  draws; there is such a link by `exists_link_totalLinkingNumber_eq`.
* `Published2.Links.Diagram.totalLinkingNumber_eq_of_isProjectionOf`: for the projections of the
  proofs.
-/

open scoped Manifold

namespace Published2.Links.Diagram

open _root_.Diagram PD

variable {D : Canon.LinkDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Total linking numbers agree.** If a planar oriented code is a diagram of a link in space, then
half the sum of the signs of its crossings between different components is the sum of the linking
numbers of the pairs of components of the link. -/
theorem totalLinkingNumber_eq_of_isDiagramOf (h : D.IsPlanar)
    (hL : (ofUnoriented D.toUnorientedDiagram h).IsDiagramOf (ofLinkOrientation D h) L) :
    D.totalLinkingNumber = L.totalLinkingNumber := by
  classical
  have hs := hL.sum_sign_mixed_eq
  have h2 : ∑ c, D.mixedSign c = 2 * L.totalLinkingNumber := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans hs
    rw [sign_ofLinkOrientation, Canon.LinkDiagram.mixedSign]
    have hR : D.componentSetoid = StateCircles.circleSetoid
        (ofUnoriented D.toUnorientedDiagram h).edge (ofUnoriented D.toUnorientedDiagram h).opp :=
      congrArg Relation.EqvGen.setoid
        (funext fun x => funext fun y => propext (or_congr eq_comm eq_comm))
    exact if_congr (Iff.of_eq (congrArg (fun R : Setoid _ => R (c, 0) (c, 1)) hR)) rfl rfl
  rw [D.totalLinkingNumber_eq_sum, h2]
  push_cast
  ring

/-- Every planar oriented code is a diagram of a link in space, and the total linking number read
from the code is that of the link. -/
theorem exists_link_totalLinkingNumber_eq (h : D.IsPlanar) :
    ∃ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (ofUnoriented D.toUnorientedDiagram h).IsDiagramOf (ofLinkOrientation D h) L ∧
        D.totalLinkingNumber = L.totalLinkingNumber := by
  obtain ⟨n, L, hL⟩ := exists_isDiagramOf _ (ofLinkOrientation D h)
  exact ⟨n, L, hL, totalLinkingNumber_eq_of_isDiagramOf h hL⟩

/-- The same for the projections of the proofs: the code is the vertical projection of the link,
read in period one. -/
theorem totalLinkingNumber_eq_of_isProjectionOf (hD : D.IsProjectionOf L.toPeriodOne) :
    D.totalLinkingNumber = L.totalLinkingNumber := by
  obtain ⟨E, hE, h, hP⟩ := isProjectionOf_toPeriodOne_iff.1 hD
  exact totalLinkingNumber_eq_of_isDiagramOf h ⟨E, hP, hE.isDiagramOf⟩

end Published2.Links.Diagram
