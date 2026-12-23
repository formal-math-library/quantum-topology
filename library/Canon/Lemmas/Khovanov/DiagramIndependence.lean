/-
Rasmussen's invariant does not depend on the diagram of a knot of the 3-sphere.
-/
import Canon.Lemmas.Khovanov.MoveInvariance
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Diagram.PlaneLift

/-!
# Rasmussen's invariant of a knot of the 3-sphere

Two oriented diagrams of one knot of the 3-sphere are joined by a chain of relabellings and
oriented Reidemeister moves through planar codes (`Diagram.PD.IsDiagramOf.planarChain`), along
which the numbers `s_min`, `s_max` and Rasmussen's invariant `s` do not change.  So Rasmussen's
invariant is the same for all oriented diagrams of the knot
(`KhovanovB.rasmussenS_eq_of_isDiagramOfSphere`).
-/

open scoped Manifold

namespace KhovanovB

open Diagram Diagram.PD

variable {k : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- Two oriented diagrams of one link of the 3-sphere are joined by a chain of relabellings and
oriented Reidemeister moves through planar codes. -/
private theorem planarChain_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) :
    PlanarChain (⟨D, o⟩ : Σ D : PD, D.Orientation) ⟨D', o'⟩ := by
  obtain ⟨L, hK, Dp, hpres, hdiag⟩ := hD
  obtain ⟨L', hK', hL'⟩ := hD'
  have hiso := Knot.Link.isotopic_of_isotopic_toSphere_both hK hK'
  exact IsDiagramOf.planarChain ⟨Dp, hpres, hdiag.of_isotopic hiso⟩ hL'

/-- **Rasmussen's invariant does not depend on the diagram.**  Rasmussen's invariant is the same
for all oriented diagrams of a link of the 3-sphere. -/
theorem rasmussenS_eq_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) : rasmussenS D o = rasmussenS D' o' :=
  rasmussenS_eq_of_planarChain (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) (planarChain_of_isDiagramOfSphere hD hD')

end KhovanovB
