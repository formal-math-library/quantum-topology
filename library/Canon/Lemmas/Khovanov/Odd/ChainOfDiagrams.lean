/-
Diagrams of isotopic links of the 3-sphere are joined by chains of moves through planar codes.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Reidemeister.Assembly

/-!
# From isotopic links to chains of moves

Reidemeister's theorem in the form used by the invariance of odd Khovanov homology: diagrams of
two isotopic links of the 3-sphere are joined by relabellings and oriented moves through planar
codes.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {n : ℕ} {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- **Diagrams of isotopic links of the 3-sphere are joined by a chain of moves.** -/
theorem IsDiagramOfSphere.planarChain_of_isotopic (h : L.IsotopicB L')
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L') :
    PlanarChain (⟨D, o⟩ : Σ D : PD, D.Orientation) ⟨D', o'⟩ := by
  obtain ⟨K, hK, P, hpres, hdiag⟩ := hD
  obtain ⟨K', hK', hK'D⟩ := hD'
  have hiso := Knot.Link.isotopic_of_isotopic_toSphere_both hK (h.trans hK')
  exact IsDiagramOf.planarChain ⟨P, hpres, hdiag.of_isotopic hiso⟩ hK'D

end PD

end Diagram
