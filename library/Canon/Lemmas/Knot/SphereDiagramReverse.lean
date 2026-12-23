/-
Diagrams of reversed links in the 3-sphere.
-/
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.Sphere

/-!
# Diagrams of reversed links in the 3-sphere

## Main results

* `Diagram.PD.IsDiagramOfSphere.reverse`
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-! ### Reversal -/

/-- A diagram of a link in the 3-sphere, with the direction bit of every dart negated, is a
diagram of the link with all its components reversed. -/
theorem IsDiagramOfSphere.reverse
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) {o' : P.Orientation} (ho : ∀ d, o'.out d = !o.out d) :
    P.IsDiagramOfSphere o' K.reverse := by
  obtain ⟨L, hK, hL⟩ := h
  refine ⟨L.reverse, ?_, hL.reverse ho⟩
  rw [Knot.Link.toSphere_reverse]
  exact hK.reverse

end PD

end Diagram
