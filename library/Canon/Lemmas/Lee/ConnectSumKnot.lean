/-
Rasmussen's invariant of a connected sum of knots in the 3-sphere.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.DiagramIndependence
import Canon.Lemmas.Knot.SumPositionCodes
import Canon.Lemmas.Lee.CircleInvariant
import Canon.Lemmas.Lee.ConnectSum
import Canon.Lemmas.Lee.Corner

/-!
# Rasmussen's invariant is additive under connected sum

If the knot `K` of the 3-sphere is a connected sum of the knots `K₁` and `K₂`, then Rasmussen's
invariants of diagrams of the three knots satisfy `s(K) = s(K₁) + s(K₂)`
(`KhovanovB.rasmussenS_of_isSphereConnectedSum`).

The three knots have diagrams of which the third is the connected sum of the codes of the first
two (`Knot.IsSphereConnectedSum.exists_codes`), where the invariant is additive
(`KhovanovB.rasmussenS_connectSum`); if one of the two codes has no crossing, its invariant is `0`
(`KhovanovB.rasmussenS_of_numCrossings_eq_zero`) and the other code is a diagram of the sum.  The
invariant does not depend on the diagram of a knot (`KhovanovB.rasmussenS_eq_of_isDiagramOfSphere`).
-/

open scoped Manifold

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- **Rasmussen's invariant is additive under connected sum.**  Let the knot `K` of the 3-sphere
be a connected sum of the knots `K₁` and `K₂`, and let `(D, o)`, `(D₁, o₁)`, `(D₂, o₂)` be
oriented diagrams of `K`, `K₁`, `K₂`.  Then `s(D, o) = s(D₁, o₁) + s(D₂, o₂)`. -/
theorem rasmussenS_of_isSphereConnectedSum
    {K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K) {D₁ D₂ D : PD} {o₁ : D₁.Orientation}
    {o₂ : D₂.Orientation} {o : D.Orientation} (hD₁ : D₁.IsDiagramOfSphere o₁ K₁)
    (hD₂ : D₂.IsDiagramOfSphere o₂ K₂) (hD : D.IsDiagramOfSphere o K) :
    rasmussenS D o = rasmussenS D₁ o₁ + rasmussenS D₂ o₂ := by
  obtain ⟨P₁, P₂, p₁, p₂, hP₁, hP₂, hP⟩ := hK.exists_codes
  have e₁ : rasmussenS D₁ o₁ = rasmussenS P₁ p₁ := rasmussenS_eq_of_isDiagramOfSphere hD₁ hP₁
  have e₂ : rasmussenS D₂ o₂ = rasmussenS P₂ p₂ := rasmussenS_eq_of_isDiagramOfSphere hD₂ hP₂
  rw [e₁, e₂]
  rcases hP with ⟨hn, hQ⟩ | ⟨hn, hQ⟩ | ⟨a, b, ha, hb, hQ⟩
  · rw [rasmussenS_of_numCrossings_eq_zero p₁ hP₁.isPlanar hn hP₁.numComponents_eq, zero_add]
    exact rasmussenS_eq_of_isDiagramOfSphere hD hQ
  · rw [rasmussenS_of_numCrossings_eq_zero p₂ hP₂.isPlanar hn hP₂.numComponents_eq, add_zero]
    exact rasmussenS_eq_of_isDiagramOfSphere hD hQ
  · rw [← rasmussenS_connectSum p₁ p₂ (ha.trans hb.symm) hP₁.isPlanar hP₂.isPlanar hQ.isPlanar
      hP₁.numComponents_eq hP₂.numComponents_eq hQ.numComponents_eq]
    exact rasmussenS_eq_of_isDiagramOfSphere hD hQ

end KhovanovB
