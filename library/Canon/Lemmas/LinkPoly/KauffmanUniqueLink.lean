/-
Uniqueness of the Kauffman polynomial on the diagrams of links of the 3-sphere.
-/
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.CircleCard

/-!
# The Kauffman polynomial of a link is well defined

The defining properties of the Kauffman polynomial constrain a function on oriented codes only on
the planar codes other than the empty one, and there they determine it when the parameter `z` is
a regular element (`LinkPoly.IsKauffmanF.eq_of_isPlanar`).  A code that is a diagram of a link of
the 3-sphere with at least one component is such a code, so two functions with these properties
take the same value on it.

* `LinkPoly.IsKauffmanF.eq_of_isDiagramOfSphere`: two Kauffman polynomials with the same
  parameters agree on every diagram of a link of the 3-sphere that is not the empty link.
-/

open scoped Manifold

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- **The Kauffman polynomial of a link is well defined.**  Two functions on oriented diagrams
that are both the Kauffman polynomial with parameters `a` and `z`, with `z` regular, take the
same value on every diagram of a link of the 3-sphere with at least one component: such a
diagram is a planar code, and it is not the empty code because it has as many components as the
link. -/
theorem IsKauffmanF.eq_of_isDiagramOfSphere {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F F' : (Σ D : PD, D.Orientation) → R} (h : IsKauffmanF a z F) (h' : IsKauffmanF a z F')
    {k : ℕ} (hk : 1 ≤ k)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) : F ⟨P, o⟩ = F' ⟨P, o⟩ := by
  refine h.eq_of_isPlanar hz h' P o hP.isPlanar ?_
  have h1 := hP.numComponents_eq
  have h2 := P.numComponents_eq_zero_iff
  omega

end LinkPoly
