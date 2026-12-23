import Canon.Published2.VirtualLink.OfLink
import Canon.Virtual.GaussDiagramOf.Proofs

/-!
# The virtual link of a link in Euclidean space

`Virtual.virtualOf` is the class of the Gauss diagram of one chosen plane diagram of a link; the
official `Published2.VirtualLink.ofLink` is the union of the classes of the Gauss diagrams of all
its plane diagrams.
-/

open scoped Manifold

namespace Published2.Links.Virtual

/-- **Virtual links of classical links agree**: for every link in `ℝ³` the class of the Gauss
diagram of a chosen plane diagram is the official virtual link of the link. -/
theorem virtualOf_eq_ofLink {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    _root_.Virtual.virtualOf L = Published2.VirtualLink.ofLink L :=
  have h := (_root_.Virtual.exists_diagram_gaussDiagram L).choose_spec.choose_spec
  _root_.Virtual.linkClass_eq ⟨_, _, h.1, h.2, .refl _⟩

end Published2.Links.Virtual
