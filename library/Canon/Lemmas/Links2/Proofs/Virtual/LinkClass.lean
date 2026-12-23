import Canon.Bridge.Proofs.Virtual.LinkClass
import Canon.Published2.VirtualLink.GaussDiagram

/-!
# The virtual link of a Gauss diagram

`Virtual.linkClass` and the official `Published2.VirtualLink.ofGaussDiagram` both assign to a Gauss
diagram the virtual link that it represents.
-/

namespace Published2.Links.Virtual

/-- **Virtual links of Gauss diagrams agree**: for every Gauss diagram `Virtual.linkClass` is the
official virtual link that the diagram represents. -/
theorem linkClass_eq_ofGaussDiagram {n : ℕ} (G : GaussDiagramB n) :
    _root_.Virtual.linkClass G = Published2.VirtualLink.ofGaussDiagram G :=
  rfl

end Published2.Links.Virtual
