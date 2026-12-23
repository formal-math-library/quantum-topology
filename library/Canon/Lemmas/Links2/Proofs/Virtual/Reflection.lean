/-
The reflection of Gauss diagrams and the Gauss diagram of the virtual Hopf link.
-/
import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Published2.VirtualLink.GaussDiagram

/-!
# Reflected Gauss diagrams and the virtual Hopf link

Reversing the orientation of a surface changes all signs of the Gauss diagram of a link in the
thickened surface; this is the official reflection of Gauss diagrams.  The Gauss diagram of the
meridian of a torus over its longitude is the official diagram of the virtual Hopf link.

## Main results

* `Published2.Links.Virtual.changeSigns_eq_reflect`
* `Published2.Links.Virtual.hopfGauss_eq_virtualHopfDiagram`
-/

namespace Published2.Links.Virtual

/-- Changing the signs of all arrows is the official reflection, for all Gauss diagrams. -/
theorem changeSigns_eq_reflect {n : ℕ} (G : GaussDiagramB n) :
    G.changeSigns = VirtualLink.reflect G :=
  rfl

/-- Two circles joined by one arrow are the official Gauss diagram of the virtual Hopf link, for
both signs of the arrow. -/
theorem hopfGauss_eq_virtualHopfDiagram (s : ℤˣ) :
    _root_.Virtual.Witnesses.hopfGauss s = VirtualLink.virtualHopfDiagram s :=
  rfl

end Published2.Links.Virtual
