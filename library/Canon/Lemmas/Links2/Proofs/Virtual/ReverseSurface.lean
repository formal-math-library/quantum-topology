import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Published2.VirtualLink.SurfaceLink

/-!
# Reversing the orientation of the surface under a link

Two definitions reverse the orientation of the surface `F` for a link in `F × [0, 1]`, that of the
proofs and the official one.  They agree for every link.

## Main result

* `Published2.Links.Virtual.reverseSurface_eq`.
-/

namespace Published2.Links.Virtual

/-- **The links with the orientation of the surface reversed agree**, for every link in a thickened
surface. -/
theorem reverseSurface_eq (P : _root_.Virtual.SurfaceLink) :
    P.reverseSurface = VirtualLink.reverseSurface P :=
  rfl

end Published2.Links.Virtual
