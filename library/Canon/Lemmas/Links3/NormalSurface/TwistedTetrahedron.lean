/-
A tetrahedron with two faces glued, in which a quadrilateral closes up to a Möbius band.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# A twisted tetrahedron

In one tetrahedron glue the face opposite to the corner 0 to the face opposite to the corner 2, so
that the corners 1, 2, 3 go to 3, 1, 0. Two neighbouring sides of the quadrilateral between the
edges 01 and 23 are glued, and the quadrilateral becomes a Möbius band.

* `Published3.NormalSurface.twistedTetrahedron`: this gluing.
-/

namespace Published3.NormalSurface

/-- The bijection of the corners by which the two faces are glued. -/
def twistedMap : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩

/-- One tetrahedron with the face opposite to 0 glued to the face opposite to 2. -/
def twistedTetrahedron : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 2), twistedMap) else
    if f.2 = 2 then some ((0, 0), twistedMap⁻¹) else none
  pairing_symm := by decide
  pairing_ne := by decide
  pairing_opposite := by decide

end Published3.NormalSurface
