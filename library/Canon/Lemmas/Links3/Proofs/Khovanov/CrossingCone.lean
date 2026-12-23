import Canon.Lemmas.Khovanov.ResolveCone
import Canon.Published3.Khovanov.CrossingCone

/-!
# The chains of the two smoothings of a crossing

Some proofs split the Khovanov chains of a diagram at a crossing by the linear equivalence
`KhovanovB.resolveSumEquiv`, and take the part of the differential that changes the crossing as
`KhovanovB.resolveConnecting`. These are the inverse of the official splitting
`Published3.crossingSplitting` and the official map `Published3.crossingDifferential`.
-/

namespace Published3.Links.CrossingCone

open Diagram KhovanovB

variable (R : Type*) [CommRing R] (D : PD) (c : D.Crossing)

/-- **The splitting of the chains at a crossing.** The two components of a chain are the same. The
proofs write the height of the chain as `i + 1`, and so that of the second component as `i`. -/
theorem crossingSplitting_eq (i j : ℤ) (f : bracketPiece R D (i + 1) j) :
    (crossingSplitting R D c (i + 1) j f).1 = ((resolveSumEquiv R c i j).symm f).1 ∧
      (crossingSplitting R D c (i + 1) j f).2.1 = ((resolveSumEquiv R c i j).symm f).2.1 :=
  ⟨Subtype.ext (funext fun _ => resolvePart_apply R _ _), funext fun _ => resolvePart_apply R _ _⟩

/-- **The part of the differential that changes the crossing** is the same. -/
theorem crossingDifferential_eq : crossingDifferential R D c = resolveConnecting R c :=
  LinearMap.ext fun _ => funext fun _ => resolvePart_apply R _ _

end Published3.Links.CrossingCone
