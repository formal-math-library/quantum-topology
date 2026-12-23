import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Links3.Proofs.Jacobi.TangleSpace

/-!
# Jacobi diagrams on a circle

The space `Canon.FiniteType.ClosedJacobiSpace` of the diagrams on a circle is the official space
`Jacobi.ClosedSpace`, diagram by diagram.

## Main definitions

* `Published3.Links.Jacobi.closedEquiv`: the isomorphism.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule ClosedJacobiSpace)
open SharedLemmasB.JacobiReading (isPartialInv sitesEquiv)
open Jacobi (TangleDiagram TangleSpace ClosedSpace SiteKind)

namespace Published3.Links.Jacobi

/-- The circle is the only place for univalent vertices. -/
def circlePlace : Place Skeleton.circle Empty ≃ Unit :=
  (Equiv.sumEmpty _ Empty).trans ((Equiv.sumEmpty (Fin 1) (Fin 0)).trans finOneEquiv)

/-- A diagram on a circle as an official closed diagram. -/
def closedDiagram (D : Canon.FiniteType.JacobiDiagram Skeleton.circle Empty)
    (h : D.HasNoClosedComponent) : TangleDiagram Unit :=
  (tangle D h).embedSites (isPartialInv circlePlace)

variable (R : Type*) [CommRing R]

theorem starredKinds_circle (s : Place Skeleton.circle Empty) :
    SiteKind.circle = starredKinds Skeleton.circle Empty s := by
  rcases s with (_ | s) | s
  exacts [rfl, s.elim0, s.elim]

/-- The space of the Jacobi diagrams on a circle is the official space of closed diagrams. -/
def closedEquiv : ClosedJacobiSpace R Skeleton.circle ≃ₗ[R] ClosedSpace R :=
  (tangleEquiv R Skeleton.circle Empty).trans (sitesEquiv R circlePlace starredKinds_circle)

variable {R}

/-- The isomorphism carries a diagram to the same diagram. -/
@[simp]
theorem closedEquiv_mk {D : Canon.FiniteType.JacobiDiagram Skeleton.circle Empty}
    (h : D.HasNoClosedComponent) :
    closedEquiv R (JacobiModule.mk D h) = TangleSpace.of R _ (closedDiagram D h) :=
  (congrArg _ (tangleEquiv_mk h)).trans (TangleSpace.embedSites_of _ _ _ _ starredKinds_circle _)

end Published3.Links.Jacobi
