/-
Invertible homotopies of maps of simplicial sets: the notion of the proofs and the official one.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Invertible homotopies

A homotopy of maps of simplicial sets traces an edge at every vertex.  `SSet.Homotopy.IsInvertible`
and the official `SSet.Homotopy.ComponentwiseInvertible` ask that all these edges have inverses.
They name the edges in two ways, and hold for the same homotopies.

## Main results

* `Published2.Links.Quasicategory.track_eq_component`: the two edges at a vertex are equal.
* `Published2.Links.Quasicategory.homotopy_isInvertible_iff`: the two notions hold for the same
  homotopies.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.Links.Quasicategory

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- The edge traced by a vertex under a homotopy is the official component of the homotopy there. -/
theorem track_eq_component (H : SSet.Homotopy f g) (x : X _⦋0⦌) : H.track x = H.component x :=
  SSet.Edge.ext rfl

/-- A homotopy is invertible in the sense of the proofs if and only if all its components are
invertible in the official sense, for every homotopy of maps of simplicial sets. -/
theorem homotopy_isInvertible_iff (H : SSet.Homotopy f g) :
    H.IsInvertible ↔ H.ComponentwiseInvertible :=
  forall_congr' fun x => by rw [track_eq_component]; rfl

end Published2.Links.Quasicategory
