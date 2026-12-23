/-
Initial vertices of a simplicial set: the notion of the proofs and the official one.
-/
import Canon.InfinityCat.StronglyInitial
import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic

/-!
# Initial vertices of a simplicial set

`SSet.IsInitialVertex_o` and the official `InfinityCat.IsStronglyInitial` both ask that every
boundary of a simplex of positive dimension whose vertex `0` is the given vertex can be filled.
They name the vertex `0` of the boundary in two ways, and hold for the same vertices.

## Main results

* `Published2.Links.Quasicategory.isInitialVertex_iff`: the two notions hold for the same vertices
  of every simplicial set.
-/

universe u

open CategoryTheory Simplicial

namespace Published2.Links.Quasicategory

/-- The two names of the vertex `0` of the boundary of a simplex of positive dimension. -/
theorem boundaryVertexZero_eq (m : ℕ) :
    SSet.boundaryVertexZero.{u} m = InfinityCat.boundaryVertex m 0 :=
  rfl

/-- A vertex of a simplicial set is initial in the sense of the proofs if and only if it is strongly
initial in the official sense, for every vertex of every simplicial set. -/
theorem isInitialVertex_iff {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.IsInitialVertex_o x ↔ InfinityCat.IsStronglyInitial x :=
  forall_congr' fun m => by rw [boundaryVertexZero_eq]

end Published2.Links.Quasicategory
