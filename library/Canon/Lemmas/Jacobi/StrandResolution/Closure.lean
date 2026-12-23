/-
Closures of chord diagrams and closures of Jacobi diagrams on strands.
-/
import Canon.Lemmas.GroupTheory.IterateCycle
import Canon.Lemmas.Jacobi.ChordSubstitution.ClosureJoin
import Canon.Lemmas.Jacobi.StrandResolution.Algebra

/-!
# Closing strands to one circle, on the two algebras

Joining the strands end to start in the order of a list to one circle is a linear map of the
spaces of Jacobi diagrams.  Read downwards, a chord diagram goes to the Jacobi diagram whose
closure is the image of its closure.

## Main definitions

* `Jacobi.StrandResolution.circleJoin`: the closure of Jacobi diagrams along a list of strands.

## Main results

* `Jacobi.StrandResolution.ofChordSpace_closure`
* `Jacobi.StrandResolution.ofChordSpace_closurePerm`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.StrandResolution

open StrandChord FiniteTypeFoundations

variable (k : Type*) [CommRing k] {X : Type} [DecidableEq X] {o : List X} (hnd : o.Nodup)
  (hmem : ∀ x, x ∈ o)

/-- The closure of Jacobi diagrams on strands along a list of all strands: the circle runs
through the strands in the order of the list, along each in its direction. -/
def circleJoin :
    TangleSpace k (fun _ : X => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : Unit => SiteKind.circle) :=
  FiniteTypeFoundations.joinSpace k (isJoining_circle hmem hnd)

variable [Fintype X]

/-- **The closure of chord diagrams is the closure of the diagrams read downwards.** -/
theorem ofChordSpace_closure (x : ChordAlgebra k X) :
    ofChordSpace k (ChordAlgebra.closure k o x) = circleJoin k hnd hmem (downEquiv k X x) := by
  conv_lhs => rw [← turnAll_turnAll x]
  exact ofChordSpace_closure_glue_turn k hmem hnd (turnAll x)

/-- The closure along a permutation with one cycle is the closure of the diagrams read
downwards along the orbit of the first strand. -/
theorem ofChordSpace_closurePerm (s : Equiv.Perm X) (x₀ : X)
    (h : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card X)) (x : ChordAlgebra k X) :
    ofChordSpace k (ChordAlgebra.closurePerm k s x₀ x) =
      circleJoin k (Equiv.Perm.nodup_iterate_of_mem h) h (downEquiv k X x) :=
  ofChordSpace_closure k _ h x

end Jacobi.StrandResolution

end
