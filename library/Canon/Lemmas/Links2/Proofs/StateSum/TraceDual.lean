import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Canon.Published2.TracePairing.DualBasis

/-!
# Dual bases of morphisms in a spherical category

The proofs about state sums use, for a basis of the morphisms `X ⟶ Y` of a finite semisimple
spherical category, the basis of the morphisms `Y ⟶ X` that is dual under the trace.  It is the
official dual basis for the trace pairing.

## Main results

* `Published2.Links.StateSum.isPerfPair_tracePairing`: the trace pairing is perfect.
* `Published2.Links.StateSum.traceDual_eq`: the dual bases.
-/

open CategoryTheory Canon Canon.StateSum

universe w v u

namespace Published2.Links.StateSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]

/-- The official pairing for the trace of the category is perfect. -/
instance isPerfPair_tracePairing (X Y : C) :
    (StateSum.tracePairing (traceScalar k) X Y).IsPerfPair where
  bijective_left := by
    have h : StateSum.tracePairing (traceScalar k) X Y = (homTracePairing k Y X).flip :=
      LinearMap.ext₂ fun f g => traceScalar_comp_comm f g
    rw [h]
    exact homTracePairing_flip_bijective k Y X
  bijective_right := homTracePairing_flip_bijective k X Y

/-- **The dual bases are the official ones** for the trace pairing. -/
theorem traceDual_eq {X Y : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (X ⟶ Y)) : traceDual b = TracePairing.dualBasis (traceScalar k) b := by
  obtain rfl := Subsingleton.elim ‹DecidableEq κ› (Classical.decEq κ)
  rfl

end Published2.Links.StateSum
