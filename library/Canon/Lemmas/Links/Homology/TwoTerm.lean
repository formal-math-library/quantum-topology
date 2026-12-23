/-
Complexes with two objects and one differential.
-/
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Complexes with two objects

A morphism `f : X ⟶ Y` is a complex with the two objects `X` and `Y` and one differential.  Its
objects are indexed by `false` and `true`, so that they unfold to `X` and `Y`.
-/

open CategoryTheory Limits

universe v u

namespace Published.Homology

/-- The shape of a complex with two objects and one differential, from `false` to `true`. -/
@[simps]
def arrowShape : ComplexShape Bool where
  Rel i j := i = false ∧ j = true
  next_eq := by
    rintro i j k ⟨-, rfl⟩ ⟨-, rfl⟩
    rfl
  prev_eq := by
    rintro i j k ⟨rfl, -⟩ ⟨rfl, -⟩
    rfl

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V]

/-- The complex with the two objects `X` and `Y` and the differential `f`. -/
@[simps]
def twoTerm {X Y : V} (f : X ⟶ Y) : HomologicalComplex V arrowShape where
  X i := match i with
    | false => X
    | true => Y
  d i j := match i, j with
    | false, true => f
    | false, false => 0
    | true, _ => 0
  shape i j h := match i, j with
    | false, true => (h ⟨rfl, rfl⟩).elim
    | false, false => rfl
    | true, _ => rfl
  d_comp_d' := by
    rintro i j k ⟨rfl, rfl⟩ ⟨h, -⟩
    simp at h

end Published.Homology
