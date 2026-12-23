import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Algebra.Hom

/-!
# Morphisms between retracts of an object with an action

An algebra `R` acts on an object `T` of a linear category by `ρ`, and objects `A`, `B` are
retracts of `T` whose idempotents are the images of elements `eA`, `eB` of `R`. An element `r`
lifts to a morphism `A ⟶ B` when the inclusions intertwine them. Lifts compose, equalities
`r * eA = r' * eA` descend to equalities of lifts, and `r` has a lift when `eB` fixes `r * eA`.

## Main results

* `FoamCat.Lifts`: the morphism intertwined with an element.
* `FoamCat.Lifts.eq_of_mul_eq`: equal elements after the cut have equal lifts.
* `FoamCat.IsRetractAt.exists_lifts`: the criterion for the existence of a lift.
-/

universe u v w z

open CategoryTheory

namespace FoamCat

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {C : Type w}
  [Category.{z} C] [Preadditive C] [Linear k C] {T : C}

/-- The object `A` is a retract of `T` by `ι` and `π`, with the idempotent `e`. -/
structure IsRetractAt (ρ : R →ₐ[k] End T) {A : C} (ι : A ⟶ T) (π : T ⟶ A) (e : R) : Prop where
  /-- The retraction. -/
  comp_eq_id : ι ≫ π = 𝟙 A
  /-- The idempotent. -/
  comp_eq_map : π ≫ ι = ρ e

/-- The inclusions intertwine `f` with the action of `r`. -/
def Lifts (ρ : R →ₐ[k] End T) {A B : C} (ιA : A ⟶ T) (ιB : B ⟶ T) (r : R) (f : A ⟶ B) : Prop :=
  ιA ≫ ρ r = f ≫ ιB

variable {ρ : R →ₐ[k] End T} {A B D : C} {ιA : A ⟶ T} {ιB : B ⟶ T} {ιD : D ⟶ T}
  {πA : T ⟶ A} {πB : T ⟶ B} {eA eB r r' : R} {f g : A ⟶ B}

/-- The inclusion is fixed by its idempotent. -/
theorem IsRetractAt.comp_map_self (hA : IsRetractAt ρ ιA πA eA) : ιA ≫ ρ eA = ιA := by
  rw [← hA.comp_eq_map, ← Category.assoc, hA.comp_eq_id, Category.id_comp]

/-- An inclusion can be cancelled on the right. -/
theorem IsRetractAt.eq_of_comp_eq (hB : IsRetractAt ρ ιB πB eB) (h : f ≫ ιB = g ≫ ιB) :
    f = g := by
  simpa [hB.comp_eq_id] using congrArg (· ≫ πB) h

namespace Lifts

/-- The idempotent lifts to the identity. -/
theorem idem (hA : IsRetractAt ρ ιA πA eA) : Lifts ρ ιA ιA eA (𝟙 A) := by
  rw [Lifts, hA.comp_map_self, Category.id_comp]

/-- Lifts compose. -/
theorem comp (h : Lifts ρ ιA ιB r f) {h' : B ⟶ D} (hh' : Lifts ρ ιB ιD r' h') :
    Lifts ρ ιA ιD (r' * r) (f ≫ h') := by
  rw [Lifts, map_mul, End.mul_def, ← Category.assoc, h, Category.assoc, hh', Category.assoc]

/-- The zero element lifts to zero. -/
theorem zero : Lifts ρ ιA ιB 0 0 := by
  rw [Lifts, map_zero, Limits.zero_comp]
  exact Limits.comp_zero

/-- Sums lift to sums. -/
theorem add (h : Lifts ρ ιA ιB r f) (h' : Lifts ρ ιA ιB r' g) :
    Lifts ρ ιA ιB (r + r') (f + g) := by
  unfold Lifts at *
  rw [map_add, Preadditive.add_comp, ← h, ← h']
  exact Preadditive.comp_add ..

/-- Multiples lift to multiples. -/
theorem smul (c : k) (h : Lifts ρ ιA ιB r f) : Lifts ρ ιA ιB (c • r) (c • f) := by
  unfold Lifts at *
  rw [map_smul, Linear.smul_comp, ← h]
  exact Linear.comp_smul ..

/-- Finite sums lift to finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {x : ι → R} {y : ι → (A ⟶ B)}
    (h : ∀ i ∈ s, Lifts ρ ιA ιB (x i) (y i)) :
    Lifts ρ ιA ιB (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Elements that agree after the cut have equal lifts. -/
theorem eq_of_mul_eq (hA : IsRetractAt ρ ιA πA eA) (hB : IsRetractAt ρ ιB πB eB)
    (hf : Lifts ρ ιA ιB r f) (hg : Lifts ρ ιA ιB r' g) (h : r * eA = r' * eA) : f = g := by
  refine hB.eq_of_comp_eq ?_
  rw [← hf, ← hg, ← hA.comp_map_self, Category.assoc, Category.assoc, ← End.mul_def, ← map_mul,
    ← End.mul_def, ← map_mul, h]

end Lifts

/-- An element has a lift if the idempotent of the target fixes it after the cut. -/
theorem IsRetractAt.exists_lifts (hA : IsRetractAt ρ ιA πA eA) (hB : IsRetractAt ρ ιB πB eB)
    (h : eB * (r * eA) = r * eA) : ∃ f, Lifts ρ ιA ιB r f := by
  refine ⟨ιA ≫ ρ r ≫ πB, ?_⟩
  have e : ιA ≫ ρ r = ιA ≫ ρ (r * eA) := by
    rw [map_mul, End.mul_def, ← Category.assoc, hA.comp_map_self]
  rw [Lifts, Category.assoc, Category.assoc, hB.comp_eq_map, ← Category.assoc, e, Category.assoc,
    ← End.mul_def, ← map_mul, h]

end FoamCat
