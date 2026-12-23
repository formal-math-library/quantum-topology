/-
The sum of copies of an object, as a functor of the object and of a space.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Sums of copies of an object

In a linear category with finite direct sums, the sum of `dim V` copies of `X` is functorial in the
object `X` and in the finite-dimensional space `V`: a linear map acts by its matrix.

## Main definitions

* `FurtherTheory.sumOfCopies k C`: the functor that sends `V` and `X` to the sum of `dim V` copies
  of `X`.

## Main results

* `FurtherTheory.sumOfCopies_flip_linear`: it is linear in the space.
* `FurtherTheory.sumOfCopiesUnitIso`: at the line it is the identity.
-/

open CategoryTheory Limits

universe w v u

namespace FurtherTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

section Matrix

variable {l m n : ℕ}

/-- A matrix of scalars, as a map between sums of copies of an object. -/
noncomputable def scalarMatrix (X : C) (A : Matrix (Fin n) (Fin m) k) :
    (⨁ fun _ : Fin m => X) ⟶ ⨁ fun _ : Fin n => X :=
  biproduct.matrix fun i j => A j i • 𝟙 X

theorem scalarMatrix_one (X : C) : scalarMatrix X (1 : Matrix (Fin n) (Fin n) k) = 𝟙 _ := by
  ext i j
  simp [scalarMatrix, Matrix.one_apply, biproduct.ι_π, eq_comm]

theorem scalarMatrix_mul (X : C) (B : Matrix (Fin n) (Fin m) k) (A : Matrix (Fin m) (Fin l) k) :
    scalarMatrix X (B * A) = scalarMatrix X A ≫ scalarMatrix X B := by
  ext i j
  simp [scalarMatrix, Matrix.mul_apply, biproduct.lift_desc, Finset.sum_smul, smul_smul]

theorem scalarMatrix_add (X : C) (A B : Matrix (Fin n) (Fin m) k) :
    scalarMatrix X (A + B) = scalarMatrix X A + scalarMatrix X B := by
  ext i j
  simp [scalarMatrix, add_smul]

theorem scalarMatrix_smul (X : C) (r : k) (A : Matrix (Fin n) (Fin m) k) :
    scalarMatrix X (r • A) = r • scalarMatrix X A := by
  ext i j
  simp [scalarMatrix, smul_smul]

theorem map_scalarMatrix {X Y : C} (f : X ⟶ Y) (A : Matrix (Fin n) (Fin m) k) :
    biproduct.map (fun _ => f) ≫ scalarMatrix Y A =
      scalarMatrix X A ≫ biproduct.map fun _ => f := by
  ext i j
  simp [scalarMatrix]

/-- The sum of a single copy. -/
noncomputable def singleCopyIso [Unique (Fin n)] (X : C) : (⨁ fun _ : Fin n => X) ≅ X where
  hom := biproduct.π (fun _ => X) default
  inv := biproduct.ι (fun _ => X) default
  hom_inv_id := by
    ext i j
    simp [Subsingleton.elim i default, Subsingleton.elim j default]

end Matrix

variable (k C) in
/-- The sum of `dim V` copies of an object, as a functor of the space `V` and the object. -/
noncomputable def sumOfCopies : FGModuleCat.{w} k ⥤ C ⥤ C where
  obj V :=
    { obj := fun X => ⨁ fun _ : Fin (Module.finrank k V) => X
      map := fun f => biproduct.map fun _ => f }
  map {V W} a :=
    { app := fun X =>
        scalarMatrix X (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W) a.hom.hom)
      naturality := fun _ _ f => map_scalarMatrix f _ }
  map_id V := by
    ext X : 2
    exact (congrArg (scalarMatrix X) (LinearMap.toMatrix_id _)).trans (scalarMatrix_one X)
  map_comp {U V W} a b := by
    ext X : 2
    exact (congrArg (scalarMatrix X) (LinearMap.toMatrix_comp _ (Module.finBasis k V) _ _ _)).trans
      (scalarMatrix_mul X _ _)

/-- The sum of copies is linear in the space. -/
theorem sumOfCopies_flip_linear (X : C) :
    ((sumOfCopies k C).flip.obj X).Additive ∧ ((sumOfCopies k C).flip.obj X).Linear k :=
  ⟨⟨fun {_ _ a b} => (congrArg (scalarMatrix X)
      (map_add (LinearMap.toMatrix _ _) a.hom.hom b.hom.hom)).trans (scalarMatrix_add X _ _)⟩,
    ⟨fun {_ _} a r => (congrArg (scalarMatrix X)
      (map_smul (LinearMap.toMatrix _ _) r a.hom.hom)).trans (scalarMatrix_smul X r _)⟩⟩

variable (k C) in
/-- At the line, the sum of copies is the identity. -/
noncomputable def sumOfCopiesUnitIso : (sumOfCopies k C).obj (FGModuleCat.of k k) ≅ 𝟭 C :=
  have h : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  have : Unique (Fin (Module.finrank k (FGModuleCat.of k k))) :=
    { default := ⟨0, by omega⟩, uniq := fun i => Fin.ext (by have := i.2; simp only; omega) }
  NatIso.ofComponents (fun X => singleCopyIso X) fun f => by simp [sumOfCopies, singleCopyIso]

end FurtherTheory
