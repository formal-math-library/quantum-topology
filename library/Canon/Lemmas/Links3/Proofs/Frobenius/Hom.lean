import Canon.Algebra.Algebra.Commutative
import Canon.Frobenius.Hom
import Canon.Other.Proofs.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Frobenius algebras as objects of the category of modules

`Canon.FrobeniusAlgebra k` is the category of the Frobenius objects in the category of `k`-modules.
The structure maps of such an object are linear maps, so that the notions for Frobenius algebras
given by four linear maps apply to it.

## Main results

* `isStructure_frobeniusAlgebra`, `frobeniusAlgebraOfStructure`:
  the Frobenius objects are the modules with four linear maps that satisfy the laws of
  `FrobeniusAlgebra.IsStructure`.
* `frobeniusHomEquiv`: their morphisms are the linear maps with the property
  `FrobeniusAlgebra.IsHom`.
* `isCommutative_iff`: the two definitions of a commutative algebra agree over a
  field, and `isCommutative_iff_forall` reads the property on elements over every
  commutative ring.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj ComonObj

namespace Published3.Links.FrobeniusHom

section Hom

variable {k : Type u} [CommRing k]

/-- The four structure maps of a Frobenius object in the category of `k`-modules satisfy the laws of
`FrobeniusAlgebra.IsStructure`. -/
theorem isStructure_frobeniusAlgebra (A : Canon.FrobeniusAlgebra k) :
    FrobeniusAlgebra.IsStructure (k := k) (A := A.X)
      μ[A.X].hom η[A.X].hom Δ[A.X].hom ε[A.X].hom := by
  have := A.isFrobenius
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact congrArg ModuleCat.Hom.hom (MonObj.mul_assoc A.X)
  · exact congrArg ModuleCat.Hom.hom (MonObj.one_mul A.X)
  · exact congrArg ModuleCat.Hom.hom (MonObj.mul_one A.X)
  · exact congrArg ModuleCat.Hom.hom (ComonObj.comul_assoc A.X).symm
  · exact congrArg ModuleCat.Hom.hom (ComonObj.counit_comul A.X)
  · exact congrArg ModuleCat.Hom.hom (ComonObj.comul_counit A.X)
  · exact congrArg ModuleCat.Hom.hom (Canon.IsFrobeniusObj.comul_right_mul A.X).symm
  · exact congrArg ModuleCat.Hom.hom (Canon.IsFrobeniusObj.comul_left_mul A.X).symm

/-- The Frobenius object of a module with four linear maps that satisfy the laws of
`FrobeniusAlgebra.IsStructure`. -/
def frobeniusAlgebraOfStructure {A : Type u} [AddCommGroup A] [Module k A]
    {m : A ⊗[k] A →ₗ[k] A} {e : k →ₗ[k] A} {c : A →ₗ[k] A ⊗[k] A} {t : A →ₗ[k] k}
    (h : FrobeniusAlgebra.IsStructure m e c t) : Canon.FrobeniusAlgebra k :=
  letI M : MonObj (ModuleCat.of k A) :=
    { one := ModuleCat.ofHom e
      mul := ModuleCat.ofHom m
      one_mul := ModuleCat.hom_ext h.1.2.1
      mul_one := ModuleCat.hom_ext h.1.2.2
      mul_assoc := ModuleCat.hom_ext h.1.1 }
  letI N : ComonObj (ModuleCat.of k A) :=
    { counit := ModuleCat.ofHom t
      comul := ModuleCat.ofHom c
      counit_comul := ModuleCat.hom_ext h.2.1.2.1
      comul_counit := ModuleCat.hom_ext h.2.1.2.2
      comul_assoc := ModuleCat.hom_ext h.2.1.1.symm }
  { X := ModuleCat.of k A
    mon := M
    comon := N
    isFrobenius :=
      { comul_right_mul := ModuleCat.hom_ext h.2.2.1.symm
        comul_left_mul := ModuleCat.hom_ext h.2.2.2.symm } }

/-- A linear map between Frobenius objects in the category of `k`-modules respects both structures
exactly when it is a homomorphism of Frobenius algebras in the sense of `FrobeniusAlgebra.IsHom`,
for the four structure maps of each object. -/
theorem isFrobeniusHom_iff {A B : Canon.FrobeniusAlgebra k} (f : A.X ⟶ B.X) :
    Canon.IsFrobeniusHom f ↔
      FrobeniusAlgebra.IsHom (k := k) (A := A.X) (B := B.X)
        μ[A.X].hom η[A.X].hom Δ[A.X].hom ε[A.X].hom
        μ[B.X].hom η[B.X].hom Δ[B.X].hom ε[B.X].hom f.hom := by
  constructor
  · intro h
    exact {
      isStructure_source := isStructure_frobeniusAlgebra A
      isStructure_target := isStructure_frobeniusAlgebra B
      map_mul := congrArg ModuleCat.Hom.hom (IsMonHom.mul_hom f)
      map_unit := congrArg ModuleCat.Hom.hom (IsMonHom.one_hom f)
      map_comul := congrArg ModuleCat.Hom.hom (IsComonHom.hom_comul f)
      map_counit := congrArg ModuleCat.Hom.hom (IsComonHom.hom_counit f) }
  · intro h
    exact {
      one_hom := ModuleCat.hom_ext h.map_unit
      mul_hom := ModuleCat.hom_ext h.map_mul
      hom_counit := ModuleCat.hom_ext h.map_counit
      hom_comul := ModuleCat.hom_ext h.map_comul }

/-- The morphisms `Canon.FrobeniusAlgebra.Hom A B` are the linear maps from `A` to `B` that are
homomorphisms of Frobenius algebras in the sense of `FrobeniusAlgebra.IsHom`, each morphism
corresponding to its underlying linear map. -/
def frobeniusHomEquiv (A B : Canon.FrobeniusAlgebra k) :
    Canon.FrobeniusAlgebra.Hom A B ≃
      {ψ : A.X →ₗ[k] B.X // FrobeniusAlgebra.IsHom (k := k) (A := A.X) (B := B.X)
        μ[A.X].hom η[A.X].hom Δ[A.X].hom ε[A.X].hom
        μ[B.X].hom η[B.X].hom Δ[B.X].hom ε[B.X].hom ψ} where
  toFun f := ⟨f.hom.hom, (isFrobeniusHom_iff f.hom).1 f.isFrobeniusHom_hom⟩
  invFun ψ := { hom := ModuleCat.ofHom ψ.1, isFrobeniusHom_hom := (isFrobeniusHom_iff _).2 ψ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

end Hom

section Commutative

open ModuleCat.MonModuleEquivalenceAlgebra

/-- A Frobenius object in the category of `k`-modules is commutative exactly when its product
satisfies `a * b = b * a` for all elements `a` and `b`. -/
theorem isCommutative_iff_forall {k : Type u} [CommRing k] (A : Canon.FrobeniusAlgebra k) :
    Canon.FrobeniusAlgebra.IsCommutative A ↔ ∀ a b : A.X, a * b = b * a := by
  constructor
  · intro h a b
    have : IsCommMonObj A.X := h
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsCommMonObj.mul_comm A.X))
      (a ⊗ₜ[k] b)).symm
  · intro h
    exact ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a)⟩

/-- A Frobenius object in the category of vector spaces over a field is commutative in the sense of
`Canon.FrobeniusAlgebra.IsCommutative` exactly when its underlying algebra is commutative in the
sense of `Algebra.IsCommutative`. -/
theorem isCommutative_iff {k : Type u} [Field k] (A : Canon.FrobeniusAlgebra k) :
    Canon.FrobeniusAlgebra.IsCommutative A ↔ Algebra.IsCommutative k A.X := by
  rw [isCommutative_iff_forall]
  constructor
  · intro h
    exact TensorProduct.ext' fun a b => h b a
  · intro h a b
    exact (LinearMap.congr_fun h (a ⊗ₜ[k] b)).symm

end Commutative

end Published3.Links.FrobeniusHom
