/-
Hopf algebras and universal R-matrices along an isomorphism.
-/
import Canon.Lemmas.Hopf.RibbonMap
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# Hopf algebras along an isomorphism

Let `A` be an algebra that is also a coalgebra, where nothing is known about the two together.  An
isomorphism of algebras and of coalgebras from a Hopf algebra to `A` makes `A` a Hopf algebra, with
the same product and the same coproduct.

## Main results

* `FurtherTheorems.hopfAlgebraOfEquiv e`: this Hopf algebra.
* `FurtherTheorems.isUniversalRMatrix_map_equiv`: an isomorphism of Hopf algebras takes universal
  R-matrices to universal R-matrices.
-/

open TensorProduct

namespace FurtherTheorems

section Transfer

variable {k D A : Type*} [CommRing k] [Ring D] [HopfAlgebra k D] [Ring A] [Algebra k A]
  [Coalgebra k A]

/-- The Hopf algebra structure on `A` that extends its product and its coproduct, for an
isomorphism `e` of algebras and of coalgebras from a Hopf algebra to `A`. -/
@[instance_reducible]
noncomputable def hopfAlgebraOfEquiv (e : D ≃ₐc[k] A) : HopfAlgebra k A :=
  have hone : e 1 = 1 := map_one e
  have hcounit (x : D) : Coalgebra.counit (R := k) (e x) = Coalgebra.counit (R := k) x :=
    CoalgHomClass.counit_comp_apply e x
  have hcomul (x : D) : Coalgebra.comul (R := k) (e x) =
      Algebra.TensorProduct.map (e : D →ₐ[k] A) (e : D →ₐ[k] A) (Coalgebra.comul (R := k) x) :=
    (CoalgHomClass.map_comp_comul_apply e x).symm
  letI : HopfAlgebraStruct k A :=
    { Bialgebra.mk' k A (by rw [← hone, hcounit, Bialgebra.counit_one])
        (fun {a b} => by
          obtain ⟨x, rfl⟩ := EquivLike.surjective e a
          obtain ⟨y, rfl⟩ := EquivLike.surjective e b
          rw [← map_mul, hcounit, hcounit, hcounit, Bialgebra.counit_mul])
        (by rw [← hone, hcomul, Bialgebra.comul_one, map_one])
        (fun {a b} => by
          obtain ⟨x, rfl⟩ := EquivLike.surjective e a
          obtain ⟨y, rfl⟩ := EquivLike.surjective e b
          rw [← map_mul, hcomul, hcomul, hcomul, Bialgebra.comul_mul, map_mul]) with
      antipode := (e : D →ₗ[k] A) ∘ₗ HopfAlgebra.antipode k ∘ₗ (e.symm : A →ₗ[k] D) }
  HopfAlgebra.ofSurjective (e : D →ₐc[k] A) (EquivLike.surjective e) <| by
    ext x
    exact congrArg (fun y => e (HopfAlgebra.antipode k y)) (e.symm_apply_apply x)

end Transfer

/-- An isomorphism of Hopf algebras takes universal R-matrices to universal R-matrices. -/
theorem isUniversalRMatrix_map_equiv {k A B : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Ring B] [HopfAlgebra k B] (φ : A ≃ₐc[k] B) {R : A ⊗[k] A} (hR : Hopf.IsUniversalRMatrix k R) :
    Hopf.IsUniversalRMatrix k (TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) R) := by
  have hcomul (x : A) : Coalgebra.comul (R := k) (φ x) =
      Algebra.TensorProduct.map (φ : A →ₐ[k] B) (φ : A →ₐ[k] B) (Coalgebra.comul (R := k) x) :=
    (CoalgHomClass.map_comp_comul_apply φ x).symm
  refine hR.map (φ : A →ₐ[k] B) hcomul fun y => ?_
  obtain ⟨x, rfl⟩ := EquivLike.surjective φ y
  have h := congrArg (Algebra.TensorProduct.map (φ : A →ₐ[k] B) (φ : A →ₐ[k] B)) (hR.mul_comul x)
  rw [map_mul, map_mul, ← Hopf.comm_map] at h
  rw [hcomul]
  exact h

end FurtherTheorems
