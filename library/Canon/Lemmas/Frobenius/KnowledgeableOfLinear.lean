/-
Knowledgeable Frobenius objects in vector spaces from algebras with nondegenerate forms.
-/
import Canon.Lemmas.Frobenius.ModuleCatKnowledgeable
import Canon.Lemmas.Frobenius.ModuleCatObject

/-!
# Knowledgeable Frobenius objects from linear data

A commutative algebra `C` and an algebra `A`, finite-dimensional with nondegenerate forms, that of
`A` symmetric, a central unital algebra map `f : C → A` and its adjoint `g`, with the Cardy identity
in one pair of dual bases, give a knowledgeable Frobenius object in the category of vector spaces.

## Main statements

* `ModuleCat.exists_coalgebra_of_form`: the Frobenius coalgebra structure of an algebra with a
  nondegenerate form.
* `ModuleCat.exists_knowledgeable_of_linear`: the knowledgeable Frobenius object.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Module
open scoped TensorProduct

universe u

namespace ModuleCat

variable {k : Type u} [Field k]

/-- A finite-dimensional algebra with a nondegenerate form is a Frobenius algebra with that
counit. -/
theorem exists_coalgebra_of_form (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]
    (ε' : A →ₗ[k] k) (hε : ∀ a, (∀ b, ε' (a * b) = 0) → a = 0) :
    ∃ c : Coalgebra k A, @Coalgebra.counit k A _ _ _ c.toCoalgebraStruct = ε' ∧
      @FrobeniusAlgebra k A _ _ _ c :=
  have hinj : Function.Injective ((LinearMap.mul k A).compr₂ ε') :=
    (injective_iff_map_eq_zero _).2 fun a ha => hε a fun b => LinearMap.congr_fun ha b
  FrobeniusAlgebra.exists_coalgebra_of_bijective ε'
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj⟩

/-- Linear knowledgeable data give a knowledgeable Frobenius object in vector spaces, with the
given products, units, forms and maps. -/
theorem exists_knowledgeable_of_linear (C A : Type u) [CommRing C] [Algebra k C] [Ring A]
    [Algebra k A] [FiniteDimensional k C] [FiniteDimensional k A]
    (εC : C →ₗ[k] k) (εA : A →ₗ[k] k) (hεC : ∀ c, (∀ c', εC (c * c') = 0) → c = 0)
    (hεA : ∀ a, (∀ b, εA (a * b) = 0) → a = 0) (hsymm : ∀ a b, εA (a * b) = εA (b * a))
    (f : C →ₐ[k] A) (hcentral : ∀ c a, f c * a = a * f c) (g : A →ₗ[k] C)
    (hadj : ∀ a c, εC (g a * c) = εA (a * f c)) {I : Type*} [Fintype I] [DecidableEq I]
    (e : Basis I k A) (e' : I → A) (he : ∀ i j, εA (e' i * e j) = if i = j then 1 else 0)
    (hcardy : ∀ a, f (g a) = ∑ j, e j * a * e' j) :
    ∃ (FC : FrobeniusObj (ModuleCat.of k C)) (FA : FrobeniusObj (ModuleCat.of k A)),
      FC.toMonObj = monObjOfAlgebra k C ∧ FA.toMonObj = monObjOfAlgebra k A ∧
      (FC.counit.hom = εC ∧ FA.counit.hom = εA) ∧
      letI := FC
      letI := FA
      IsCommMonObj (ModuleCat.of k C) ∧ IsSymmetricFrobeniusObj (ModuleCat.of k A) ∧
      IsKnowledgeable (ModuleCat.of k A) (ModuleCat.of k C) (ModuleCat.ofHom f.toLinearMap)
        (ModuleCat.ofHom g) := by
  obtain ⟨cC, rfl, hC⟩ := exists_coalgebra_of_form C εC hεC
  obtain ⟨cA, rfl, hA⟩ := exists_coalgebra_of_form A εA hεA
  let := monObjOfAlgebra k C
  let := monObjOfAlgebra k A
  let := comonObjOfCoalgebra k C
  let := comonObjOfCoalgebra k A
  let FC : FrobeniusObj (ModuleCat.of k C) :=
    { mul_comul := mul_comul_of_frobeniusAlgebra (k := k) (A := C)
      mul_comul' := mul_comul'_of_frobeniusAlgebra (k := k) (A := C) }
  let FA : FrobeniusObj (ModuleCat.of k A) :=
    { mul_comul := mul_comul_of_frobeniusAlgebra (k := k) (A := A)
      mul_comul' := mul_comul'_of_frobeniusAlgebra (k := k) (A := A) }
  refine ⟨FC, FA, rfl, rfl, ⟨rfl, rfl⟩, ?_⟩
  refine ⟨isCommMonObj_iff.2 mul_comm, ⟨(braiding_mul_counit_iff).2 hsymm⟩,
    { toIsMonHom := (isMonHom_ofHom_iff f.toLinearMap).2 ⟨map_one f, map_mul f⟩
      knowledge := ModuleCat.hom_ext (TensorProduct.ext' fun c a => hcentral c a)
      duality := ModuleCat.hom_ext (TensorProduct.ext' fun c a => ?_)
      cardy := ModuleCat.hom_ext (LinearMap.ext fun a =>
        ((FrobeniusAlgebra.mul'_comm_comul_eq_sum (R := k) hsymm e e' he a).trans
          (hcardy a).symm :)) }⟩
  show Coalgebra.counit (c * g a) = Coalgebra.counit (f c * a)
  rw [mul_comm, hadj, hsymm]

end ModuleCat
