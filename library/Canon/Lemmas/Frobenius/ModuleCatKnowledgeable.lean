/-
Frobenius objects of the category of vector spaces as algebras with nondegenerate forms.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable
import Canon.Lemmas.Frobenius.DualBasisCardy
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Knowledgeable Frobenius objects in vector spaces

A Frobenius object of `ModuleCat k` is an algebra with a Frobenius coalgebra structure, so a
finite-dimensional algebra whose counit pairing is nondegenerate. For a knowledgeable Frobenius
object the two structure maps are adjoint for the counit pairings and satisfy the Cardy identity
in dual bases.

## Main statements

* `ModuleCat.frobeniusAlgebra_of_frobeniusObj`: the Frobenius law.
* `ModuleCat.counit_mul_comm`: symmetry on elements.
* `ModuleCat.adjoint_of_duality`: adjointness on elements.
* `ModuleCat.cardy_sum`: the Cardy identity in dual bases.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Module
open scoped TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

universe u

namespace ModuleCat

variable {k : Type u} [Field k]

/-- The coalgebra structure of a comonoid object. -/
noncomputable abbrev coalgebraOfComonObj (M : ModuleCat.{u} k) [ComonObj M] : Coalgebra k M :=
  (CoalgCat.ofComonObj M).instCoalgebra

attribute [local instance] coalgebraOfComonObj

variable (M : ModuleCat.{u} k) [FrobeniusObj M]

/-- A Frobenius object satisfies the Frobenius law as an algebra with a coalgebra structure. -/
theorem frobeniusAlgebra_of_frobeniusObj : FrobeniusAlgebra k M := by
  have hm : (μ[M]).hom = LinearMap.mul' k M := TensorProduct.ext' fun a b => rfl
  have h₁ := ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul M)
  have h₂ := ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul' M)
  exact ⟨by rw [← hm]; exact h₂, by rw [← hm]; exact h₁⟩

/-- The counit of a symmetric Frobenius object is a trace. -/
theorem counit_mul_comm
    (h : (β_ M M).hom ≫ μ[M] ≫ ε[M] = μ[M] ≫ ε[M]) (a b : M) :
    (Coalgebra.counit (a * b) : k) = Coalgebra.counit (b * a) :=
  (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) (b ⊗ₜ[k] a) :)

/-- A Frobenius object is finite-dimensional and its counit pairing is nondegenerate. -/
theorem finiteDimensional_and_nondegenerate :
    FiniteDimensional k M ∧ ∀ a : M, (∀ b : M, (Coalgebra.counit (a * b) : k) = 0) → a = 0 := by
  have := frobeniusAlgebra_of_frobeniusObj M
  exact ⟨FrobeniusAlgebra.finite_of_counit (R := k),
    fun _ => FrobeniusAlgebra.counit_mul_left_injective⟩

variable {M} {N : ModuleCat.{u} k} [FrobeniusObj N]

/-- The duality equation of a knowledgeable Frobenius object, on elements. -/
theorem adjoint_of_duality {ι : M ⟶ N} {ιStar : N ⟶ M}
    (h : M ◁ ιStar ≫ μ[M] ≫ ε[M] = ι ▷ N ≫ μ[N] ≫ ε[N]) (a : N) (c : M) :
    (Coalgebra.counit (c * ιStar.hom a) : k) = Coalgebra.counit (ι.hom c * a) :=
  (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) (c ⊗ₜ[k] a) :)

omit [FrobeniusObj M] in
/-- The Cardy equation of a knowledgeable Frobenius object, in dual bases. -/
theorem cardy_sum {ι : M ⟶ N} {ιStar : N ⟶ M}
    (hsymm : ∀ a b : N, (Coalgebra.counit (a * b) : k) = Coalgebra.counit (b * a))
    (h : Δ[N] ≫ (β_ N N).hom ≫ μ[N] = ιStar ≫ ι) {I : Type*} [Fintype I] [DecidableEq I]
    (e : Basis I k N) (e' : I → N)
    (he : ∀ i j, (Coalgebra.counit (e' i * e j) : k) = if i = j then 1 else 0) (a : N) :
    ι.hom (ιStar.hom a) = ∑ j, e j * a * e' j := by
  have := frobeniusAlgebra_of_frobeniusObj N
  have hm : (μ[N]).hom = LinearMap.mul' k N := TensorProduct.ext' fun a b => rfl
  rw [← FrobeniusAlgebra.mul'_comm_comul_eq_sum (R := k) hsymm e e' he a, ← hm]
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) a :).symm

end ModuleCat
