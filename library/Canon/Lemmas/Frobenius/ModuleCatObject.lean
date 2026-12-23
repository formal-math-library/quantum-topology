/-
Algebras with a coalgebra structure over a commutative ring as monoid and comonoid objects of the
category of modules: the structure maps, the Frobenius equations, homomorphisms, commutativity
and the symmetry of the pairing, in terms of elements.
-/
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Examples
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Frobenius algebras as objects of the category of modules

An algebra `A` over a commutative ring `k` is a monoid object of the monoidal category of
`k`-modules, and a coalgebra is a comonoid object.  This file translates between the two
languages for an algebra that also carries a coalgebra structure:

* `ModuleCat.monObjOfAlgebra`, `ModuleCat.comonObjOfCoalgebra`: the monoid and the comonoid
  object, with the values of their structure maps;
* `ModuleCat.mul_comul_of_frobeniusAlgebra`, `ModuleCat.mul_comul'_of_frobeniusAlgebra`,
  `ModuleCat.frobeniusAlgebra_of_mul_comul`: the two Frobenius equations between morphisms are
  the Frobenius law `FrobeniusAlgebra k A`;
* `ModuleCat.isMonHom_ofHom_iff`, `ModuleCat.isComonHom_ofHom_iff`: homomorphisms of monoid and
  of comonoid objects are the linear maps that preserve products and unit, respectively
  coproducts and counit;
* `ModuleCat.isCommMonObj_iff`, `ModuleCat.braiding_mul_counit_iff`: commutativity of the monoid
  object and symmetry of the pairing `ε ∘ μ`, on elements;
* `FrobeniusAlgebra.prodSelf`: the Frobenius algebra `k × k`.

The file does not depend on any definition of a Frobenius object in a monoidal category.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

universe u

namespace ModuleCat

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- The monoid object of the category of `k`-modules given by a `k`-algebra `A`: the
multiplication is `a ⊗ b ↦ a * b` and the unit is `r ↦ r • 1`. -/
noncomputable abbrev monObjOfAlgebra : MonObj (ModuleCat.of k A) :=
  MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k A)

/-- The comonoid object of the category of `k`-modules given by a coalgebra structure on `A`:
the comultiplication and the counit are those of the coalgebra. -/
noncomputable abbrev comonObjOfCoalgebra [Coalgebra k A] : ComonObj (ModuleCat.of k A) :=
  CoalgCat.instComonObjModuleCatOfCarrier (CoalgCat.of k A)

attribute [local instance] monObjOfAlgebra comonObjOfCoalgebra

variable {k A}

/-- The unit of the monoid object of an algebra is `r ↦ r • 1`. -/
theorem monObjOfAlgebra_one_apply (r : k) :
    (η[ModuleCat.of k A]).hom r = algebraMap k A r := rfl

/-- The multiplication of the monoid object of an algebra is `a ⊗ b ↦ a * b`. -/
theorem monObjOfAlgebra_mul_tmul (a b : A) :
    (μ[ModuleCat.of k A]).hom (a ⊗ₜ[k] b) = a * b := rfl

section Coalgebra

variable [Coalgebra k A]

/-- The counit of the comonoid object of a coalgebra is the counit of the coalgebra. -/
theorem comonObjOfCoalgebra_counit_apply (a : A) :
    (ε[ModuleCat.of k A]).hom a = Coalgebra.counit (R := k) a := rfl

/-- The comultiplication of the comonoid object of a coalgebra is that of the coalgebra. -/
theorem comonObjOfCoalgebra_comul_apply (a : A) :
    (Δ[ModuleCat.of k A]).hom a = Coalgebra.comul (R := k) a := rfl

/-- For a Frobenius algebra the multiplication followed by the comultiplication is the
comultiplication on the left factor followed by the multiplication on the right. -/
theorem mul_comul_of_frobeniusAlgebra [FrobeniusAlgebra k A] :
    μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] =
      Δ[ModuleCat.of k A] ▷ ModuleCat.of k A ≫ (α_ _ _ _).hom ≫
        ModuleCat.of k A ◁ μ[ModuleCat.of k A] :=
  ModuleCat.hom_ext FrobeniusAlgebra.comul_comp_mul_eq_lTensor

/-- For a Frobenius algebra the multiplication followed by the comultiplication is the
comultiplication on the right factor followed by the multiplication on the left. -/
theorem mul_comul'_of_frobeniusAlgebra [FrobeniusAlgebra k A] :
    μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] =
      ModuleCat.of k A ◁ Δ[ModuleCat.of k A] ≫ (α_ _ _ _).inv ≫
        μ[ModuleCat.of k A] ▷ ModuleCat.of k A :=
  ModuleCat.hom_ext FrobeniusAlgebra.comul_comp_mul_eq_rTensor

/-- The two Frobenius equations between the structure morphisms of the monoid and comonoid
object of `A` give the Frobenius law of the algebra `A`. -/
theorem frobeniusAlgebra_of_mul_comul
    (h₁ : μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] =
      Δ[ModuleCat.of k A] ▷ ModuleCat.of k A ≫ (α_ _ _ _).hom ≫
        ModuleCat.of k A ◁ μ[ModuleCat.of k A])
    (h₂ : μ[ModuleCat.of k A] ≫ Δ[ModuleCat.of k A] =
      ModuleCat.of k A ◁ Δ[ModuleCat.of k A] ≫ (α_ _ _ _).inv ≫
        μ[ModuleCat.of k A] ▷ ModuleCat.of k A) : FrobeniusAlgebra k A where
  comul_comp_mul_eq_rTensor := ModuleCat.hom_ext_iff.1 h₂
  comul_comp_mul_eq_lTensor := ModuleCat.hom_ext_iff.1 h₁

/-- The pairing `ε ∘ μ` of the monoid and comonoid object of `A` is invariant under the symmetry
exactly if the counit takes the same value on `a * b` and on `b * a`. -/
theorem braiding_mul_counit_iff :
    (β_ (ModuleCat.of k A) (ModuleCat.of k A)).hom ≫ μ[ModuleCat.of k A] ≫ ε[ModuleCat.of k A] =
        μ[ModuleCat.of k A] ≫ ε[ModuleCat.of k A] ↔
      ∀ a b : A, Coalgebra.counit (R := k) (a * b) = Coalgebra.counit (R := k) (b * a) := by
  constructor
  · intro h a b
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) (b ⊗ₜ[k] a) :)
  · intro h
    exact ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a)

end Coalgebra

/-- The monoid object of an algebra is commutative exactly if the algebra is. -/
theorem isCommMonObj_iff :
    IsCommMonObj (ModuleCat.of k A) ↔ ∀ a b : A, a * b = b * a := by
  constructor
  · intro h a b
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm (ModuleCat.of k A)))
      (b ⊗ₜ[k] a) :)
  · intro h
    exact ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a)⟩

section Hom

variable {B : Type u} [Ring B] [Algebra k B]

/-- A linear map between algebras is a homomorphism of the monoid objects exactly if it
preserves the unit and products. -/
theorem isMonHom_ofHom_iff (f : A →ₗ[k] B) :
    IsMonHom (ModuleCat.ofHom f) ↔ f 1 = 1 ∧ ∀ a b : A, f (a * b) = f a * f b := by
  constructor
  · intro h
    refine ⟨?_, fun a b => ?_⟩
    · have h1 : f (algebraMap k A 1) = algebraMap k B 1 :=
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom (ModuleCat.ofHom f)))
          (1 : k) :)
      rwa [map_one (algebraMap k A), map_one (algebraMap k B)] at h1
    · exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom (ModuleCat.ofHom f)))
        (a ⊗ₜ[k] b) :)
  · rintro ⟨h1, hm⟩
    refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_),
      ModuleCat.hom_ext (TensorProduct.ext' fun a b => hm a b)⟩
    show f (algebraMap k A 1) = algebraMap k B 1
    rw [map_one (algebraMap k A), map_one (algebraMap k B), h1]

variable [Coalgebra k A] [Coalgebra k B]

/-- A linear map between coalgebras is a homomorphism of the comonoid objects exactly if it
preserves the counit and coproducts. -/
theorem isComonHom_ofHom_iff (f : A →ₗ[k] B) :
    IsComonHom (ModuleCat.ofHom f) ↔
      (∀ a : A, Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a) ∧
        ∀ a : A, Coalgebra.comul (R := k) (f a) = TensorProduct.map f f (Coalgebra.comul a) := by
  constructor
  · intro h
    refine ⟨fun a => ?_, fun a => ?_⟩
    · exact (LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_counit (ModuleCat.ofHom f))) a :)
    · exact (LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_comul (ModuleCat.ofHom f))) a :)
  · rintro ⟨hc, hm⟩
    exact ⟨ModuleCat.hom_ext (LinearMap.ext hc), ModuleCat.hom_ext (LinearMap.ext hm)⟩

end Hom

end ModuleCat

namespace FrobeniusAlgebra

open Coalgebra

/-- The product `R × R` of two copies of a commutative ring, with the coproduct
`(a, b) ↦ (1, 0) ⊗ (a, 0) + (0, 1) ⊗ (0, b)` and the counit `(a, b) ↦ a + b`, is a Frobenius
algebra. -/
theorem prodSelf (R : Type*) [CommRing R] : FrobeniusAlgebra R (R × R) := by
  have e₁ : ∀ a c : R, ((a, 0) : R × R) ⊗ₜ[R] ((c, 0) : R × R) = (1, 0) ⊗ₜ[R] (a * c, 0) := by
    intro a c
    rw [show ((a, 0) : R × R) = a • ((1, 0) : R × R) by simp,
      show ((a * c, 0) : R × R) = a • ((c, 0) : R × R) by simp, TensorProduct.smul_tmul]
  have e₂ : ∀ b d : R, ((0, b) : R × R) ⊗ₜ[R] ((0, d) : R × R) = (0, 1) ⊗ₜ[R] (0, b * d) := by
    intro b d
    rw [show ((0, b) : R × R) = b • ((0, 1) : R × R) by simp,
      show ((0, b * d) : R × R) = b • ((0, d) : R × R) by simp, TensorProduct.smul_tmul]
  refine of_comul_mul ?_ ?_
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp [Prod.comul_apply, mul_add, e₁, e₂]
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp [Prod.comul_apply, add_mul, e₁, e₂]

end FrobeniusAlgebra
