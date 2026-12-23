/-
Frobenius algebras from linear structure maps: a module with a product, a unit, a coproduct
and a counit given as linear maps satisfying the Frobenius algebra relations is a Frobenius
algebra.
-/
import Canon.Frobenius.Basic
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Frobenius algebras from linear structure maps

A Frobenius algebra over `k` is often presented as a `k`-module `A` with four linear maps
`μ : A ⊗ A → A`, `η : k → A`, `Δ : A → A ⊗ A`, `ε : A → k` subject to associativity and unit
laws, coassociativity and counit laws, and the Frobenius law
`(μ ⊗ 1) ∘ (1 ⊗ Δ) = Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)`.  This file turns such data into the
typeclass form: a ring structure on `A` with `a * b = μ (a ⊗ₜ b)` and `1 = η 1`, an algebra
structure over `k` whose scalar action is the given one, a coalgebra structure with
comultiplication `Δ` and counit `ε`, and the proposition `FrobeniusAlgebra k A`.

Nothing here is an instance: the structures are reducible definitions, to be installed where
they are wanted.

## Main definitions

* `FrobeniusAlgebra.ringOfLinearMap`, `FrobeniusAlgebra.commRingOfLinearMap`: the ring
  structure defined by an associative unital (commutative) product.
* `FrobeniusAlgebra.algebraOfLinearMap`: the algebra structure over `k` on that ring.
* `FrobeniusAlgebra.coalgebraOfLinearMap`: the coalgebra structure.
* `FrobeniusAlgebra.bialgHomOfLinearMap`: a linear map commuting with the four structure maps,
  as a homomorphism `A →ₐc[k] B`.

## Main results

* `FrobeniusAlgebra.ofLinearMap`: the Frobenius law for the linear maps gives
  `FrobeniusAlgebra k A`.
-/

open scoped TensorProduct

universe u v w

namespace FrobeniusAlgebra

variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-- The ring structure on a `k`-module `A` defined by a linear map `μ : A ⊗ A → A` which is
associative and has `η 1` as a two-sided unit: `a * b = μ (a ⊗ₜ b)` and `1 = η 1`.  The
additive group is the given one. -/
@[reducible]
def ringOfLinearMap (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A)
    (hassoc : μ ∘ₗ μ.rTensor A =
      μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
    (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
    (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap) : Ring A :=
  { (inferInstance : AddCommGroup A) with
    mul := fun a b => μ (a ⊗ₜ b)
    one := η 1
    mul_assoc := fun a b c => LinearMap.congr_fun hassoc ((a ⊗ₜ b) ⊗ₜ c)
    one_mul := fun a => by
      have := LinearMap.congr_fun hone_mul ((1 : k) ⊗ₜ a)
      change μ (η 1 ⊗ₜ a) = a
      simpa using this
    mul_one := fun a => by
      have := LinearMap.congr_fun hmul_one (a ⊗ₜ (1 : k))
      change μ (a ⊗ₜ η 1) = a
      simpa using this
    left_distrib := fun a b c => by
      change μ (a ⊗ₜ (b + c)) = μ (a ⊗ₜ b) + μ (a ⊗ₜ c)
      rw [TensorProduct.tmul_add, map_add]
    right_distrib := fun a b c => by
      change μ ((a + b) ⊗ₜ c) = μ (a ⊗ₜ c) + μ (b ⊗ₜ c)
      rw [TensorProduct.add_tmul, map_add]
    zero_mul := fun a => by
      change μ (0 ⊗ₜ a) = 0
      rw [TensorProduct.zero_tmul, map_zero]
    mul_zero := fun a => by
      change μ (a ⊗ₜ 0) = 0
      rw [TensorProduct.tmul_zero, map_zero] }

/-- The commutative ring structure on a `k`-module `A` defined by a linear map
`μ : A ⊗ A → A` which is associative, commutative and has `η 1` as a unit. -/
@[reducible]
def commRingOfLinearMap (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A)
    (hassoc : μ ∘ₗ μ.rTensor A =
      μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
    (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
    (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap)
    (hcomm : μ ∘ₗ (TensorProduct.comm k A A).toLinearMap = μ) : CommRing A :=
  { ringOfLinearMap μ η hassoc hone_mul hmul_one with
    mul_comm := fun a b => LinearMap.congr_fun hcomm (b ⊗ₜ a) }

section Algebra

variable (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A)
  (hassoc : μ ∘ₗ μ.rTensor A =
    μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
  (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
  (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap)

/-- The `k`-algebra structure on the ring `ringOfLinearMap μ η _ _ _`.  Its scalar action is the
given action of `k` on the module `A`, and its structure map is `η`. -/
@[reducible]
def algebraOfLinearMap :
    @Algebra k A _ (ringOfLinearMap μ η hassoc hone_mul hmul_one).toSemiring :=
  letI := ringOfLinearMap μ η hassoc hone_mul hmul_one
  Algebra.ofModule
    (fun r x y => by
      change μ ((r • x) ⊗ₜ y) = r • μ (x ⊗ₜ y)
      rw [← TensorProduct.smul_tmul', map_smul])
    (fun r x y => by
      change μ (x ⊗ₜ (r • y)) = r • μ (x ⊗ₜ y)
      rw [TensorProduct.tmul_smul, map_smul])

/-- The module structure underlying `algebraOfLinearMap` is the given one. -/
theorem toModule_algebraOfLinearMap :
    @Algebra.toModule k A _ (ringOfLinearMap μ η hassoc hone_mul hmul_one).toSemiring
      (algebraOfLinearMap μ η hassoc hone_mul hmul_one) = (inferInstance : Module k A) :=
  rfl

/-- The structure map of `algebraOfLinearMap` is the unit map `η`. -/
theorem algebraMap_algebraOfLinearMap (r : k) :
    @algebraMap k A _ (ringOfLinearMap μ η hassoc hone_mul hmul_one).toSemiring
      (algebraOfLinearMap μ η hassoc hone_mul hmul_one) r = η r := by
  change r • η 1 = η r
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The multiplication map of the ring `ringOfLinearMap μ η _ _ _` is `μ`. -/
theorem mul'_ofLinearMap :
    letI := ringOfLinearMap μ η hassoc hone_mul hmul_one
    letI := algebraOfLinearMap μ η hassoc hone_mul hmul_one
    LinearMap.mul' k A = μ := by
  let _ := ringOfLinearMap μ η hassoc hone_mul hmul_one
  let _ := algebraOfLinearMap μ η hassoc hone_mul hmul_one
  ext a b
  rfl

end Algebra

section Coalgebra

variable (Δ : A →ₗ[k] A ⊗[k] A) (ε : A →ₗ[k] k)
  (hcoassoc : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    Δ.lTensor A ∘ₗ Δ)
  (hrcounit : ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1)
  (hlcounit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1)

/-- The coalgebra structure on a `k`-module `A` with comultiplication `Δ` and counit `ε`, for
linear maps satisfying coassociativity and the two counit laws. -/
@[reducible]
def coalgebraOfLinearMap : Coalgebra k A :=
  { comul := Δ
    counit := ε
    coassoc := hcoassoc
    rTensor_counit_comp_comul := hrcounit
    lTensor_counit_comp_comul := hlcounit }

end Coalgebra

section Frobenius

variable (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A)
  (hassoc : μ ∘ₗ μ.rTensor A =
    μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
  (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
  (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap)
  (Δ : A →ₗ[k] A ⊗[k] A) (ε : A →ₗ[k] k)
  (hcoassoc : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    Δ.lTensor A ∘ₗ Δ)
  (hrcounit : ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1)
  (hlcounit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1)

/-- A module with linear maps `μ`, `η`, `Δ`, `ε` forming an algebra and a coalgebra and
satisfying `Δ ∘ μ = (μ ⊗ 1) ∘ (1 ⊗ Δ)` and `Δ ∘ μ = (1 ⊗ μ) ∘ (Δ ⊗ 1)` is a Frobenius algebra
for the ring, algebra and coalgebra structures that these maps define. -/
theorem ofLinearMap
    (hfrob₁ : Δ ∘ₗ μ =
      μ.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ Δ.lTensor A)
    (hfrob₂ : Δ ∘ₗ μ =
      μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A) :
    @FrobeniusAlgebra k A _ (ringOfLinearMap μ η hassoc hone_mul hmul_one).toSemiring
      (algebraOfLinearMap μ η hassoc hone_mul hmul_one)
      (coalgebraOfLinearMap Δ ε hcoassoc hrcounit hlcounit) := by
  let _ := ringOfLinearMap μ η hassoc hone_mul hmul_one
  let _ := algebraOfLinearMap μ η hassoc hone_mul hmul_one
  let _ := coalgebraOfLinearMap Δ ε hcoassoc hrcounit hlcounit
  have hμ : LinearMap.mul' k A = μ := mul'_ofLinearMap μ η hassoc hone_mul hmul_one
  exact ⟨by rw [hμ]; exact hfrob₁, by rw [hμ]; exact hfrob₂⟩

end Frobenius

section Hom

variable {B : Type w} [AddCommGroup B] [Module k B]
  (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A)
  (hassoc : μ ∘ₗ μ.rTensor A =
    μ ∘ₗ μ.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap)
  (hone_mul : μ ∘ₗ η.rTensor A = (TensorProduct.lid k A).toLinearMap)
  (hmul_one : μ ∘ₗ η.lTensor A = (TensorProduct.rid k A).toLinearMap)
  (Δ : A →ₗ[k] A ⊗[k] A) (ε : A →ₗ[k] k)
  (hcoassoc : (TensorProduct.assoc k A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ =
    Δ.lTensor A ∘ₗ Δ)
  (hrcounit : ε.rTensor A ∘ₗ Δ = TensorProduct.mk k k A 1)
  (hlcounit : ε.lTensor A ∘ₗ Δ = (TensorProduct.mk k A k).flip 1)
  (μ' : B ⊗[k] B →ₗ[k] B) (η' : k →ₗ[k] B)
  (hassoc' : μ' ∘ₗ μ'.rTensor B =
    μ' ∘ₗ μ'.lTensor B ∘ₗ (TensorProduct.assoc k B B B).toLinearMap)
  (hone_mul' : μ' ∘ₗ η'.rTensor B = (TensorProduct.lid k B).toLinearMap)
  (hmul_one' : μ' ∘ₗ η'.lTensor B = (TensorProduct.rid k B).toLinearMap)
  (Δ' : B →ₗ[k] B ⊗[k] B) (ε' : B →ₗ[k] k)
  (hcoassoc' : (TensorProduct.assoc k B B B).toLinearMap ∘ₗ Δ'.rTensor B ∘ₗ Δ' =
    Δ'.lTensor B ∘ₗ Δ')
  (hrcounit' : ε'.rTensor B ∘ₗ Δ' = TensorProduct.mk k k B 1)
  (hlcounit' : ε'.lTensor B ∘ₗ Δ' = (TensorProduct.mk k B k).flip 1)

/-- A linear map `f : A → B` which commutes with the products, units, coproducts and counits
given by linear maps is a homomorphism of algebras and of coalgebras for the structures that
these maps define. -/
@[reducible]
def bialgHomOfLinearMap (f : A →ₗ[k] B)
    (hμ : f ∘ₗ μ = μ' ∘ₗ TensorProduct.map f f) (hη : f ∘ₗ η = η')
    (hΔ : Δ' ∘ₗ f = TensorProduct.map f f ∘ₗ Δ) (hε : ε' ∘ₗ f = ε) :
    @BialgHom k A B _ (ringOfLinearMap μ η hassoc hone_mul hmul_one).toSemiring
      (algebraOfLinearMap μ η hassoc hone_mul hmul_one)
      (ringOfLinearMap μ' η' hassoc' hone_mul' hmul_one').toSemiring
      (algebraOfLinearMap μ' η' hassoc' hone_mul' hmul_one')
      (coalgebraOfLinearMap Δ ε hcoassoc hrcounit hlcounit).toCoalgebraStruct
      (coalgebraOfLinearMap Δ' ε' hcoassoc' hrcounit' hlcounit').toCoalgebraStruct :=
  letI := ringOfLinearMap μ η hassoc hone_mul hmul_one
  letI := algebraOfLinearMap μ η hassoc hone_mul hmul_one
  letI := ringOfLinearMap μ' η' hassoc' hone_mul' hmul_one'
  letI := algebraOfLinearMap μ' η' hassoc' hone_mul' hmul_one'
  letI := coalgebraOfLinearMap Δ ε hcoassoc hrcounit hlcounit
  letI := coalgebraOfLinearMap Δ' ε' hcoassoc' hrcounit' hlcounit'
  { f with
    counit_comp := hε
    map_comp_comul := hΔ.symm
    map_one' := LinearMap.congr_fun hη 1
    map_mul' := fun a b => LinearMap.congr_fun hμ (a ⊗ₜ b) }

@[simp]
theorem bialgHomOfLinearMap_apply (f : A →ₗ[k] B)
    (hμ : f ∘ₗ μ = μ' ∘ₗ TensorProduct.map f f) (hη : f ∘ₗ η = η')
    (hΔ : Δ' ∘ₗ f = TensorProduct.map f f ∘ₗ Δ) (hε : ε' ∘ₗ f = ε) (a : A) :
    (bialgHomOfLinearMap μ η hassoc hone_mul hmul_one Δ ε hcoassoc hrcounit hlcounit
      μ' η' hassoc' hone_mul' hmul_one' Δ' ε' hcoassoc' hrcounit' hlcounit' f hμ hη hΔ hε).toFun a
        = f a :=
  rfl

end Hom

end FrobeniusAlgebra
