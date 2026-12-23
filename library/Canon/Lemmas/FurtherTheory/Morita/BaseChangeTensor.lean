/-
Extension of scalars between Morita bicategories and the tensor product over the ground ring.
-/
import Canon.Lemmas.FurtherTheory.Morita.BaseChange
import Canon.Morita.SymmetricMonoidal

/-!
# Extension of scalars commutes with the tensor product

Let `K` be a commutative algebra over a commutative ring `k`. The isomorphisms
`(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` of algebras and the same maps of bimodules give an adjoint
equivalence between the two homomorphisms `(A, B) ↦ (K ⊗ A) ⊗_K (K ⊗ B)` and
`(A, B) ↦ K ⊗ (A ⊗ B)` of bicategories.

## Main definitions

* `FurtherTheory.MoritaBaseChange.distrib K X Y`: the isomorphism
  `(K ⊗ X) ⊗_K (K ⊗ Y) ≃ K ⊗ (X ⊗ Y)` of modules.
* `FurtherTheory.MoritaBaseChange.chi k K`: the adjoint equivalence.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule

section Modules

variable {k : Type*} [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
  (X Y : Type*) [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The isomorphism `(K ⊗ X) ⊗_K (K ⊗ Y) ≃ K ⊗ (X ⊗ Y)`,
`(q ⊗ x) ⊗ (r ⊗ y) ↦ r q ⊗ (x ⊗ y)`. -/
def distrib : (K ⊗[k] X) ⊗[K] (K ⊗[k] Y) ≃ₗ[K] K ⊗[k] (X ⊗[k] Y) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange k K X Y).symm

variable {X Y}

/-- The comparison of tensor products over `K` and `k` at pure tensors. -/
@[simp]
theorem distrib_tmul (q r : K) (x : X) (y : Y) :
    distrib K X Y ((q ⊗ₜ[k] x) ⊗ₜ[K] (r ⊗ₜ[k] y)) = (r * q) ⊗ₜ[k] (x ⊗ₜ[k] y) :=
  rfl

/-- Two `K`-linear maps out of `(K ⊗ X) ⊗_K (K ⊗ Y)` that agree at the elements
`(1 ⊗ x) ⊗ (1 ⊗ y)` are equal. -/
theorem ext_one_tmul₂ {Q : Type*} [AddCommGroup Q] [Module K Q]
    {f g : (K ⊗[k] X) ⊗[K] (K ⊗[k] Y) →ₗ[K] Q}
    (h : ∀ x y, f (((1 : K) ⊗ₜ[k] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] y)) =
      g (((1 : K) ⊗ₜ[k] x) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] y))) : f = g :=
  TensorProduct.ext <| ext_one_tmul K fun x => ext_one_tmul K fun y => h x y

end Modules

section Algebras

variable {k : Type*} [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
  (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The isomorphism `(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` of algebras. -/
def distribAlg : (K ⊗[k] A) ⊗[K] (K ⊗[k] B) ≃ₐ[K] K ⊗[k] (A ⊗[k] B) :=
  AlgEquiv.ofLinearEquiv (distrib K A B)
    (congrArg (fun r : K => r ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : B))) (mul_one (1 : K)))
    fun p q => LinearMap.congr_fun₂
      (f := (LinearMap.mul K ((K ⊗[k] A) ⊗[K] (K ⊗[k] B))).compr₂ (distrib K A B).toLinearMap)
      (g := (LinearMap.mul K (K ⊗[k] (A ⊗[k] B))).compl₁₂ (distrib K A B).toLinearMap
        (distrib K A B).toLinearMap)
      (ext_one_tmul₂ K fun a b => ext_one_tmul₂ K fun a' b' => by
        show distrib K A B (((1 : K) ⊗ₜ[k] a) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) *
          ((1 : K) ⊗ₜ[k] a') ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b')) =
            (1 * 1 : K) ⊗ₜ[k] (a ⊗ₜ[k] b) * (1 * 1 : K) ⊗ₜ[k] (a' ⊗ₜ[k] b')
        simp only [Algebra.TensorProduct.tmul_mul_tmul, distrib_tmul]) p q

end Algebras

variable (k K : Type u) [CommRing k] [CommRing K] [Algebra k K]

/-- The homomorphism `(A, B) ↦ (K ⊗ A) ⊗_K (K ⊗ B)`. -/
abbrev source : Alg2.{u} k × Alg2.{u} k ⥤ᵖ Alg2.{u} K :=
  ((functor k K).prod (functor k K)).comp (tensorAssociator K).tensor

/-- The homomorphism `(A, B) ↦ K ⊗ (A ⊗ B)`. -/
abbrev target : Alg2.{u} k × Alg2.{u} k ⥤ᵖ Alg2.{u} K :=
  (tensorAssociator k).tensor.comp (functor k K)

variable {k} in
/-- The isomorphism `(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` of algebras, for objects of the Morita
bicategory. -/
def chiEquiv (A B : Alg2.{u} k) :
    ((tensorAssociator K).tensorObj ((functor k K).obj A) ((functor k K).obj B)).carrier ≃ₐ[K]
      ((functor k K).obj ((tensorAssociator k).tensorObj A B)).carrier :=
  distribAlg K A.carrier B.carrier

/-- The isomorphisms `(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` on algebras and on bimodules. -/
def transportMaps : TransportMaps (source k K) (target k K) :=
  (fun X => chiEquiv K X.1 X.2, fun f => distrib K f.1.carrier f.2.carrier)

/-- These isomorphisms are linear, natural and compatible with units and composition. -/
theorem isTransport : IsTransport (transportMaps k K) :=
  ⟨fun {X Y} f => ⟨fun a m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ ((source k K).map f).str.lsmul.toLinearMap
      (distrib K f.1.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ (((target k K).map f).str.lsmul.toLinearMap ∘ₗ
        (distribAlg K X.1.carrier X.2.carrier).toLinearMap)
      (distrib K f.1.carrier f.2.carrier).toLinearMap)
    (ext_one_tmul₂ K fun a b => ext_one_tmul₂ K fun a' b' => by rfl) a m,
    fun b m => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (((source k K).map f).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv K).toLinearMap)
      (distrib K f.1.carrier f.2.carrier).toLinearMap)
    (g := LinearMap.compl₂ (((target k K).map f).str.rsmul.toLinearMap ∘ₗ
        (opLinearEquiv K).toLinearMap ∘ₗ (distribAlg K Y.1.carrier Y.2.carrier).toLinearMap)
      (distrib K f.1.carrier f.2.carrier).toLinearMap)
    (ext_one_tmul₂ K fun a b => ext_one_tmul₂ K fun a' b' => by rfl) b.unop m⟩,
    fun {_ _ f g} η m => LinearMap.congr_fun
    (f := (distrib K g.1.carrier g.2.carrier).toLinearMap ∘ₗ
      ((source k K).map₂ η).toLinearMap)
    (g := ((target k K).map₂ η).toLinearMap ∘ₗ
      (distrib K f.1.carrier f.2.carrier).toLinearMap)
    (ext_one_tmul₂ K fun _ _ => rfl) m,
    fun X a => LinearMap.congr_fun
    (f := (distrib K X.1.carrier X.2.carrier).toLinearMap ∘ₗ
      ((source k K).mapId X).inv.toLinearMap)
    (g := ((target k K).mapId X).inv.toLinearMap ∘ₗ
      (distribAlg K X.1.carrier X.2.carrier).toLinearMap)
    (ext_one_tmul₂ K fun _ _ => rfl) a,
    fun f g m n => LinearMap.congr_fun₂
    (f := LinearMap.compr₂ (tmul ((source k K).map f).str ((source k K).map g).str)
      ((distrib K (f ≫ g).1.carrier (f ≫ g).2.carrier).toLinearMap ∘ₗ
        ((source k K).mapComp f g).inv.toLinearMap))
    (g := ((tmul ((target k K).map f).str ((target k K).map g).str).compl₁₂
      (distrib K f.1.carrier f.2.carrier).toLinearMap
      (distrib K g.1.carrier g.2.carrier).toLinearMap).compr₂
      ((target k K).mapComp f g).inv.toLinearMap)
    (ext_one_tmul₂ K fun _ _ => ext_one_tmul₂ K fun _ _ => by rfl) m n⟩

/-- Extension of scalars commutes with the tensor product: the adjoint equivalence whose components
are the bimodules of the isomorphisms `(K ⊗ A) ⊗_K (K ⊗ B) ≃ K ⊗ (A ⊗ B)` of algebras. -/
def chi : source k K ≌ target k K :=
  transportEquivalence (transportMaps k K) (isTransport k K)

end FurtherTheory.MoritaBaseChange
