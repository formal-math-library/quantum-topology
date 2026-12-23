/-
Lax symmetric monoidal functors to modules, on elements.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Structures
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Tactic.NormNum.Inv

/-!
# Realisations of a symmetric monoidal category by modules

A realisation of a symmetric monoidal category is a lax symmetric monoidal functor to the modules
over a commutative ring, described by its values on elements: there is an element `x ⊠ y` of the
module of `X ⊗ Y` for elements `x` of the module of `X` and `y` of the module of `Y`.  It turns
monoid objects into algebras and Lie bialgebras into Lie algebras.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Realisation`: a realisation.
* `FurtherTheorems.EtingofKazhdan.Realisation.algebra`: the algebra of a monoid object.
* `FurtherTheorems.EtingofKazhdan.Realisation.lieAlgebra`: the Lie algebra of a Lie bialgebra.
-/

universe v u w t

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace FurtherTheorems.EtingofKazhdan

/-- A lax symmetric monoidal functor from a preadditive braided category to the modules over `K`,
described on elements. -/
structure Realisation (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] (K : Type t) [CommRing K] where
  /-- The module of an object. -/
  obj : C → Type w
  [addCommGroup : ∀ X, AddCommGroup (obj X)]
  [module : ∀ X, Module K (obj X)]
  /-- The linear map of a morphism. -/
  map {X Y : C} (f : X ⟶ Y) : obj X →ₗ[K] obj Y
  map_id {X : C} (x : obj X) : map (𝟙 X) x = x
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj X) : map (f ≫ g) x = map g (map f x)
  map_add {X Y : C} (f g : X ⟶ Y) (x : obj X) : map (f + g) x = map f x + map g x
  /-- The element `x ⊠ y`. -/
  pair {X Y : C} : obj X →ₗ[K] obj Y →ₗ[K] obj (X ⊗ Y)
  /-- The unit element. -/
  one : obj (𝟙_ C)
  map_whiskerRight {X Y : C} (f : X ⟶ Y) {Z : C} (x : obj X) (z : obj Z) :
    map (f ▷ Z) (pair x z) = pair (map f x) z
  map_whiskerLeft {X Y : C} (f : X ⟶ Y) {Z : C} (z : obj Z) (x : obj X) :
    map (Z ◁ f) (pair z x) = pair z (map f x)
  map_associator {X Y Z : C} (x : obj X) (y : obj Y) (z : obj Z) :
    map (α_ X Y Z).hom (pair (pair x y) z) = pair x (pair y z)
  map_leftUnitor {X : C} (x : obj X) : map (λ_ X).hom (pair one x) = x
  map_rightUnitor {X : C} (x : obj X) : map (ρ_ X).hom (pair x one) = x
  map_braiding {X Y : C} (x : obj X) (y : obj Y) : map (β_ X Y).hom (pair x y) = pair y x

/-- A morphism from a Lie bialgebra to a monoid object that turns the bracket into the
commutator. -/
def IsLieHom {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
    {L A : C} [LieBialgObj L] [MonObj A] (f : L ⟶ A) : Prop :=
  LieBialgObj.bracket ≫ f = (f ⊗ₘ f) ≫ (μ[A] - (β_ A A).hom ≫ μ[A])

namespace Realisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {K : Type t} [CommRing K] (E : Realisation.{v, u, w, t} C K)

instance (X : C) : AddCommGroup (E.obj X) :=
  E.addCommGroup X

instance (X : C) : Module K (E.obj X) :=
  E.module X

attribute [simp] map_id map_comp map_add map_whiskerRight map_whiskerLeft map_associator
  map_leftUnitor map_rightUnitor map_braiding

variable {X Y Z X' Y' : C}

/-- The linear map of a morphism, as an additive map of morphisms. -/
theorem map_sub (f g : X ⟶ Y) (x : E.obj X) : E.map (f - g) x = E.map f x - E.map g x := by
  rw [eq_sub_iff_add_eq, ← E.map_add, sub_add_cancel]

/-- The linear map of the zero morphism. -/
@[simp]
theorem map_zero_apply (x : E.obj X) : E.map (0 : X ⟶ Y) x = 0 := by
  rw [← sub_self (0 : X ⟶ Y), E.map_sub, sub_self]

/-- The linear map of the opposite of a morphism. -/
theorem map_neg (f : X ⟶ Y) (x : E.obj X) : E.map (-f) x = -E.map f x := by
  have h := E.map_add f (-f) x
  have h0 := E.map_sub f f x
  rw [sub_self, sub_self] at h0
  rw [add_neg_cancel, h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The inverse associator on elements. -/
@[simp]
theorem map_associator_inv (x : E.obj X) (y : E.obj Y) (z : E.obj Z) :
    E.map (α_ X Y Z).inv (E.pair x (E.pair y z)) = E.pair (E.pair x y) z := by
  rw [← E.map_associator, ← E.map_comp, Iso.hom_inv_id, E.map_id]

/-- The inverse left unitor on elements. -/
@[simp]
theorem map_leftUnitor_inv (x : E.obj X) : E.map (λ_ X).inv x = E.pair E.one x := by
  conv_lhs => rw [← E.map_leftUnitor x]
  rw [← E.map_comp, Iso.hom_inv_id, E.map_id]

/-- The inverse right unitor on elements. -/
@[simp]
theorem map_rightUnitor_inv (x : E.obj X) : E.map (ρ_ X).inv x = E.pair x E.one := by
  conv_lhs => rw [← E.map_rightUnitor x]
  rw [← E.map_comp, Iso.hom_inv_id, E.map_id]

/-- The tensor product of two morphisms on elements. -/
@[simp]
theorem map_tensorHom (f : X ⟶ Y) (g : X' ⟶ Y') (x : E.obj X) (x' : E.obj X') :
    E.map (f ⊗ₘ g) (E.pair x x') = E.pair (E.map f x) (E.map g x') := by
  rw [tensorHom_def, E.map_comp, E.map_whiskerRight, E.map_whiskerLeft]

/-- The exchange of the middle factors on elements. -/
@[simp]
theorem map_tensorμ (x : E.obj X) (y : E.obj Y) (x' : E.obj X') (y' : E.obj Y') :
    E.map (tensorμ X Y X' Y') (E.pair (E.pair x y) (E.pair x' y')) =
      E.pair (E.pair x x') (E.pair y y') := by
  simp [tensorμ]

/-! ### Algebras -/

section Algebra

variable (A : C) [MonObj A]

/-- The module of a monoid object is a ring. -/
instance ring : Ring (E.obj A) where
  __ := E.addCommGroup A
  mul x y := E.map μ[A] (E.pair x y)
  one := E.map η[A] E.one
  left_distrib x y z := by
    change E.map μ[A] (E.pair x (y + z)) = E.map μ[A] (E.pair x y) + E.map μ[A] (E.pair x z)
    rw [_root_.map_add, _root_.map_add]
  right_distrib x y z := by
    change E.map μ[A] (E.pair (x + y) z) = E.map μ[A] (E.pair x z) + E.map μ[A] (E.pair y z)
    rw [_root_.map_add, LinearMap.add_apply, _root_.map_add]
  zero_mul x := by
    change E.map μ[A] (E.pair 0 x) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  mul_zero x := by
    change E.map μ[A] (E.pair x 0) = 0
    rw [map_zero, map_zero]
  mul_assoc x y z := by
    change E.map μ[A] (E.pair (E.map μ[A] (E.pair x y)) z) =
      E.map μ[A] (E.pair x (E.map μ[A] (E.pair y z)))
    rw [← E.map_whiskerRight, ← E.map_comp, MonObj.mul_assoc, E.map_comp, E.map_comp,
      E.map_associator, E.map_whiskerLeft]
  one_mul x := by
    change E.map μ[A] (E.pair (E.map η[A] E.one) x) = x
    rw [← E.map_whiskerRight, ← E.map_comp, MonObj.one_mul, E.map_leftUnitor]
  mul_one x := by
    change E.map μ[A] (E.pair x (E.map η[A] E.one)) = x
    rw [← E.map_whiskerLeft, ← E.map_comp, MonObj.mul_one, E.map_rightUnitor]

variable {A}

/-- The product of the algebra of a monoid object. -/
theorem mul_def (x y : E.obj A) : x * y = E.map μ[A] (E.pair x y) :=
  rfl

/-- The unit of the algebra of a monoid object. -/
theorem one_def : (1 : E.obj A) = E.map η[A] E.one :=
  rfl

variable (A) in
/-- The module of a monoid object is an algebra. -/
instance algebra : Algebra K (E.obj A) :=
  Algebra.ofModule
    (fun r x y => by rw [mul_def, mul_def, map_smul, LinearMap.smul_apply, map_smul])
    (fun r x y => by rw [mul_def, mul_def, map_smul, map_smul])

/-- The homomorphism of algebras of a morphism of monoid objects. -/
def algHom {B : C} [MonObj B] (f : A ⟶ B) [IsMonHom f] : E.obj A →ₐ[K] E.obj B :=
  AlgHom.ofLinearMap (E.map f) (by rw [one_def, one_def, ← E.map_comp, IsMonHom.one_hom])
    fun x y => by
      rw [mul_def, mul_def, ← E.map_comp, IsMonHom.mul_hom, E.map_comp, E.map_tensorHom]

/-- The values of the homomorphism of algebras of a morphism of monoid objects. -/
@[simp]
theorem algHom_apply {B : C} [MonObj B] (f : A ⟶ B) [IsMonHom f] (x : E.obj A) :
    E.algHom f x = E.map f x :=
  rfl

/-- The product in the algebra of a tensor product is taken in both factors. -/
theorem pair_mul_pair {B : C} [MonObj B] (x x' : E.obj A) (y y' : E.obj B) :
    E.pair x y * E.pair x' y' = E.pair (x * x') (y * y') := by
  rw [mul_def, mul_def, mul_def]
  change E.map (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) _ = _
  rw [E.map_comp, E.map_tensorμ, E.map_tensorHom]

/-- The unit in the algebra of a tensor product. -/
theorem pair_one_one {B : C} [MonObj B] :
    E.pair (1 : E.obj A) (1 : E.obj B) = (1 : E.obj (A ⊗ B)) := by
  rw [one_def, one_def, one_def]
  change _ = E.map ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) _
  rw [E.map_comp, E.map_leftUnitor_inv, E.map_tensorHom]

end Algebra

/-! ### Lie algebras -/

/-- The exchange of the first two factors on elements. -/
@[simp]
theorem map_swapLeft (x : E.obj X) (y : E.obj Y) (z : E.obj Z) :
    E.map (swapLeft X Y Z) (E.pair x (E.pair y z)) = E.pair y (E.pair x z) := by
  simp [swapLeft]

section Lie

variable [Algebra ℚ K] (L : C) [LieBialgObj L]

/-- The module of a Lie bialgebra is a Lie ring. -/
instance lieRing : LieRing (E.obj L) where
  __ := E.addCommGroup L
  bracket x y := E.map (LieBialgObj.bracket (L := L)) (E.pair x y)
  add_lie x y z := by
    change E.map _ (E.pair (x + y) z) = E.map _ (E.pair x z) + E.map _ (E.pair y z)
    rw [_root_.map_add, LinearMap.add_apply, _root_.map_add]
  lie_add x y z := by
    change E.map _ (E.pair x (y + z)) = E.map _ (E.pair x y) + E.map _ (E.pair x z)
    rw [_root_.map_add, _root_.map_add]
  lie_self x := by
    have h := congrArg (fun f => E.map f (E.pair x x)) (LieBialgObj.bracket_symm (L := L))
    rw [E.map_comp, E.map_braiding, E.map_neg] at h
    have h2 : (2 : K) • E.map (LieBialgObj.bracket (L := L)) (E.pair x x) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    have h3 : algebraMap ℚ K 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    rw [← one_smul K (E.map (LieBialgObj.bracket (L := L)) (E.pair x x)), ← h3, mul_smul, h2,
      smul_zero]
  leibniz_lie x y z := by
    have h := congrArg (fun f => E.map f (E.pair x (E.pair y z))) (LieBialgObj.leibniz (L := L))
    simpa using h

variable {L}

/-- The bracket of the Lie algebra of a Lie bialgebra. -/
theorem lie_def (x y : E.obj L) :
    ⁅x, y⁆ = E.map (LieBialgObj.bracket (L := L)) (E.pair x y) :=
  rfl

variable (L) in
/-- The module of a Lie bialgebra is a Lie algebra. -/
instance lieAlgebra : LieAlgebra K (E.obj L) where
  lie_smul r x y := by
    rw [lie_def, lie_def, map_smul, map_smul]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The homomorphism of Lie algebras of a morphism from a Lie bialgebra to a monoid object that
turns the bracket into the commutator. -/
def lieHom {A : C} [MonObj A] (f : L ⟶ A) (hf : IsLieHom f) : E.obj L →ₗ⁅K⁆ E.obj A where
  __ := E.map f
  map_lie' {x y} := by
    change E.map f ⁅x, y⁆ = E.map f x * E.map f y - E.map f y * E.map f x
    rw [lie_def, ← E.map_comp, hf, E.map_comp, E.map_tensorHom, E.map_sub, E.map_comp,
      E.map_braiding, mul_def, mul_def]

/-- The values of the homomorphism of Lie algebras of a morphism. -/
@[simp]
theorem lieHom_apply {A : C} [MonObj A] (f : L ⟶ A) (hf : IsLieHom f) (x : E.obj L) :
    E.lieHom f hf x = E.map f x :=
  rfl

end Lie

end Realisation

end FurtherTheorems.EtingofKazhdan
