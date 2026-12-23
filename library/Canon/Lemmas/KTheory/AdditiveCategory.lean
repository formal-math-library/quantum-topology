import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Additive categories: isomorphism classes, and vector spaces

Facts on categories with finite biproducts that are used to compute split Grothendieck groups.

* The isomorphism classes of objects form a commutative monoid under the biproduct. Its group
  completion receives every additive invariant of objects, and two objects have the same image
  there exactly when they are stably isomorphic.
* Vector spaces over a field: finite-dimensional vector spaces have finite biproducts, the
  dimension is additive on biproducts, a linear equivalence with a product gives an isomorphism
  with the biproduct, and the space of sequences in `V` is the product of `V` and itself.
-/

universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject Module

namespace KTheory

section IsoClasses

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteBiproducts C]

/-- The biproduct on isomorphism classes of objects. -/
@[reducible]
noncomputable def isoClassAdd : Add (Quotient (isIsomorphicSetoid C)) :=
  ⟨Quotient.map₂ (fun X Y => X ⊞ Y) (by
    rintro X X' ⟨e⟩ Y Y' ⟨e'⟩
    exact ⟨biprod.mapIso e e'⟩)⟩

/-- Isomorphism classes of objects form a commutative monoid under the biproduct. -/
@[reducible]
noncomputable def isoClassAddCommMonoid : AddCommMonoid (Quotient (isIsomorphicSetoid C)) :=
  letI := isoClassAdd (C := C)
  letI : Zero (Quotient (isIsomorphicSetoid C)) := ⟨Quotient.mk _ 0⟩
  { add_assoc := by
      rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
      exact Quotient.sound ⟨biprod.associator X Y Z⟩
    zero_add := by
      rintro ⟨X⟩
      exact Quotient.sound ⟨(isoZeroBiprod (isZero_zero C)).symm⟩
    add_zero := by
      rintro ⟨X⟩
      exact Quotient.sound ⟨(isoBiprodZero (isZero_zero C)).symm⟩
    add_comm := by
      rintro ⟨X⟩ ⟨Y⟩
      exact Quotient.sound ⟨biprod.braiding X Y⟩
    nsmul := nsmulRec }

/-- In the group completion of the monoid of isomorphism classes, two objects have the same
image exactly when they become isomorphic after adding a common summand. -/
theorem isoClass_of_eq_iff {X Y : C} :
    letI := isoClassAddCommMonoid (C := C)
    Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X) =
        Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) Y) ↔
      ∃ Z : C, Nonempty (X ⊞ Z ≅ Y ⊞ Z) := by
  let _ := isoClassAddCommMonoid (C := C)
  constructor
  · intro h
    obtain ⟨⟨⟨Z⟩, _⟩, hc⟩ := (AddLocalization.addMonoidOf
      (⊤ : AddSubmonoid (Quotient (isIsomorphicSetoid C)))).eq_iff_exists.1 h
    have hc' : Quotient.mk (isIsomorphicSetoid C) (Z ⊞ X) = Quotient.mk _ (Z ⊞ Y) := hc
    obtain ⟨e⟩ := Quotient.exact hc'
    exact ⟨Z, ⟨biprod.braiding X Z ≪≫ e ≪≫ biprod.braiding Z Y⟩⟩
  · rintro ⟨Z, ⟨e⟩⟩
    have h : Quotient.mk (isIsomorphicSetoid C) X + Quotient.mk (isIsomorphicSetoid C) Z =
        Quotient.mk (isIsomorphicSetoid C) Y + Quotient.mk (isIsomorphicSetoid C) Z :=
      Quotient.sound ⟨e⟩
    have h' := congrArg Algebra.GrothendieckAddGroup.of h
    rw [map_add, map_add] at h'
    exact add_right_cancel h'

/-- The image of an object in the group completion of the monoid of isomorphism classes is
additive: an isomorphism `X ≅ Y ⊞ Z` gives the sum of the images of `Y` and `Z`. -/
theorem isoClass_of_eq_add {X Y Z : C} (e : X ≅ Y ⊞ Z) :
    letI := isoClassAddCommMonoid (C := C)
    Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) X) =
      Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) Y) +
        Algebra.GrothendieckAddGroup.of (Quotient.mk (isIsomorphicSetoid C) Z) := by
  let _ := isoClassAddCommMonoid (C := C)
  have h : Quotient.mk (isIsomorphicSetoid C) X =
      Quotient.mk (isIsomorphicSetoid C) Y + Quotient.mk (isIsomorphicSetoid C) Z :=
    Quotient.sound ⟨e⟩
  rw [h, map_add]

end IsoClasses

section VectorSpaces

variable (K : Type u) [Field K]

/-- The category of finite-dimensional vector spaces has finite biproducts. -/
theorem hasFiniteBiproducts_fgModuleCat : HasFiniteBiproducts (FGModuleCat.{u} K) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {K}

section FG

attribute [local instance] hasFiniteBiproducts_fgModuleCat
  hasBinaryBiproducts_of_finite_biproducts

/-- A finite-dimensional vector space that is isomorphic to a biproduct `Y ⊞ Z` is linearly
equivalent to the product `Y × Z`. -/
noncomputable def linearEquivProdOfIsoBiprod {X Y Z : FGModuleCat.{u} K} (e : X ≅ Y ⊞ Z) :
    X ≃ₗ[K] Y × Z :=
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K))
  ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).mapIso e ≪≫
    (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).mapBiprod Y Z ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv

/-- The dimension is additive: if `X ≅ Y ⊞ Z` then `dim X = dim Y + dim Z`. -/
theorem finrank_eq_add_of_iso_biprod {X Y Z : FGModuleCat.{u} K} (e : X ≅ Y ⊞ Z) :
    finrank K X = finrank K Y + finrank K Z :=
  (linearEquivProdOfIsoBiprod e).finrank_eq.trans (finrank_prod (R := K) (M := Y) (M' := Z))

/-- Finite-dimensional vector spaces of the same dimension are isomorphic. -/
theorem nonempty_iso_of_finrank_eq {X Y : FGModuleCat.{u} K}
    (h : finrank K X = finrank K Y) : Nonempty (X ≅ Y) :=
  (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h).map LinearEquiv.toFGModuleCatIso

end FG

/-- A vector space that is linearly equivalent to a product `Y × Z` is isomorphic to the
biproduct `Y ⊞ Z` in the category of vector spaces. -/
noncomputable def isoBiprodOfLinearEquivProd {X Y Z : ModuleCat.{u} K} (e : X ≃ₗ[K] Y × Z) :
    X ≅ Y ⊞ Z :=
  e.toModuleIso ≪≫ (ModuleCat.biprodIsoProd Y Z).symm

/-- The space of sequences in `V` is the product of `V` and the space of sequences in `V`:
a sequence is given by its first term and the sequence of the other terms. -/
def sequenceEquivProd (V : Type u) [AddCommGroup V] [Module K V] :
    (ℕ → V) ≃ₗ[K] V × (ℕ → V) where
  toFun f := (f 0, fun n => f (n + 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p n := Nat.casesOn n p.1 p.2
  left_inv f := by
    funext n
    cases n <;> rfl
  right_inv _ := rfl

end VectorSpaces

end KTheory
