/-
Nilpotent tensor categories: independence of choices, equivalences, gradings and subcategories.
-/
import Canon.Lemmas.Supplements.NilpotentTensor.Terms
import Canon.Lemmas.Links2.TensorCat.NonzeroTensor
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSums
import Canon.Lemmas.FurtherNotions.UpperCentral.SerreSubcategory
import Canon.Lemmas.FurtherNotions.UpperCentral.Subcategory
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.GradingSerreClass
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Nilpotent

/-!
# Nilpotent tensor categories

A tensor category is nilpotent when the unit object is the only simple object of some term of its
upper central series. The series is formed with a structure of an abelian category and with duals,
but the condition does not depend on them, and it is invariant under tensor equivalence.

* `TensorCat.isNilpotent_iff_exists_forall_simple`, `TensorCat.IsNilpotent.of_isTensorEquivalent`
* `TensorCat.isNilpotent_iff_isUpperCentralNilpotent`: a tensor category is nilpotent exactly when
  the objects of some term are the direct sums of copies of the unit object.
* `TensorCat.IsNilpotent.vec`: the finite-dimensional vector spaces are nilpotent.
* `TensorCat.IsNilpotent.fullSubcategory`: so are the tensor Serre subcategories of a nilpotent
  tensor category.
* `TensorCat.IsNilpotent.of_grading`: a graded tensor category is nilpotent if its component of
  degree `1` is.
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory MonoidalCategory TensorCat

universe x w v u

variable {G : Type x} [Group G]

/-- The component of degree `1` of a grading of an abelian monoidal category with duals is a tensor
Serre subcategory. -/
theorem isSerreTensorSubcategory_component_one {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C] (γ : Grading G C) :
    (γ.component 1).IsSerreTensorSubcategory :=
  have := γ.monoidalPreadditive
  ⟨γ.isSerreClass_component 1, inferInstance, fun _ hX => ⟨γ.rightDual_mem hX, γ.leftDual_mem hX⟩⟩

/-- The component of degree `1` of a grading of a tensor category is a tensor category. -/
theorem isTensor_component_one (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsTensor k C] (γ : Grading G C) :
    IsTensor k (γ.component 1).FullSubcategory :=
  let _ := IsLocallyFinite.toAbelian k C
  let _ := IsMultitensor.rigidCategory k C
  isTensor_fullSubcategory (γ.component 1) k (isSerreTensorSubcategory_component_one γ)

end FurtherNotions.UpperCentral

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherNotions.UpperCentral

universe x w v v' u u'

/-- The upper central series of a tensor category, formed with given structures of an abelian
category and of duals, reaches the category of the direct sums of copies of the unit object exactly
when the unit object is the only simple object of some term of the Serre series. -/
theorem isUpperCentralNilpotent_iff_exists_forall_simple (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    [RightRigidCategory C] [LeftRigidCategory C] : IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → adjointSeries C n X → Nonempty (X ≅ 𝟙_ C) :=
  have := Published2.simple_unit_of_isTensor k C
  Supplements.NilpotentSeries.isUpperCentralNilpotent_iff_forall_simple_adjointSeries
    (IsLocallyFinite.hasFiniteLength (k := k))

/-- A tensor category is nilpotent exactly when the unit object is the only simple object of some
term of its Serre series, formed with any structures of an abelian category and of duals. -/
theorem isNilpotent_iff_exists_forall_simple (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [a : Abelian C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    [r : RightRigidCategory C] [l : LeftRigidCategory C] :
    IsNilpotent k C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → adjointSeries C n X → Nonempty (X ≅ 𝟙_ C) := by
  refine ⟨?_, fun h => ⟨inferInstance, inferInstance, {}, rfl,
    (isUpperCentralNilpotent_iff_exists_forall_simple k).2 h⟩⟩
  have key (p : Preadditive C) [Linear k C] [IsTensor k C] (a' : Abelian C) (r' : RigidCategory C)
      (ha : a'.toPreadditive = p)
      (h : @IsUpperCentralNilpotent C _ a' _ r'.toRightRigidCategory r'.toLeftRigidCategory) :
      ∃ n : ℕ, ∀ X : C, Simple X → @adjointSeries C _ a' _ r'.toRightRigidCategory
        r'.toLeftRigidCategory n X → Nonempty (X ≅ 𝟙_ C) := by
    subst ha
    exact (@isUpperCentralNilpotent_iff_exists_forall_simple k _ C _ a' _ _ _
      r'.toRightRigidCategory r'.toLeftRigidCategory).1 h
  rintro ⟨_, a', r', ha, h⟩
  obtain ⟨n, h⟩ := key _ a' r' ha h
  exact ⟨n, @nonempty_iso_unit_of_isEquivalence C _ a' _ r'.toRightRigidCategory
    r'.toLeftRigidCategory C _ a _ r l (𝟭 C) _ _ n (by rwa [ha])⟩

/-- A tensor category is nilpotent exactly when its upper central series, formed with any structures
of an abelian category and of duals, reaches the category of the direct sums of copies of the unit
object. -/
theorem isNilpotent_iff_isUpperCentralNilpotent (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [IsTensor k C]
    [RigidCategory C] : IsNilpotent k C ↔ IsUpperCentralNilpotent C :=
  (isNilpotent_iff_exists_forall_simple k C).trans
    (isUpperCentralNilpotent_iff_exists_forall_simple k).symm

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

variable (k) in
/-- Nilpotency is invariant under tensor equivalence, also between categories in different
universes. -/
theorem IsNilpotent.of_isTensorEquivalent (h : IsNilpotent k C) (e : IsTensorEquivalent k C D) :
    IsNilpotent k D := by
  obtain ⟨_, _, _, rfl, h⟩ := h
  obtain ⟨n, h⟩ := (isUpperCentralNilpotent_iff_exists_forall_simple k).1 h
  have := e.isTensor
  let _ := IsLocallyFinite.toAbelian k D
  let _ := IsMultitensor.rigidCategory k D
  obtain ⟨F, _, _, _⟩ := e
  exact (isNilpotent_iff_exists_forall_simple k D).2 ⟨n, nonempty_iso_unit_of_isEquivalence F h⟩

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- A category that is tensor equivalent to the finite-dimensional vector spaces is nilpotent: each
of its objects is a direct sum of copies of the unit object. -/
theorem IsNilpotent.vec (h : IsTensorEquivalent k C (FGModuleCat.{w} k)) : IsNilpotent k C :=
  have := fgModuleCat_isFusion (k := k)
  let _ := IsMultitensor.rigidCategory k (FGModuleCat.{w} k)
  ((isNilpotent_iff_isUpperCentralNilpotent k (FGModuleCat.{w} k)).2 ⟨0, fun V =>
    ⟨fun _ => ⟨_, ⟨biproduct.uniqueUpToIso _ (fgModuleCatBasisBiconeIsBilimit V)⟩⟩,
      fun _ => trivial⟩⟩).of_isTensorEquivalent k h.symm

/-- A tensor Serre subcategory of a nilpotent tensor category is nilpotent. -/
theorem IsNilpotent.fullSubcategory {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C] (h : IsNilpotent k C)
    (P : ObjectProperty C) [P.IsMonoidal] (hP : P.IsSerreTensorSubcategory) :
    IsNilpotent k P.FullSubcategory := by
  have := h.1
  have := hP.1
  have := isClosedUnderFiniteProducts P
  have := preservesFiniteLimits_ι P
  have := preservesFiniteColimits_ι P
  have := isTensor_fullSubcategory P k hP
  let _ := IsMultitensor.rigidCategory k P.FullSubcategory
  obtain ⟨n, hn⟩ := (isNilpotent_iff_exists_forall_simple k C).1 h
  exact (isNilpotent_iff_exists_forall_simple k _).2
    ⟨n, nonempty_iso_unit_of_fullyFaithful P.ι (by rwa [essImage_ι]) hn⟩

/-- A tensor category with a grading whose component of degree `1` is tensor equivalent to a
nilpotent category is nilpotent: a simple object `X` is homogeneous, so `X ⊗ Xᘁ` has degree `1`. -/
theorem IsNilpotent.of_grading [IsTensor k C] {G : Type x} [Group G] (γ : Grading G C)
    (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory) (h : IsNilpotent k D) :
    IsNilpotent k C := by
  let _ := IsLocallyFinite.toAbelian k C
  let _ := IsMultitensor.rigidCategory k C
  have := γ.monoidalPreadditive
  have := γ.isSerreClass_component 1
  have := isClosedUnderFiniteProducts (γ.component 1)
  have := preservesFiniteLimits_ι (γ.component 1)
  have := preservesFiniteColimits_ι (γ.component 1)
  have := isTensor_component_one k γ
  let _ := IsMultitensor.rigidCategory k (γ.component 1).FullSubcategory
  have hι := essImage_ι (γ.component 1)
  obtain ⟨n, hn⟩ :=
    (isNilpotent_iff_exists_forall_simple k _).1 (h.of_isTensorEquivalent k hD)
  refine (isNilpotent_iff_exists_forall_simple k C).2 ⟨n + 1,
    nonempty_iso_unit_of_tensor_dual_mem (γ.component 1).ι (by rwa [hι]) (fun X hX => ?_) hn⟩
  obtain ⟨g, hg⟩ := γ.exists_component_of_simple X
  have h1 := γ.tensor_mem hg (γ.of_exactPairing_right X Xᘁ hg)
  rw [mul_inv_cancel] at h1
  rwa [hι]

end TensorCat
