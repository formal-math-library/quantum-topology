/-
Tensor products of Frobenius objects in a symmetric monoidal category.
-/
import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage

/-!
# Tensor products of knowledgeable Frobenius objects

In a symmetric monoidal category the tensor product `X ⊗ Y` of two Frobenius objects, with
Mathlib's monoid and comonoid on it, satisfies the Frobenius equations.  It is symmetric if both
factors are, and the knowledgeable equations for `ι ⊗ ι'` and `ι* ⊗ ι'*` follow from those of the
factors.  The associator, the unitors and the symmetry are homomorphisms of comonoids; for monoids
this is in Mathlib.

## Main statements

In the namespace `FurtherTheorems.OpenClosed`:

* `isComonHom_tensorHom`, `isComonHom_associator`, `isComonHom_leftUnitor`,
  `isComonHom_rightUnitor`, `isComonHom_braiding`: homomorphisms of comonoids.
* `tensorObj_mul_comul`, `tensorObj_mul_comul'`: the Frobenius equations.
* `tensorObj_braiding_mul_counit`: symmetry.
* `tensorObj_knowledge`, `tensorObj_duality`, `tensorObj_cardy`: the knowledgeable equations.
* `isKnowledgeable_tensorUnit`: the unit object.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

universe v u

namespace FurtherTheorems.OpenClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] {X Y Z W : C} [ComonObj X] [ComonObj Y] [ComonObj Z] [ComonObj W]

/-- The tensor product of two homomorphisms of comonoids is one. -/
theorem isComonHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) [IsComonHom f] [IsComonHom g] :
    IsComonHom (f ⊗ₘ g) where
  hom_counit := by
    simp only [Comon.tensorObj_counit, tensorHom_comp_tensorHom_assoc, IsComonHom.hom_counit]
  hom_comul := by
    simp only [Comon.tensorObj_comul, tensorHom_comp_tensorHom_assoc, IsComonHom.hom_comul,
      Category.assoc]
    rw [← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural]

variable (X Y Z)

/-- The associator of three comonoids is a homomorphism. -/
theorem isComonHom_associator : IsComonHom (α_ X Y Z).hom := by
  have h := (α_ (Comon.mk X) (Comon.mk Y) (Comon.mk Z)).hom.isComonHom_hom
  rw [Comon.monoidal_associator_hom_hom] at h
  change IsComonHom (𝟙 (X ⊗ Y) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z)) at h
  rwa [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h

attribute [local instance] ComonObj.instTensorUnit

/-- The left unitor of a comonoid is a homomorphism. -/
theorem isComonHom_leftUnitor : IsComonHom (λ_ X).hom := by
  have h := (λ_ (Comon.mk X)).hom.isComonHom_hom
  rw [Comon.monoidal_leftUnitor_hom_hom] at h
  change IsComonHom (𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom) at h
  rwa [id_whiskerRight, Category.id_comp] at h

/-- The right unitor of a comonoid is a homomorphism. -/
theorem isComonHom_rightUnitor : IsComonHom (ρ_ X).hom := by
  have h := (ρ_ (Comon.mk X)).hom.isComonHom_hom
  rw [Comon.monoidal_rightUnitor_hom_hom] at h
  change IsComonHom (X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom) at h
  rwa [whiskerLeft_id, Category.id_comp] at h

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- For a symmetry the two interchanges of the middle factors agree. -/
theorem tensorδ_eq_tensorμ (W X Y Z : C) : tensorδ W X Y Z = tensorμ W Y X Z := by
  simp only [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding X Y]

/-- For a symmetry the interchange of the middle factors is an involution. -/
@[reassoc]
theorem tensorμ_tensorμ (W X Y Z : C) : tensorμ W X Y Z ≫ tensorμ W Y X Z = 𝟙 _ := by
  rw [← tensorδ_eq_tensorμ W X, tensorμ_tensorδ]

/-- The interchange of the middle factors commutes with the symmetries. -/
@[reassoc]
theorem tensorμ_braiding (X X' Y Y' : C) :
    tensorμ X X' Y Y' ≫ (β_ (X ⊗ Y) (X' ⊗ Y')).hom =
      ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) ≫ tensorμ X' X Y' Y := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y X', tensorHom_def]

/-- The symmetry of two tensor products, before the interchange of the middle factors. -/
@[reassoc]
theorem braiding_tensorμ (X X' Y Y' : C) :
    (β_ (X ⊗ Y) (X' ⊗ Y')).hom ≫ tensorμ X' Y' X Y =
      tensorμ X Y X' Y' ≫ ((β_ X X').hom ⊗ₘ (β_ Y Y').hom) := by
  rw [← Category.id_comp (β_ (X ⊗ Y) (X' ⊗ Y')).hom, ← tensorμ_tensorμ, Category.assoc,
    Category.assoc, tensorμ_braiding_assoc, tensorμ_tensorμ, Category.comp_id]

variable (X Y : C)

/-- The symmetry of two comonoids is a homomorphism. -/
theorem isComonHom_braiding [ComonObj X] [ComonObj Y] : IsComonHom (β_ X Y).hom where
  hom_counit := by
    simp only [Comon.tensorObj_counit]
    rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left]
    monoidal
  hom_comul := by
    simp only [Comon.tensorObj_comul, Category.assoc]
    rw [← BraidedCategory.braiding_naturality_assoc, braiding_tensorμ]

variable [FrobeniusObj X] [FrobeniusObj Y]

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map in
/-- The two Frobenius equations of the tensor product of two Frobenius objects. -/
theorem tensorObj_mul_comul_and :
    μ[X ⊗ Y] ≫ Δ[X ⊗ Y] = Δ[X ⊗ Y] ▷ (X ⊗ Y) ≫ (α_ _ _ _).hom ≫ (X ⊗ Y) ◁ μ[X ⊗ Y] ∧
    μ[X ⊗ Y] ≫ Δ[X ⊗ Y] = (X ⊗ Y) ◁ Δ[X ⊗ Y] ≫ (α_ _ _ _).inv ≫ μ[X ⊗ Y] ▷ (X ⊗ Y) := by
  let _ : FrobeniusObj ((X, Y) : C × C) :=
    { one := (η[X], η[Y])
      mul := (μ[X], μ[Y])
      one_mul := Prod.ext (MonObj.one_mul X) (MonObj.one_mul Y)
      mul_one := Prod.ext (MonObj.mul_one X) (MonObj.mul_one Y)
      mul_assoc := Prod.ext (MonObj.mul_assoc X) (MonObj.mul_assoc Y)
      counit := (ε[X], ε[Y])
      comul := (Δ[X], Δ[Y])
      counit_comul := Prod.ext (ComonObj.counit_comul X) (ComonObj.counit_comul Y)
      comul_counit := Prod.ext (ComonObj.comul_counit X) (ComonObj.comul_counit Y)
      comul_assoc := Prod.ext (ComonObj.comul_assoc X) (ComonObj.comul_assoc Y)
      mul_comul := Prod.ext (FrobeniusObj.mul_comul X) (FrobeniusObj.mul_comul Y)
      mul_comul' := Prod.ext (FrobeniusObj.mul_comul' X) (FrobeniusObj.mul_comul' Y) }
  have h : Δ[X ⊗ Y] = Δ[(tensor C).obj (X, Y)] := by
    rw [Comon.tensorObj_comul, Functor.obj.Δ_def, ← tensorδ_eq_tensorμ]
    rfl
  rw [h]
  exact ⟨FrobeniusObj.mul_comul ((tensor C).obj (X, Y)),
    FrobeniusObj.mul_comul' ((tensor C).obj (X, Y))⟩

/-- The first Frobenius equation of the tensor product of two Frobenius objects. -/
theorem tensorObj_mul_comul :
    μ[X ⊗ Y] ≫ Δ[X ⊗ Y] = Δ[X ⊗ Y] ▷ (X ⊗ Y) ≫ (α_ _ _ _).hom ≫ (X ⊗ Y) ◁ μ[X ⊗ Y] :=
  (tensorObj_mul_comul_and X Y).1

/-- The second Frobenius equation of the tensor product of two Frobenius objects. -/
theorem tensorObj_mul_comul' :
    μ[X ⊗ Y] ≫ Δ[X ⊗ Y] = (X ⊗ Y) ◁ Δ[X ⊗ Y] ≫ (α_ _ _ _).inv ≫ μ[X ⊗ Y] ▷ (X ⊗ Y) :=
  (tensorObj_mul_comul_and X Y).2

/-- The tensor product of two symmetric Frobenius objects is symmetric. -/
theorem tensorObj_braiding_mul_counit [IsSymmetricFrobeniusObj X] [IsSymmetricFrobeniusObj Y] :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ μ[X ⊗ Y] ≫ ε[X ⊗ Y] = μ[X ⊗ Y] ≫ ε[X ⊗ Y] := by
  simp only [tensorObj.mul_def, Comon.tensorObj_counit, Category.assoc, braiding_tensorμ_assoc,
    tensorHom_comp_tensorHom_assoc, IsSymmetricFrobeniusObj.braiding_mul_counit]

variable {A B A' B' : C} [FrobeniusObj A] [FrobeniusObj B] [FrobeniusObj A'] [FrobeniusObj B']
  (f : B ⟶ A) (fStar : A ⟶ B) [IsKnowledgeable A B f fStar] (g : B' ⟶ A') (gStar : A' ⟶ B')
  [IsKnowledgeable A' B' g gStar]

include fStar gStar in
/-- Centrality of `ι ⊗ ι'`. -/
theorem tensorObj_knowledge :
    (f ⊗ₘ g) ▷ (A ⊗ A') ≫ μ[A ⊗ A'] =
      (f ⊗ₘ g) ▷ (A ⊗ A') ≫ (β_ (A ⊗ A') (A ⊗ A')).hom ≫ μ[A ⊗ A'] := by
  simp only [tensorObj.mul_def, braiding_tensorμ_assoc, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, IsKnowledgeable.knowledge (ιStar := fStar),
    IsKnowledgeable.knowledge (ιStar := gStar)]

/-- `ι* ⊗ ι'*` is adjoint to `ι ⊗ ι'`. -/
theorem tensorObj_duality :
    (B ⊗ B') ◁ (fStar ⊗ₘ gStar) ≫ μ[B ⊗ B'] ≫ ε[B ⊗ B'] =
      (f ⊗ₘ g) ▷ (A ⊗ A') ≫ μ[A ⊗ A'] ≫ ε[A ⊗ A'] := by
  simp only [tensorObj.mul_def, Comon.tensorObj_counit, Category.assoc,
    tensorμ_natural_left_assoc, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom_assoc,
    IsKnowledgeable.duality (ι := f), IsKnowledgeable.duality (ι := g)]

/-- The Cardy condition of `ι ⊗ ι'` and `ι* ⊗ ι'*`. -/
theorem tensorObj_cardy :
    Δ[A ⊗ A'] ≫ (β_ (A ⊗ A') (A ⊗ A')).hom ≫ μ[A ⊗ A'] = (fStar ⊗ₘ gStar) ≫ (f ⊗ₘ g) := by
  simp only [tensorObj.mul_def, Comon.tensorObj_comul, Category.assoc, tensorμ_braiding_assoc,
    tensorμ_tensorμ_assoc, tensorHom_comp_tensorHom,
    IsKnowledgeable.cardy (ι := f) (ιStar := fStar),
    IsKnowledgeable.cardy (ι := g) (ιStar := gStar)]

section Unit

attribute [local instance] FrobeniusObj.instTensorUnit

variable (C)

/-- The unit object is a symmetric Frobenius object. -/
theorem isSymmetricFrobeniusObj_tensorUnit : IsSymmetricFrobeniusObj (𝟙_ C) where
  braiding_mul_counit := by
    rw [← Category.assoc, IsCommMonObj.mul_comm]

/-- The unit object with two identities is a knowledgeable Frobenius object. -/
theorem isKnowledgeable_tensorUnit : IsKnowledgeable (𝟙_ C) (𝟙_ C) (𝟙 _) (𝟙 _) where
  toIsMonHom := inferInstance
  knowledge := by rw [IsCommMonObj.mul_comm]
  duality := by rw [whiskerLeft_id, id_whiskerRight]
  cardy := by
    rw [IsCommMonObj.mul_comm]
    simp

end Unit

end Symmetric

end FurtherTheorems.OpenClosed
