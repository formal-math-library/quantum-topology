/-
Composites of two bounded complexes along an additive bifunctor.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Canon.Bicategory.Preadditive
import Canon.Lemmas.CategoryTheory.Limits.FiniteSupportCoproduct
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Composites of bounded complexes

The composite of two complexes along an additive bifunctor is the total complex
`HomologicalComplex.mapBifunctor`.  For bounded cochain complexes it exists as soon as finite
coproducts do (`FoamCat.hasMapBifunctor_of_isBounded`).  The composition of 1-morphisms of a locally
preadditive bicategory is such a bifunctor (`FoamCat.precomposing_additive`,
`FoamCat.precomposing_obj_additive`).
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

universe v u v' u' v'' u''

namespace FoamCat

section Bounded

variable {C₁ : Type u} [Category.{v} C₁] [Preadditive C₁] {C₂ : Type u'} [Category.{v'} C₂]
  [Preadditive C₂] {D : Type u''} [Category.{v''} D] [Preadditive D] [HasFiniteCoproducts D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [TotalComplexShape (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)]

omit [HasFiniteCoproducts D]
  [TotalComplexShape (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)] in
/-- A value of the bifunctor at a zero object in either variable is a zero object. -/
theorem isZero_obj_obj {X : C₁} {Y : C₂} (h : IsZero X ∨ IsZero Y) : IsZero ((F.obj X).obj Y) := by
  rcases h with h | h
  · exact (F.flip.obj Y).map_isZero h
  · exact (F.obj X).map_isZero h

/-- The composite of two bounded cochain complexes exists. -/
theorem hasMapBifunctor_of_isBounded {K₁ : CochainComplex C₁ ℤ} {K₂ : CochainComplex C₂ ℤ}
    (h₁ : K₁.IsBounded) (h₂ : K₂.IsBounded) :
    HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) := by
  intro n
  refine hasCoproduct_of_isZero_of_finite _
    {p | ¬ IsZero (K₁.X p.1.1) ∧ ¬ IsZero (K₂.X p.1.2)} ?_ ?_
  · exact Set.Finite.preimage Subtype.val_injective.injOn (Set.Finite.prod h₁ h₂)
  · rintro ⟨⟨i, j⟩, hij⟩ h
    by_cases hi : IsZero (K₁.X i)
    · exact isZero_obj_obj F (.inl hi)
    · exact isZero_obj_obj F (.inr (not_not.1 fun hj => h ⟨hi, hj⟩))

omit [HasFiniteCoproducts D] in
/-- The composite of two bounded cochain complexes is bounded. -/
theorem isBounded_mapBifunctor {K₁ : CochainComplex C₁ ℤ} {K₂ : CochainComplex C₂ ℤ}
    (h₁ : K₁.IsBounded) (h₂ : K₂.IsBounded) [HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] :
    (mapBifunctor K₁ K₂ F (ComplexShape.up ℤ)).IsBounded := by
  refine ((Set.Finite.prod h₁ h₂).image fun p : ℤ × ℤ =>
    ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) p).subset
      fun n hn => ?_
  by_contra hn'
  refine hn ((IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun i j h => ?_))
  refine IsZero.eq_of_src (isZero_obj_obj F ?_) _ _
  by_contra h'
  rw [not_or] at h'
  exact hn' ⟨(i, j), h', h⟩

end Bounded

section Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{v, v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [Bicategory.LocallyPreadditive B] (a b c : B)

/-- In a locally preadditive bicategory composition is additive in the first 1-morphism. -/
theorem precomposing_additive : (precomposing a b c).Additive :=
  ⟨fun {_ _ η θ} => by
    ext g
    exact LocallyPreadditive.add_whiskerRight η θ g⟩

/-- In a locally preadditive bicategory composition is additive in the second 1-morphism. -/
theorem precomposing_obj_additive (f : a ⟶ b) : ((precomposing a b c).obj f).Additive :=
  ⟨fun {_ _ η θ} => LocallyPreadditive.whiskerLeft_add f η θ⟩

end Bicategory

end FoamCat
