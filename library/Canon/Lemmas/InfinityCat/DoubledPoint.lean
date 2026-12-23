import Canon.InfinityCat.NDelta
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Two isomorphic objects over the simplex category

The product of the opposite of the simplex category with two isomorphic objects, over the first
factor.  Every map of the two objects gives a functor over the base, and any two of these are
adjoint over the base.

## Main definitions

* `InfinityCat.DoubledPoint.functor f`, `InfinityCat.DoubledPoint.adjunction f g`.
-/

open CategoryTheory Opposite

namespace InfinityCat.DoubledPoint

/-- Two isomorphic objects over each object of the base. -/
abbrev Obj : Type := Codiscrete Bool × (DeltaN.{0} 1)ᵒᵖ

/-- The projection to the base. -/
abbrev proj : Obj ⥤ (DeltaN.{0} 1)ᵒᵖ := CategoryTheory.Prod.snd _ _

/-- The functor over the base of a map of the two objects. -/
def functor (f : Bool → Bool) : Obj ⥤ Obj :=
  (Codiscrete.functor fun x : Obj => f x.1.as).prod' proj

/-- The transformation over the base between two functors. -/
def transformation (F G : Obj ⥤ Obj) (hF : F ⋙ proj = proj)
    (hG : G ⋙ proj = proj) : F ⟶ G where
  app x := (⟨⟩, eqToHom ((Functor.congr_obj hF x).trans (Functor.congr_obj hG x).symm))
  naturality x y φ := by
    refine Prod.ext rfl ?_
    have e₁ := Functor.congr_hom hF φ
    have e₂ := Functor.congr_hom hG φ
    simp only [Functor.comp_map, CategoryTheory.Prod.snd_map] at e₁ e₂
    simp [e₁, e₂]

/-- Any two maps of two isomorphic objects are adjoint over the base. -/
def adjunction (f g : Bool → Bool) : functor f ⊣ functor g where
  unit := transformation (𝟭 _) (functor f ⋙ functor g) rfl rfl
  counit := transformation (functor g ⋙ functor f) (𝟭 _) rfl rfl
  left_triangle_components x := Prod.ext rfl (Category.id_comp (𝟙 x.2))
  right_triangle_components x := Prod.ext rfl (Category.id_comp (𝟙 x.2))

end InfinityCat.DoubledPoint
