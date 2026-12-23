/-
Composites, invertible arrows and commuting squares of the nerve of a category, as a
simplicial space with discrete levels.
-/
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.TensorCat.TC.Presentation

/-!
# Arrows of the nerve of a category: composites, inverses, squares

The nerve of a category `C`, viewed as a 1-uple simplicial space with discrete levels, has
the objects of `C` as objects and the morphisms of `C` as arrows. This file reads the
relations between arrows that presentations use in terms of `C`, for arrows between
arbitrary objects of the nerve.

* `HigherCat.discreteSpace.homOf f`: the morphism of `C` given by an arrow `f` of the nerve.
* `HigherCat.discreteSpace.isCompositeArrow_iff`: an arrow is a composite of two arrows
  exactly when its morphism is the composite of their morphisms.
* `HigherCat.discreteSpace.exists_homOf_eq`: every morphism is the morphism of an arrow.
* `HigherCat.discreteSpace.isInvertibleArrow_iff`: an arrow is invertible exactly when its
  morphism is an isomorphism.
* `HigherCat.discreteSpace.isCommutingSquare_iff`: a square of arrows commutes exactly when
  the square of their morphisms does.
* `HigherCat.discreteSpace.le_of_homSpace_nerve`: an arrow of the nerve of a partial order
  goes from a smaller element to a larger one.
-/

universe v u

namespace HigherCat

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

namespace discreteSpace

variable {C : Type u} [Category.{v} C]

/-- The morphism of `C` given by an arrow of the nerve of `C` between two of its objects. -/
noncomputable def homOf {x y : (discreteSpace.obj (nerve C)).Obj}
    (f : ((discreteSpace.obj (nerve C)).homSpace x y).Obj) : nerveEquiv x ⟶ nerveEquiv y :=
  nerve.homEquiv (homObjEquiv (nerve C) x y f)

/-- The arrow of the nerve given by a morphism `f` of `C` has `f` as its morphism. -/
theorem homOf_nerveHomEquiv_symm {x y : C} (f : x ⟶ y) :
    homOf ((nerveHomEquiv x y).symm f) = f :=
  (nerveHomEquiv x y).apply_symm_apply f

/-- The identity arrow of an object of the nerve has the identity as its morphism. -/
theorem homOf_idHom (x : (discreteSpace.obj (nerve C)).Obj) :
    homOf ((discreteSpace.obj (nerve C)).idHom x) = 𝟙 (nerveEquiv x) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  exact nerveHomEquiv_idHom x

/-- In the nerve of a category an arrow `h` is a composite of the arrows `f` and `g` exactly
when its morphism is the composite of the morphisms of `f` and `g`. -/
theorem isCompositeArrow_iff {x y z : (discreteSpace.obj (nerve C)).Obj}
    (f : ((discreteSpace.obj (nerve C)).homSpace x y).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace y z).Obj)
    (h : ((discreteSpace.obj (nerve C)).homSpace x z).Obj) :
    IsCompositeArrow (discreteSpace.obj (nerve C)) f g h ↔ homOf f ≫ homOf g = homOf h := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  exact nerve_exists_comp_iff f g h

/-- Every morphism between the objects of two objects of the nerve is the morphism of an
arrow. -/
theorem exists_homOf_eq {x y : (discreteSpace.obj (nerve C)).Obj}
    (φ : nerveEquiv x ⟶ nerveEquiv y) :
    ∃ f : ((discreteSpace.obj (nerve C)).homSpace x y).Obj, homOf f = φ :=
  ⟨(homObjEquiv (nerve C) x y).symm (nerve.homEquiv.symm φ), by simp [homOf]⟩

/-- In the nerve of a category an arrow is invertible exactly when its morphism is an
isomorphism. -/
theorem isInvertibleArrow_iff {x y : (discreteSpace.obj (nerve C)).Obj}
    (f : ((discreteSpace.obj (nerve C)).homSpace x y).Obj) :
    IsInvertibleArrow (discreteSpace.obj (nerve C)) f ↔ IsIso (homOf f) := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    have e₁ := (isCompositeArrow_iff f g _).1 h₁
    have e₂ := (isCompositeArrow_iff g f _).1 h₂
    rw [homOf_idHom] at e₁ e₂
    exact ⟨homOf g, e₁, e₂⟩
  · intro hf
    obtain ⟨g, hg⟩ := exists_homOf_eq (inv (homOf f))
    refine ⟨g, (isCompositeArrow_iff _ _ _).2 ?_, (isCompositeArrow_iff _ _ _).2 ?_⟩
    · rw [hg, homOf_idHom, IsIso.hom_inv_id]
    · rw [hg, homOf_idHom, IsIso.inv_hom_id]

/-- In the nerve of a category a square of arrows commutes exactly when the square of their
morphisms commutes. -/
theorem isCommutingSquare_iff {a b c d : (discreteSpace.obj (nerve C)).Obj}
    (f : ((discreteSpace.obj (nerve C)).homSpace a b).Obj)
    (g : ((discreteSpace.obj (nerve C)).homSpace b d).Obj)
    (f' : ((discreteSpace.obj (nerve C)).homSpace a c).Obj)
    (g' : ((discreteSpace.obj (nerve C)).homSpace c d).Obj) :
    IsCommutingSquare (discreteSpace.obj (nerve C)) f g f' g' ↔
      homOf f ≫ homOf g = homOf f' ≫ homOf g' := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    exact ((isCompositeArrow_iff _ _ _).1 h₁).trans ((isCompositeArrow_iff _ _ _).1 h₂).symm
  · intro e
    obtain ⟨h, hh⟩ := exists_homOf_eq (homOf f ≫ homOf g)
    exact ⟨h, (isCompositeArrow_iff _ _ _).2 hh.symm,
      (isCompositeArrow_iff _ _ _).2 (e.symm.trans hh.symm)⟩

/-- The identity map of the nerve does not change the morphism of an arrow. -/
theorem homOf_objMap_homSpaceMap_id {x y : (discreteSpace.obj (nerve C)).Obj}
    (f : ((discreteSpace.obj (nerve C)).homSpace x y).Obj) :
    homOf (objMap (homSpaceMap (𝟙 (discreteSpace.obj (nerve C))) x y) f) = homOf f :=
  congrArg (fun φ => homOf (objMap φ f)) (homSpaceMap_id (X := discreteSpace.obj (nerve C)) x y)

/-- An arrow of the nerve of a partial order goes from a smaller element to a larger one. -/
theorem le_of_homSpace_nerve {P : Type u} [PartialOrder P]
    {x y : (discreteSpace.obj (nerve P)).Obj}
    (f : ((discreteSpace.obj (nerve P)).homSpace x y).Obj) : nerveEquiv x ≤ nerveEquiv y :=
  leOfHom (homOf f)

end discreteSpace

end HigherCat
