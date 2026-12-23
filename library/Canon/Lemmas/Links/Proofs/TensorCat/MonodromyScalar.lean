import Canon.Lemmas.FurtherTheory.SpinRefinable.Subgroup
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar

/-!
# The double braiding of an invertible object with a simple object

The double braiding of an invertible object `g` with a simple object `X` is a scalar.
`TensorCat.monodromyScalar k g X` is this scalar for the objects, and
`FurtherTheory.braidingCoefficient k b u` for the isomorphism class `b` of simple objects and the
element `u` of the group of invertible objects. The two agree in every linear braided category.

## Main results

* `Published.Links.MonodromyScalar.monodromyScalar_eq`: the scalar of two objects is the coefficient
  of their classes.
* `Published.Links.MonodromyScalar.exists_invertibleClass_iff`: the objects in the classes `u` are
  the invertible objects.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory

universe w v u

namespace Published.Links.MonodromyScalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object lies in an element of the group of invertible objects exactly when it is
invertible. -/
theorem exists_invertibleClass_iff (g : C) :
    (∃ u : InvertibleClasses C, toSkeleton g = (u : Skeleton C)) ↔ IsInvertible g :=
  ⟨fun ⟨_, h⟩ => isInvertible_of_toSkeleton_eq h, fun h =>
    have hu := (isUnit_toSkeleton_iff g).2 ((exists_exactPairing_isIso_iff g).1 h)
    ⟨hu.unit, hu.unit_spec.symm⟩⟩

variable [Preadditive C] [Linear k C] [BraidedCategory C]

/-- The monodromy scalar is the scalar of the double braiding, unless `g ⊗ X` is zero. -/
theorem monodromyScalar_eq_endScalar {g X : C} (h : 𝟙 (g ⊗ X) ≠ 0) :
    monodromyScalar k g X = endScalar k ((β_ g X).hom ≫ (β_ X g).hom) := by
  by_cases hc : ∃ c : k, (β_ g X).hom ≫ (β_ X g).hom = c • 𝟙 (g ⊗ X)
  · rw [monodromyScalar, dif_pos hc]
    exact (endScalar_smul_id k h _).symm.trans (congrArg _ hc.choose_spec.symm)
  · rw [monodromyScalar, dif_neg hc, endScalar,
      dif_neg fun h' => hc (h'.exists.imp fun _ => Eq.symm)]

/-- **Monodromy scalars are braiding coefficients.** For a simple object `X` and an invertible
object `g` of a linear braided category, the scalar `TensorCat.monodromyScalar` of `g` and `X` is
the coefficient `FurtherTheory.braidingCoefficient` of the class of `X` with the class `u` of
`g`. -/
theorem monodromyScalar_eq (X : C) [Simple X] {g : C} {u : InvertibleClasses C}
    (hg : toSkeleton g = (u : Skeleton C)) :
    monodromyScalar k g X = braidingCoefficient k (SimpleClass.mk X) u := by
  have := simple_tensor (isInvertible_of_toSkeleton_eq hg) X
  obtain ⟨e⟩ := nonempty_iso_of_toSkeleton_eq
    (hg.trans (toSkeleton_fromSkeleton_obj (u : Skeleton C)).symm)
  obtain ⟨f⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [monodromyScalar_eq_endScalar k (id_nonzero _), braidingCoefficient]
  exact endScalar_eq_of_forall_iff k fun a =>
    ⟨fun h => (doubleBraiding_of_iso e f.symm h.symm).symm,
      fun h => (doubleBraiding_of_iso e.symm f h.symm).symm⟩

end Published.Links.MonodromyScalar
