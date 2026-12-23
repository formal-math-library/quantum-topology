import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremB
import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor

/-!
# Squares of categories with homotopy pullbacks as nerves

A square of functors that commutes gives a functor to a comma category.  If this is a weak
equivalence of nerves, and if the categories of objects over the values of one of the functors are
carried to one another by weak equivalences of nerves, then the nerves form a homotopy pullback.

## Main results

* `HigherCat.isHomotopyPullback_nerveMap_of_comma`
-/

universe v u

open CategoryTheory Simplicial Opposite Limits CostructuredArrow
open FurtherProofs.MultifusionClassification

namespace HigherCat

section

variable {B C : Type u} [Category.{v} B] [Category.{v} C] (F : C ⥤ Cat.{v, u}) (G : B ⥤ C)

/-- Strings of a Grothendieck construction along a functor are a base change. -/
theorem isPullback_nerveMap_pre : IsPullback (nerveMap (Grothendieck.forget (G ⋙ F)))
    (nerveMap (Grothendieck.pre F G)) (nerveMap G) (nerveMap (Grothendieck.forget F)) := by
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun x y e => functor_ext_pre F e.2 e.1, fun z x h => ?_⟩
  obtain ⟨t, ht, ht'⟩ := exists_comp_pre_eq F h.symm
  exact ⟨t ⋙ Grothendieck.pre (G ⋙ F) z, congrArg (· ⋙ z) ht', ht⟩

end

variable {A B C D : Type (max u v)} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} D] {q : D ⥤ A} {r : D ⥤ B} {s : A ⥤ C} {t : B ⥤ C}

/-- The functor to the comma category given by a square of functors with a natural transformation
in it. -/
@[simps]
def toComma (e : r ⋙ t ⟶ q ⋙ s) : D ⥤ Comma t s where
  obj d := ⟨r.obj d, q.obj d, e.app d⟩
  map f := ⟨r.map f, q.map f, e.naturality f⟩

theorem toComma_comp_pre {x : D ⥤ C} (h : r ⋙ t = x) :
    toComma (q := 𝟭 D) (eqToHom h) ⋙ commaToGrothendieckPrecompFunctor t x ⋙
      Grothendieck.pre (functor t) x = r ⋙ toComma (r := 𝟭 B) (q := t) (s := 𝟭 C) (𝟙 t) ⋙
        commaToGrothendieckPrecompFunctor t (𝟭 C) := by
  subst h
  rfl

/-- An object goes to the identity of its value: a weak equivalence to the category of all objects
over values. -/
theorem isWeakEquivalence_nerveMap_toComma_id :
    IsWeakEquivalence (nerveMap (toComma (r := 𝟭 B) (q := t) (s := 𝟭 C) (𝟙 t))) :=
  isWeakEquivalence_nerveMap_of_adjunction (G := Comma.fst t (𝟭 C))
    { unit := 𝟙 _
      counit :=
        { app x := ⟨𝟙 x.left, x.hom, congrArg (· ≫ x.hom) (t.map_id _)⟩
          naturality _ _ f := CommaMorphism.ext
            ((Category.comp_id f.left).trans (Category.id_comp f.left).symm) f.w }
      left_triangle_components _ := CommaMorphism.ext (Category.id_comp _)
        ((Category.comp_id _).trans (t.map_id _))
      right_triangle_components _ := Category.id_comp _ }

/-- **Squares of categories with homotopy pullbacks as nerves.** The nerves of a square of functors
form a homotopy pullback if it is a comma square up to weak equivalence and the objects over the
values of the second functor are carried to one another by weak equivalences. -/
theorem isHomotopyPullback_nerveMap_of_comma
    (ht : ∀ ⦃c c' : C⦄ (f : c ⟶ c'),
      IsWeakEquivalence (nerveMap (CostructuredArrow.map f : CostructuredArrow t c ⥤ _)))
    (w : q ⋙ s = r ⋙ t) {e : r ⋙ t ⟶ q ⋙ s} (he : e = eqToHom w.symm)
    (h : IsWeakEquivalence (nerveMap (toComma e))) :
    IsHomotopyPullback (nerveMap q) (nerveMap r) (nerveMap s) (nerveMap t) := by
  have h₁ := AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp
    (isSharp_nerveMap_forget.{v, v, u} (functor t) ht) (isPullback_nerveMap_pre (functor t) s)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (a := nerveMap q) (b := nerveMap r)
    (f := nerveMap s) (g := nerveMap t)
    (h.comp (isWeakEquivalence_nerveMap_of_isEquivalence
      (grothendieckPrecompFunctorEquivalence t s).inverse)) (isWeakEquivalence_id (nerve A))
    (isWeakEquivalence_nerveMap_toComma_id.comp (isWeakEquivalence_nerveMap_of_isEquivalence
      (grothendieckPrecompFunctorEquivalence t (𝟭 C)).inverse)) (isWeakEquivalence_id (nerve C))
    rfl ?_ rfl rfl (congrArg nerveMap w) h₁.w).2 h₁
  subst he
  exact congrArg nerveMap (toComma_comp_pre w.symm).symm

end HigherCat
