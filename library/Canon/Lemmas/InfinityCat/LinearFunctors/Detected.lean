import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Families detected by a functor

Let `p : N ⟶ N(O)` be a family of infinity-categories over a category `O` and `γ : J ⥤ O` a functor.
The family is detected by `γ` at an object `x` if its value at `x` is the limit of its values at the
objects `γ d`, over the arrows from `x` to them.

## Main definition

* `InfinityCat.IsDetectedAt γ p x`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The family `p` is *detected by* `γ` at `x`: restriction of its coCartesian sections from the
objects under `x` to the arrows from `x` to the values of `γ` is an equivalence. -/
def IsDetectedAt {O J : Type u} [Category.{0} O] [Category.{0} J] (γ : J ⥤ O) {N : SSet.{u}}
    (p : N ⟶ nerve O) (x : O) : Prop :=
  IsEquivalence (coCartesianSectionsRestrict p
    (fst (nerve (Under x)) (Δ[0] : SSet.{u}) ≫ nerveMap (Under.forget x))
    (nerveMap (StructuredArrow.toUnder x γ)))

end InfinityCat
