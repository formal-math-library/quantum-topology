import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Mathlib.CategoryTheory.Elements

/-!
# The disjoint union of a diagram of simplicial sets over the elements of a functor

Let `T` be a functor from a category to sets, and `Q` a functor from the elements of `T` to
simplicial sets. The disjoint unions of the `Q ⟨m, a⟩` over the elements `a` of `T m` form a
functor on the category, and natural maps from `Q` to the restriction of a functor `A` are natural
maps from these disjoint unions to `A`.

## Main definitions

* `FurtherProofs.RelativeLoops.total Q`: the disjoint unions.
* `FurtherProofs.RelativeLoops.total.desc φ`: the map out of them.
* `FurtherProofs.RelativeLoops.total.mark Q`: the map to the discrete set of summands.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.RelativeLoops

open HigherCat

variable {J : Type*} [Category J] {T : J ⥤ Type u}

/-- The map of disjoint unions over a morphism `f`. -/
def totalMap (Q : T.Elements ⥤ SSet.{u}) {m m' : J} (f : m ⟶ m') :
    sigmaSSet (fun a : T.obj m => Q.obj ⟨m, a⟩) ⟶ sigmaSSet (fun a : T.obj m' => Q.obj ⟨m', a⟩) :=
  sigmaDesc fun a : T.obj m => Q.map (CategoryOfElements.homMk ⟨m, a⟩ ⟨m', T.map f a⟩ f rfl) ≫
    sigmaInj (fun a : T.obj m' => Q.obj ⟨m', a⟩) (T.map f a)

/-- The map of disjoint unions sends the summand of `a` to that of the image of `a`. -/
theorem totalMap_app (Q : T.Elements ⥤ SSet.{u}) {m m' : J} (f : m ⟶ m') {a : T.obj m}
    {b : T.obj m'} (h : T.map f a = b) (n : SimplexCategoryᵒᵖ) (x : (Q.obj ⟨m, a⟩).obj n) :
    (totalMap Q f).app n ⟨a, x⟩ =
      ⟨b, (Q.map (CategoryOfElements.homMk ⟨m, a⟩ ⟨m', b⟩ f h)).app n x⟩ := by
  subst h
  rfl

/-- The disjoint unions of the values of `Q` over the elements of the values of `T`. -/
def total (Q : T.Elements ⥤ SSet.{u}) : J ⥤ SSet.{u} where
  obj m := sigmaSSet fun a : T.obj m => Q.obj ⟨m, a⟩
  map f := totalMap Q f
  map_id m := by
    ext n ⟨a, x⟩
    exact (totalMap_app Q (𝟙 m) (T.map_id_apply m a) n x).trans (congrArg (Sigma.mk a)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id ⟨m, a⟩) n) x))
  map_comp {m m' m''} f g := by
    ext n ⟨a, x⟩
    exact (totalMap_app Q (f ≫ g) (T.map_comp_apply f g a) n x).trans (congrArg (Sigma.mk _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_comp
        (CategoryOfElements.homMk ⟨m, a⟩ ⟨m', T.map f a⟩ f rfl)
        (CategoryOfElements.homMk ⟨m', T.map f a⟩ ⟨m'', T.map g (T.map f a)⟩ g rfl)) n) x))

/-- The map from the disjoint unions given by a natural map. -/
def total.desc {Q : T.Elements ⥤ SSet.{u}} {A : J ⥤ SSet.{u}}
    (φ : Q ⟶ CategoryOfElements.π T ⋙ A) : total Q ⟶ A where
  app m := sigmaDesc fun a => φ.app ⟨m, a⟩
  naturality m m' f := by
    ext n ⟨a, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
      (CategoryOfElements.homMk (F := T) ⟨m, a⟩ ⟨m', T.map f a⟩ f rfl)) n) x

/-- The map that sends a simplex of the disjoint union to its summand. -/
def total.mark (Q : T.Elements ⥤ SSet.{u}) : total Q ⟶ T ⋙ discrete where
  app _ := { app := fun _ => ↾fun x => x.1 }

end FurtherProofs.RelativeLoops
