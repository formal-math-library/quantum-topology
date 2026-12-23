import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Differences of simplices over a base

A map of simplicial sets with a zero section and natural differences of simplices with the same
image: what the structure of a group over the base is used for here.  Differences of maps into it
are formed simplexwise.

## Main definitions

* `SSet.SubtractionOver π`: the zero section and the differences.
* `SSet.SubtractionOver.subHom`: the difference of two maps over the base.
-/

universe u

open CategoryTheory

namespace SSet

/-- A zero section of `π` and natural differences of simplices with the same image, subject to
the laws of the difference in an abelian group. -/
structure SubtractionOver {U X : SSet.{u}} (π : U ⟶ X) where
  /-- The zero section. -/
  zero : X ⟶ U
  /-- The difference of two simplices with the same image. -/
  sub {n : SimplexCategoryᵒᵖ} (x y : U.obj n) : π.app n x = π.app n y → U.obj n
  zero_comp : zero ≫ π = 𝟙 X
  sub_over {n : SimplexCategoryᵒᵖ} (x y : U.obj n) (h : π.app n x = π.app n y) :
    π.app n (sub x y h) = π.app n x
  map_sub {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x y : U.obj n) (h : π.app n x = π.app n y)
      (h' : π.app m (U.map f x) = π.app m (U.map f y)) :
    U.map f (sub x y h) = sub (U.map f x) (U.map f y) h'
  sub_self {n : SimplexCategoryᵒᵖ} (x : U.obj n) : sub x x rfl = zero.app n (π.app n x)
  sub_zero {n : SimplexCategoryᵒᵖ} (x : U.obj n)
      (h : π.app n x = π.app n (zero.app n (π.app n x))) :
    sub x (zero.app n (π.app n x)) h = x
  sub_sub_cancel {n : SimplexCategoryᵒᵖ} (x y : U.obj n) (h : π.app n x = π.app n y)
      (h' : π.app n (zero.app n (π.app n y)) = π.app n y)
      (h'' : π.app n (sub x y h) = π.app n (sub (zero.app n (π.app n y)) y h')) :
    sub (sub x y h) (sub (zero.app n (π.app n y)) y h') h'' = x

namespace SubtractionOver

variable {U X A B : SSet.{u}} {π : U ⟶ X} (G : SubtractionOver π)

/-- Maps with the same composite with `π` have simplexwise the same image. -/
theorem app_eq {f g : A ⟶ U} (h : f ≫ π = g ≫ π) {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    π.app n (f.app n x) = π.app n (g.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

/-- The difference of two maps over the base. -/
def subHom (f g : A ⟶ U) (h : f ≫ π = g ≫ π) : A ⟶ U where
  app n := ↾fun x ↦ G.sub (f.app n x) (g.app n x) (app_eq h x)
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h' : π.app m (U.map φ (f.app n x)) = π.app m (U.map φ (g.app n x)) := by
      rw [← NatTrans.naturality_apply f φ x, ← NatTrans.naturality_apply g φ x]
      exact app_eq h _
    refine Eq.trans ?_ (G.map_sub φ _ _ (app_eq h x) h').symm
    show G.sub (f.app m (A.map φ x)) (g.app m (A.map φ x)) (app_eq h _) = _
    simp only [NatTrans.naturality_apply]

/-- A difference lies over the common image. -/
@[simp]
theorem subHom_comp (f g : A ⟶ U) (h : f ≫ π = g ≫ π) : G.subHom f g h ≫ π = f ≫ π :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ G.sub_over _ _ _

/-- Differences commute with composition. -/
theorem comp_subHom (a : B ⟶ A) (f g : A ⟶ U) (h : f ≫ π = g ≫ π) :
    a ≫ G.subHom f g h =
      G.subHom (a ≫ f) (a ≫ g) (by rw [Category.assoc, h, Category.assoc]) :=
  rfl

/-- Differences of equal maps are equal. -/
theorem subHom_congr {f f' g g' : A ⟶ U} (hf : f = f') (hg : g = g') (h : f ≫ π = g ≫ π) :
    G.subHom f g h = G.subHom f' g' (by rw [← hf, ← hg, h]) := by
  subst hf hg; rfl

/-- A map minus itself is zero. -/
theorem subHom_self (f : A ⟶ U) : G.subHom f f rfl = (f ≫ π) ≫ G.zero :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ G.sub_self _

/-- The zero section lies over the base. -/
@[reassoc (attr := simp)]
theorem zero_over (s : A ⟶ X) : (s ≫ G.zero) ≫ π = s := by
  rw [Category.assoc, G.zero_comp, Category.comp_id]

/-- A map minus zero is the map. -/
theorem subHom_zero (f : A ⟶ U) {s : A ⟶ X} (h : f ≫ π = (s ≫ G.zero) ≫ π) :
    G.subHom f (s ≫ G.zero) h = f := by
  obtain rfl : f ≫ π = s := h.trans (G.zero_over s)
  exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ G.sub_zero _ _

/-- Subtracting the negative of what was subtracted gives back the map. -/
theorem subHom_cancel (f g : A ⟶ U) (h : f ≫ π = g ≫ π) :
    G.subHom (G.subHom f g h) (G.subHom ((g ≫ π) ≫ G.zero) g (G.zero_over _))
      (by rw [subHom_comp, subHom_comp, zero_over, h]) = f :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ G.sub_sub_cancel _ _ _ _ _

end SubtractionOver

end SSet
