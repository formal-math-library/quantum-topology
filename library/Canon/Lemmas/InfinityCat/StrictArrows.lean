import Canon.InfinityCat.CoherentNerve
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Strict arrows of a coherent nerve

A map out of the nerve of a category gives a functor to the homotopy category.  The chains of
arrows of a category evaluate on the interval to chains of the category, so commutative squares of
a simplicial category are edges of the arrows of its coherent nerve.

## Main definitions

* `InfinityCat.nerveClasses φ`: the functor to the homotopy category.
* `InfinityCat.arrowsEvaluation X`: the evaluation of chains of arrows.
* `CoherentNerve.strictArrows C`: the arrows of a simplicial category in those of its nerve.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory SSet

noncomputable section

namespace InfinityCat

/-- The functor to the homotopy category given by a map out of the nerve of a category. -/
def nerveClasses {J : Type v} [Category.{w} J] {X : SSet.{max v w}} (φ : nerve J ⟶ X) :
    J ⥤ ((truncation 2).obj X).HomotopyCategory where
  obj j := Truncated.HomotopyCategory.mk (φ.app _ (ComposableArrows.mk₀ j))
  map f := Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map φ).toTruncated
  map_id j := by
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) _)
    refine congrArg Truncated.HomotopyCategory.homMk ?_
    exact congrArg Edge.toTruncated ((congrArg (Edge.map · φ) (nerve.edgeMk_id j)).trans
      (Edge.map_id _ φ))
  map_comp f g := (Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map φ).toTruncated).symm

/-- An edge of the nerve has the class of its morphism. -/
theorem homMk_map_heq {J : Type v} [Category.{w} J] {X : SSet.{max v w}} (φ : nerve J ⟶ X)
    {p q : (nerve J : SSet.{max v w}) _⦋0⦌} (e : Edge p q) {a b : J} (f : a ⟶ b)
    (h : e.edge = ComposableArrows.mk₁ f) :
    Truncated.HomotopyCategory.homMk (e.map φ).toTruncated ≍ (nerveClasses φ).map f := by
  obtain rfl : p = ComposableArrows.mk₀ a := by
    rw [← e.src_eq, h]
    exact ComposableArrows.ext₀ rfl
  obtain rfl : q = ComposableArrows.mk₀ b := by
    rw [← e.tgt_eq, h]
    exact ComposableArrows.ext₀ rfl
  obtain rfl : e = nerve.edgeMk f := Edge.ext h
  rfl

/-- The values of a chain of arrows on the interval. -/
def arrowsEvaluation (X : Type u) [Category.{w} X] :
    (Δ[1] : SSet.{max u w}) ⊗ nerve (Arrow X) ⟶ nerve X where
  app d := ↾fun x =>
    let e : ComposableArrows (Arrow X) d.unop.len := x.2
    let t : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom x.1
    Functor.prod' t.monotone.functor e ⋙
      Functor.uncurry.obj (Functor.flip
        { obj := fun a : Arrow X => ComposableArrows.mk₁ a.hom
          map := fun g => ComposableArrows.homMk₁ g.left g.right g.w.symm
          map_id := fun _ => ComposableArrows.hom_ext₁ rfl rfl
          map_comp := fun _ _ => ComposableArrows.hom_ext₁ rfl rfl })
  naturality _ _ _ := rfl

end InfinityCat

namespace CoherentNerve

open InfinityCat

/-- The arrows of a simplicial category, as arrows of its coherent nerve. -/
def strictArrows (C : Type u) [Category.{w} C] [SimplicialCategory C] :
    (nerve (Arrow C) : SSet.{max u w}) ⟶
      (ihom (Δ[1] : SSet.{max u w})).obj (SimplicialNerve C) :=
  curry (arrowsEvaluation C ≫ ofNerve C)

end CoherentNerve

end
