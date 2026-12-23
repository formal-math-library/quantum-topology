import Canon.Lemmas.InfinityCat.SpanDiagram.TupleFamilies
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleSections

/-!
# Standard maps of tuples along a functor of the entries

A functor of the entries sends inert maps, maps of families and collapses to those of the images.

## Main results

* `InfinityCat.PointedTuple.mapFunctor_map_inert`
* `InfinityCat.PointedTuple.mapFunctor_map_entries`
* `InfinityCat.PointedTuple.mapFunctor_map_collapse`
-/

universe v v' t

open CategoryTheory Opposite

namespace InfinityCat.PointedTuple

variable {C : Type t} [Category.{v} C] {D : Type t} [Category.{v'} D] (G : C ⥤ D)

/-- Inert maps go to inert maps. -/
theorem mapFunctor_map_inert (X : PointedTuple C) (i : Fin X.index.card) :
    (mapFunctor G).map (X.inert i) = ((mapFunctor G).obj X).inert i :=
  Hom.ext' rfl fun _ _ _ _ => by
    simp only [mapFunctor, inert]
    exact eqToHom_map G _

/-- Maps of families go to the families of the images. -/
theorem mapFunctor_map_entries {n : ℕ} {A A' : Fin n → C} (b : ∀ i, A' i ⟶ A i) :
    (mapFunctor G).map (entries b) = entries fun i => G.map (b i) :=
  Hom.ext' rfl fun i j h h' => by
    obtain rfl : i = j := Option.some.inj h'
    change G.map (eqToHom _ ≫ b i) = eqToHom _ ≫ G.map (b i)
    simp

/-- Collapses go to collapses. -/
theorem mapFunctor_map_collapse {n : ℕ} {A : Fin n → C} {W : C} (f : ∀ i, W ⟶ A i) :
    (mapFunctor G).map (collapse f) = collapse fun i => G.map (f i) :=
  rfl

/-- Maps of one entry go to the maps of the images. -/
theorem mapFunctor_map_constant {A' A : C} (g : A' ⟶ A) :
    (mapFunctor G).map ((constant 1).map g.op) = (constant 1).map (G.map g).op :=
  rfl

end InfinityCat.PointedTuple
