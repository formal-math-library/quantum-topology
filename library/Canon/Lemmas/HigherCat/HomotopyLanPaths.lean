import Canon.Lemmas.HigherCat.HomotopyLanFibre
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Paths in homotopy left Kan extensions

A map `f : j ⟶ j'` of the index category of a diagram `F` of simplicial sets gives paths in the
homotopy colimit from the points of `F j` to their images in `F j'`.  So in the homotopy left Kan
extension of `G : C ⥤ SSet` along `q : C ⥤ D` a point of `G c` with a map `q c ⟶ d` is joined to its
images under the maps `φ : c ⟶ c'` of `C`, if the map `q c ⟶ d` factors through `q φ`.

## Main results

* `HigherCat.homotopyColimit.homotopyClass_map_ι`
* `HigherCat.uliftHomotopyLan.homotopyClass_map_ι`
-/

universe u w

open CategoryTheory

namespace HigherCat

/-- A map of the index category moves the value of a diagram at its source to the value at its
target. -/
theorem homotopyColimit.homotopyClass_map_ι {J : Type u} [SmallCategory J] (F : J ⥤ SSet.{u})
    {j j' : J} (f : j ⟶ j') : HomotopyClass.mk (F.map f ≫ ι F j') = HomotopyClass.mk (ι F j) := by
  refine (SSet.homotopyClass_mk_eq_of_cylinder (cell F (ComposableArrows.mk₁ f)) ?_ ?_).symm
  · ext k x
    exact elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq
      (congrArg (fun φ : F.obj j ⟶ F.obj j => φ.app k x) (F.map_id j))))
  · ext k x
    exact elements_chain_ext _ _ rfl rfl

namespace uliftHomotopyLan

variable {C D : Type w} [SmallCategory C] [SmallCategory D] {q : C ⥤ D} (G : C ⥤ SSet.{max u w})

/-- On the values of a diagram its homotopy left Kan extension acts by composition of maps. -/
theorem ι_map {c : C} {d d' : D} (f : q.obj c ⟶ d) (g : d ⟶ d') :
    ι.{u} G f ≫ ((uliftHomotopyLan.{u} q).obj G).map g = ι.{u} G (f ≫ g) :=
  rfl

/-- In the homotopy left Kan extension a map `φ : c ⟶ c'` moves the value of the diagram at `c` to
the value at `c'`. -/
theorem homotopyClass_map_ι {c c' : C} {d : D} (φ : c ⟶ c') (f : q.obj c' ⟶ d) :
    HomotopyClass.mk (G.map φ ≫ ι.{u} G f) = HomotopyClass.mk (ι.{u} G (q.map φ ≫ f)) := by
  let Q : AsSmall.{u} C ⥤ AsSmall.{u} D := AsSmall.down ⋙ q ⋙ AsSmall.up
  let X : CostructuredArrow Q (AsSmall.up.obj d) :=
    CostructuredArrow.mk (Y := AsSmall.up.obj c) (AsSmall.up.map (q.map φ ≫ f))
  let X' : CostructuredArrow Q (AsSmall.up.obj d) :=
    CostructuredArrow.mk (Y := AsSmall.up.obj c') (AsSmall.up.map f)
  exact homotopyColimit.homotopyClass_map_ι (CostructuredArrow.proj Q (AsSmall.up.obj d) ⋙
    (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ G) (CostructuredArrow.homMk (AsSmall.up.map φ) rfl :
      X ⟶ X')

end uliftHomotopyLan

end HigherCat
