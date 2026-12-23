/-
From finite families of truth values to pointed sets.
-/
import Canon.Lemmas.InfinityCat.TruthValues
import Mathlib.CategoryTheory.Category.Pointed

/-!
# From truth values to pointed sets

A finite family of truth values gives a pointed set: the set of the indices of the members
that hold, with a base point added.  A morphism of families sends an index to its image when
it has one, and to the base point when it has none.  This is a functor from the finite
families of truth values to the pointed sets, a category that is not a poset: the pointed set
of a family none of whose members holds is the one-point set, which has exactly one morphism
to every pointed set, while the pointed set of the one-member family of a truth value that
holds has two points, and two different morphisms to itself.

## Main definitions and results

* `InfinityCat.PropFam.toPointed`: the functor.
* `InfinityCat.PropFam.subsingleton_toPointed_hom`: one morphism at most from the pointed set
  of a family none of whose members holds.
* `InfinityCat.PropFam.exists_toPointed_hom_ne`: two different morphisms from the pointed set
  of a one-member family whose member holds.
-/

open CategoryTheory

namespace InfinityCat

namespace PropFam

/-- The pointed set of a family of truth values: the indices of the members that hold, with a
base point added. -/
def pointedObj (X : PropFam.{1}) : Pointed.{0} :=
  ⟨Option {a : Fin X.card // X.mem a}, none⟩

open Classical in
/-- The map of pointed sets of a morphism of families of truth values: the index of a member
that holds goes to its image under the map of pointed finite sets, where the member holds as
well, and to the base point when the map sends it to the base point. -/
noncomputable def pointedMap {X Y : PropFam.{1}} (f : X ⟶ Y) : pointedObj X ⟶ pointedObj Y :=
  ⟨fun o => o.bind fun a => (f.1 a.1).bind fun b =>
    if hb : Y.mem b then some ⟨b, hb⟩ else none, rfl⟩

open Classical in
/-- The functor from finite families of truth values to pointed sets that sends a family to
the set of the indices of its members that hold, with a base point added. -/
noncomputable def toPointed : PropFam.{1} ⥤ Pointed.{0} where
  obj := pointedObj
  map f := pointedMap f
  map_id X := by
    refine Pointed.Hom.ext (funext fun o => ?_)
    rcases o with _ | ⟨a, ha⟩
    · rfl
    · exact dif_pos ha
  map_comp {X Y Z} f g := by
    refine Pointed.Hom.ext (funext fun o => ?_)
    rcases o with _ | ⟨a, ha⟩
    · rfl
    · change ((f.1 a).bind g.1).bind _ = (((f.1 a).bind _).bind _ : Option _)
      rcases hb : f.1 a with _ | b
      · rfl
      · change (g.1 b).bind _ = Option.bind (dite (Y.mem b) _ _) _
        rw [dif_pos (f.2 a b hb ha)]
        rfl

/-- There is one morphism at most from the pointed set of a family none of whose members
holds: this pointed set is its base point. -/
theorem subsingleton_toPointed_hom (X : PropFam.{1}) (hX : ∀ a, ¬ X.mem a) (B : Pointed.{0}) :
    Subsingleton (toPointed.obj X ⟶ B) :=
  ⟨fun f g => Pointed.Hom.ext (funext fun o => by
    rcases o with _ | ⟨a, ha⟩
    · exact f.map_point.trans g.map_point.symm
    · exact absurd ha (hX a))⟩

/-- There is a morphism between any two pointed sets: the map to the base point. -/
theorem _root_.Pointed.nonempty_hom (A B : Pointed.{0}) : Nonempty (A ⟶ B) :=
  ⟨⟨fun _ => B.point, rfl⟩⟩

/-- The pointed set of a one-member family whose member holds has two different morphisms to
itself: the identity and the map to the base point. -/
theorem exists_toPointed_hom_ne (p : Prop) (hp : p) :
    ∃ f g : toPointed.obj (PropFam.of fun _ : Fin 1 => p) ⟶
      toPointed.obj (PropFam.of fun _ : Fin 1 => p), f ≠ g := by
  refine ⟨𝟙 _, ⟨fun _ => none, rfl⟩, fun h => ?_⟩
  have h1 : (some ⟨0, hp⟩ : Option {a : Fin 1 // p}) = none :=
    congrFun (congrArg Pointed.Hom.toFun h) (some ⟨0, hp⟩)
  exact absurd h1 (Option.some_ne_none _)

end PropFam

end InfinityCat
