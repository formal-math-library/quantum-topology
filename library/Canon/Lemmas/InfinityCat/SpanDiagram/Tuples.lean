import Canon.InfinityCat.FinPointed
import Mathlib.CategoryTheory.EqToHom

/-!
# Tuples of objects of a category

A morphism of tuples is a pointed map of their positions with a map back from each target entry to
each entry over it: it is an operation which pulls back along these maps and tensors.  An empty
fibre asks for nothing, so no terminal object or product of the category is needed.

## Main definitions

* `InfinityCat.PointedTuple C`: the category of tuples.
* `InfinityCat.PointedTuple.toFinPtd`: its functor to pointed finite sets.
-/

universe v w

open CategoryTheory

namespace InfinityCat

/-- A tuple of objects of a category, indexed by the points of a pointed finite set. -/
structure PointedTuple (C : Type w) : Type w where
  /-- The positions. -/
  index : FinPtd.{w}
  /-- The entries. -/
  obj : Fin index.card → C

namespace PointedTuple

variable {C : Type w} [Category.{v} C]

/-- A map of positions with a map back from every target entry to the entries over it. -/
structure Hom (X Y : PointedTuple C) : Type v where
  /-- The map of positions. -/
  index : Fin X.index.card → Option (Fin Y.index.card)
  /-- The maps back between entries. -/
  map : ∀ i j, index i = some j → (Y.obj j ⟶ X.obj i)

/-- Maps of tuples agree when they agree on positions and on every entry. -/
theorem Hom.ext' {X Y : PointedTuple C} {f g : Hom X Y} (h : f.index = g.index)
    (hm : ∀ i j (hf : f.index i = some j) (hg : g.index i = some j),
      f.map i j hf = g.map i j hg) : f = g := by
  obtain ⟨a, m⟩ := f
  obtain ⟨b, m'⟩ := g
  subst h
  congr
  funext i j hj
  exact hm i j hj hj

/-- The identity of a tuple. -/
def Hom.id (X : PointedTuple C) : Hom X X where
  index := some
  map _ _ h := eqToHom (congrArg X.obj (Option.some.inj h).symm)

/-- Maps of tuples compose through the middle entry. -/
def Hom.comp {X Y Z : PointedTuple C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  index i := (f.index i).bind g.index
  map i k h :=
    have hs : (f.index i).isSome :=
      match hf : f.index i with
      | none => by simp [hf] at h
      | some _ => rfl
    g.map ((f.index i).get hs) k (by
        rw [← Option.some_get hs, Option.bind_some] at h
        exact h) ≫
      f.map i _ (Option.some_get hs).symm

/-- A composite on an entry, through a given middle position. -/
theorem Hom.comp_map {X Y Z : PointedTuple C} (f : Hom X Y) (g : Hom Y Z) {i j k}
    (hf : f.index i = some j) (hg : g.index j = some k)
    (h : (Hom.comp f g).index i = some k) :
    (Hom.comp f g).map i k h = g.map j k hg ≫ f.map i j hf := by
  have key : ∀ (j' : Fin Y.index.card) (hf' : f.index i = some j')
      (hg' : g.index j' = some k),
      g.map j' k hg' ≫ f.map i j' hf' = g.map j k hg ≫ f.map i j hf := fun j' hf' hg' => by
    obtain rfl : j' = j := Option.some.inj (hf'.symm.trans hf)
    rfl
  exact key _ _ _

instance category : Category.{v} (PointedTuple C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {X Y} f := Hom.ext' rfl fun i j hf hg => by
    rw [Hom.comp_map (Hom.id X) f rfl hg]
    simp [Hom.id]
  comp_id {X Y} f := Hom.ext' (funext fun i => Option.bind_fun_some _) fun i j hf hg => by
    rw [Hom.comp_map f (Hom.id Y) hg rfl]
    simp [Hom.id]
  assoc {W X Y Z} f g h := Hom.ext' (funext fun i => Option.bind_assoc _ _ _) fun i k hl hr => by
    obtain ⟨b, hfg, hh⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨a, hf, hg⟩ := Option.bind_eq_some_iff.1 hfg
    have hgh : (Hom.comp g h).index a = some k := by
      change (g.index a).bind h.index = some k
      rw [hg, Option.bind_some, hh]
    rw [Hom.comp_map (Hom.comp f g) h hfg hh, Hom.comp_map f g hf hg,
      Hom.comp_map f (Hom.comp g h) hf hgh, Hom.comp_map g h hg hh, Category.assoc]

/-- The pointed set of positions, as a functor. -/
def toFinPtd : PointedTuple C ⥤ FinPtd.{w} where
  obj X := X.index
  map f := f.index
  map_id _ := rfl
  map_comp _ _ := rfl

end PointedTuple

end InfinityCat
