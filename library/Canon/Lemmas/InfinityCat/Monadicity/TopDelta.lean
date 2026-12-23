/-
Maps of finite orders that preserve the greatest element.
-/
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.NerveHomotopy

/-!
# The maps of `Δ` that preserve the greatest element

The category `TopDelta` has the nonempty finite linear orders as objects and the monotone maps
that preserve the greatest element as morphisms.  The functor that adjoins a marked greatest
element factors through it, and the order with one element is both initial and terminal in it.
Over the nerve of its opposite the action of a monad does nothing to the marked entry, which is
what makes free modules computable (compare Lurie, *Higher algebra*, Corollary 4.2.4.8).

## Main definitions

* `InfinityCat.TopDelta`, its functors `forget` and `addTop`, its object `base`.
* `InfinityCat.TopDelta.nerveForget`: the map of nerves that forgets the greatest element.
* `InfinityCat.DeltaN.point`: the order with one element in `Δ¹`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The nonempty finite linear orders, as the objects of the category of maps that preserve the
greatest element. -/
def TopDelta : Type u := ULift.{u} (Fin 1 → SimplexCategory)

namespace TopDelta

/-- The order underlying an object of `TopDelta`, as an object of `Δ¹`. -/
def toDeltaN (X : TopDelta.{u}) : DeltaN.{u} 1 := DeltaN.of X.down

/-- The maps that preserve the greatest element. -/
instance category : Category.{0} TopDelta.{u} where
  Hom X Y := { f : X.toDeltaN ⟶ Y.toDeltaN // (f 0).toOrderHom (Fin.last _) = Fin.last _ }
  id X := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    change (g.1 0).toOrderHom ((f.1 0).toOrderHom (Fin.last _)) = Fin.last _
    rw [f.2, g.2]⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The functor that forgets that the greatest element is preserved. -/
def forget : TopDelta.{u} ⥤ DeltaN.{u} 1 where
  obj := toDeltaN
  map f := f.1

/-- The functor from `Δ¹` that adjoins a marked greatest element. -/
def addTop : DeltaN.{u} 1 ⥤ TopDelta.{u} where
  obj X := ULift.up fun k => SimplexCategory.addTop.obj (X.shape k)
  map f := ⟨DeltaN.addMarked.map f, SimplexCategory.addTop_map_apply_last (f 0)⟩
  map_id _ := Subtype.ext (DeltaN.addMarked.map_id _)
  map_comp _ _ := Subtype.ext (DeltaN.addMarked.map_comp _ _)

/-- The map that merges two adjoined greatest elements. -/
def mergeTop : DeltaN.addMarked.{u} ⋙ addTop ⟶ addTop where
  app X := ⟨fun k => SimplexCategory.σ (Fin.last ((X.shape k).len + 1)),
    Fin.predAbove_right_last⟩
  naturality X Y f := Subtype.ext (funext fun k => by
    ext i : 3
    suffices ∀ i : Fin ((SimplexCategory.addTop.obj
        (SimplexCategory.addTop.obj (X.shape k))).len + 1),
        (Fin.last ((Y.shape k).len + 1)).predAbove
            ((SimplexCategory.addTop.map (SimplexCategory.addTop.map (f k))).toOrderHom i) =
          (SimplexCategory.addTop.map (f k)).toOrderHom
            ((Fin.last ((X.shape k).len + 1)).predAbove i) from this i
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [SimplexCategory.addTop_map_apply_last]
      exact Fin.predAbove_right_last.trans ((SimplexCategory.addTop_map_apply_last (f k)).symm.trans
        (congrArg _ Fin.predAbove_right_last.symm))
    · exact (congrArg _ (SimplexCategory.addTop_map_apply_castSucc
        (SimplexCategory.addTop.map (f k)) j)).trans
          (Fin.predAbove_last_castSucc.trans (congrArg _ Fin.predAbove_last_castSucc.symm)))

/-- Merging the adjoined greatest elements after leaving out the last one is the identity. -/
theorem skipMarked_mergeTop (X : DeltaN.{u} 1) :
    DeltaN.skipMarked.app (DeltaN.addMarked.obj X) ≫ forget.map (mergeTop.app X) = 𝟙 _ :=
  funext fun k => by
    ext i : 3
    change (Fin.last ((X.shape k).len + 1)).predAbove
      ((Fin.last ((X.shape k).len + 1 + 1)).succAbove i) = i
    exact (congrArg _ (Fin.succAbove_last_apply _)).trans Fin.predAbove_last_castSucc

/-- Merging the adjoined greatest elements after the image of leaving out the first of them is
the identity. -/
theorem addTop_skipMarked_mergeTop (X : DeltaN.{u} 1) :
    addTop.map (DeltaN.skipMarked.app X) ≫ mergeTop.app X = 𝟙 _ :=
  Subtype.ext (funext fun k => by
    ext i : 3
    suffices ∀ i : Fin ((SimplexCategory.addTop.obj (X.shape k)).len + 1),
        (Fin.last ((X.shape k).len + 1)).predAbove ((SimplexCategory.addTop.map
          (SimplexCategory.δ (Fin.last ((X.shape k).len + 1)))).toOrderHom i) = i from this i
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (congrArg _ (SimplexCategory.addTop_map_apply_last _)).trans Fin.predAbove_right_last
    · exact (congrArg _ (SimplexCategory.addTop_map_apply_castSucc _ j)).trans
        (Fin.predAbove_last_castSucc.trans (Fin.succAbove_last_apply j)))

/-- The order with one element. -/
def base : TopDelta.{u} := ULift.up fun _ => ⦋0⦌

instance subsingleton_toBase (X : TopDelta.{u}) : Subsingleton (X ⟶ base) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))⟩

/-- The map to the order with one element. -/
def toBase (X : TopDelta.{u}) : X ⟶ base :=
  ⟨fun k => SimplexCategory.const (X.toDeltaN.shape k) ⦋0⦌ 0, Subsingleton.elim (α := Fin 1) _ _⟩

instance subsingleton_fromBase (X : TopDelta.{u}) : Subsingleton (base ⟶ X) :=
  ⟨fun f g => Subtype.ext (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact f.2.trans g.2.symm)⟩

/-- The map from the order with one element. -/
def ofBase (X : TopDelta.{u}) : base ⟶ X :=
  ⟨fun k => SimplexCategory.const ⦋0⦌ (X.toDeltaN.shape k) (Fin.last _), rfl⟩

/-- The map of nerves that forgets that the greatest element is preserved. -/
def nerveForget : nerve TopDelta.{u}ᵒᵖ ⟶ NDelta.{u} 1 :=
  nerveMap forget.{u}.op

end TopDelta

namespace DeltaN

/-- The order with one element. -/
def point : DeltaN.{u} 1 := of fun _ => ⦋0⦌

instance subsingleton_toPoint (X : DeltaN.{u} 1) : Subsingleton (X ⟶ point) :=
  ⟨fun _ _ => funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩

end DeltaN

end InfinityCat
