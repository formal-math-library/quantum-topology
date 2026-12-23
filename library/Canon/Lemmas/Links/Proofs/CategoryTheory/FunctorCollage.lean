import Canon.CategoryTheory.Collage
import Canon.Other.Proofs.Lemmas.Category.Collage
import Mathlib.CategoryTheory.Yoneda

/-!
# The collage of a functor and the collage of a profunctor

The collage of a functor `q : C ⥤ B` is the collage of the profunctor whose elements at objects `c`
of `C` and `b` of `B` are the morphisms from `q c` to `b`.

## Main definitions and results

* `Published.Links.FunctorCollage.collageEquiv`: the objects of the two collages correspond.
* `Published.Links.FunctorCollage.toCollage`: the functor which is this bijection on objects.
* `Published.Links.FunctorCollage.bijective_toCollage_map`: it is an isomorphism of categories.
-/

universe v u u'

open CategoryTheory

namespace Published.Links.FunctorCollage

variable {C : Type u} [Category.{v} C] {B : Type u'} [Category.{v} B] (q : C ⥤ B)

/-- **Collages.** The objects of the collage `Canon.FunctorCollage` of a functor `q` are those of
the collage `CategoryTheory.Collage` of the profunctor of the morphisms `q c ⟶ b`. -/
def collageEquiv : Canon.FunctorCollage q ≃ Collage (q.op ⋙ coyoneda) where
  toFun
    | .left c => .left c
    | .right b => .right b
  invFun
    | .left c => .left c
    | .right b => .right b
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- The collage of a functor as a category is the collage of the profunctor: the functor which is
`collageEquiv` on objects and the identity on morphisms. -/
def toCollage : Canon.FunctorCollage q ⥤ Collage (q.op ⋙ coyoneda) where
  obj := collageEquiv q
  map {X Y} f :=
    match X, Y, f with
    | .left _, .left _, f => f
    | .left _, .right _, f => f
    | .right _, .right _, f => f
  map_id X := by cases X <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with _ | _ <;> rcases Y with _ | _ <;> rcases Z with _ | _ <;>
      first
        | exact PEmpty.elim f
        | exact PEmpty.elim g
        | rfl

/-- The functor `toCollage` is an isomorphism of categories: it is bijective on objects, being
`collageEquiv` there, and on the morphisms between any two objects. -/
theorem bijective_toCollage_map (X Y : Canon.FunctorCollage q) :
    Function.Bijective ((toCollage q).map : (X ⟶ Y) → _) := by
  rcases X with c | b <;> rcases Y with c' | b'
  · exact Function.bijective_id
  · exact Function.bijective_id
  · exact ⟨fun f => PEmpty.elim f, fun f => PEmpty.elim f⟩
  · exact Function.bijective_id

/-- The functor `toCollage` carries the source of `q` in one collage to that in the other. -/
theorem inclLeft_comp_toCollage :
    Canon.FunctorCollage.inclLeft q ⋙ toCollage q = Collage.inclLeft := rfl

/-- The functor `toCollage` carries the target of `q` in one collage to that in the other. -/
theorem inclRight_comp_toCollage :
    Canon.FunctorCollage.inclRight q ⋙ toCollage q = Collage.inclRight := rfl

end Published.Links.FunctorCollage
