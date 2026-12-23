import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Canon.Other.Proofs.Category.LinearCat

/-!
# Bundled linear categories

A category that is linear over a commutative ring `k`, bundled with its structures, is an element of
`CategoryTheory.LinearCat k` and an element of `Canon.LinearCat k`.  The two types are in bijection:
the objects, the morphisms, their composition, their addition and their multiples by scalars stay
the same.

## Main results

* `Published.Links.LinearCat.equiv`: the two types of linear categories are in bijection.
* `Published.Links.LinearCat.equiv_carrier`, `Published.Links.LinearCat.equiv_str`,
  `Published.Links.LinearCat.equiv_preadditive`, `Published.Links.LinearCat.equiv_linear`: the
  bijection keeps the type of objects, the category structure, the addition of morphisms and the
  scalars.
-/

universe w v u

namespace Published.Links.LinearCat

variable (k : Type w) [CommRing k]

/-- Linear categories `Canon.LinearCat` are in bijection with linear categories
`CategoryTheory.LinearCat`: the objects and all the structures stay the same. -/
def equiv : Canon.LinearCat.{v, u, w} k ≃ CategoryTheory.LinearCat.{w, v, u} k where
  toFun C :=
    { carrier := C.carrier
      str := C.category
      preadditive := C.preadditive
      linear := C.linear }
  invFun C :=
    { carrier := C.carrier
      category := C.str
      preadditive := C.preadditive
      linear := C.linear }
  left_inv _ := rfl
  right_inv _ := rfl

variable {k} (C : Canon.LinearCat.{v, u, w} k)

/-- The bijection `equiv` keeps the type of objects. -/
@[simp]
theorem equiv_carrier : (equiv k C).carrier = C.carrier :=
  rfl

/-- The bijection `equiv` keeps the morphisms, the identities and the composition. -/
@[simp]
theorem equiv_str : (equiv k C).str = C.category :=
  rfl

/-- The bijection `equiv` keeps the addition of morphisms. -/
@[simp]
theorem equiv_preadditive : (equiv k C).preadditive = C.preadditive :=
  rfl

/-- The bijection `equiv` keeps the multiples of morphisms by scalars. -/
@[simp]
theorem equiv_linear : (equiv k C).linear = C.linear :=
  rfl

end Published.Links.LinearCat
