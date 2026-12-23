/-
Sets of functions as internal Homs of sets.
-/
import Canon.TensorCat.InternalHom
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Sets of functions as internal Homs

The category of sets acts on itself by products.  The set of functions from `q` to `n` is an
internal Hom from `q` to `n`.

## Main definition

* `Published3.functionHom q n`: this internal Hom.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat

/-- The set of functions from `q` to `n`, as an internal Hom of the category of sets acting on
itself. -/
def functionHom (q n : Type) : InternalHom Type q n where
  obj := q → n
  homEquiv _ :=
    { toFun := fun f => ↾fun z x => f (z, x)
      invFun := fun g => ↾fun p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  homEquiv_naturality _ _ := rfl

end Published3
