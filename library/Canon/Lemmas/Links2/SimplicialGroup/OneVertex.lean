import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Grp

/-!
# A simplicial group with one vertex

The classifying space of a commutative group `A`, as a simplicial group: it has one vertex, and its
edges are the elements of `A`.
-/

open CategoryTheory MonoidalCategory

universe u

namespace Published2.SimplicialGroup

variable (A : Type u) [CommGroup A]

/-- The classifying space of a commutative group `A`: an `n`-simplex is a family of `n + 1` elements
of `A` that starts with the unit, and a simplicial operator reindexes the family and divides it by
its new first entry. -/
def oneVertex : SSet.{u} where
  obj n := {f : Fin (n.unop.len + 1) → A // f 0 = 1}
  map θ := ↾fun f => ⟨fun i => f.1 (θ.unop.toOrderHom i) / f.1 (θ.unop.toOrderHom 0), div_self' _⟩
  map_id n := by
    ext f i
    change f.1 i / f.1 0 = f.1 i
    rw [f.2, div_one]
  map_comp θ τ := by
    ext f i
    exact (div_div_div_cancel_right (f.1 (θ.unop.toOrderHom (τ.unop.toOrderHom i)))
      (f.1 (θ.unop.toOrderHom (τ.unop.toOrderHom 0))) (f.1 (θ.unop.toOrderHom 0))).symm

/-- The classifying space of a commutative group is a simplicial group. -/
instance : GrpObj (oneVertex A) where
  one := { app := fun n => ↾fun _ => ⟨1, rfl⟩
           naturality := fun n m θ => by
            ext
            exact Subtype.ext (funext fun i => (div_self' (1 : A)).symm) }
  mul := { app := fun n => ↾fun x => ⟨x.1.1 * x.2.1, by simp [x.1.2, x.2.2]⟩
           naturality := fun n m θ => by
            ext x
            exact Subtype.ext (funext fun i => (mul_div_mul_comm _ _ _ _).symm) }
  inv := { app := fun n => ↾fun x => ⟨x.1⁻¹, by simp [x.2]⟩
           naturality := fun n m θ => by
            ext x
            exact Subtype.ext (funext fun i => (inv_div _ _).trans (inv_div_inv _ _).symm) }
  one_mul := by
    ext n x
    exact Subtype.ext (one_mul x.2.1)
  mul_one := by
    ext n x
    exact Subtype.ext (mul_one x.1.1)
  mul_assoc := by
    ext n x
    exact Subtype.ext (mul_assoc x.1.1.1 x.1.2.1 x.2.1)
  left_inv := by
    ext n x
    exact Subtype.ext (inv_mul_cancel x.1)
  right_inv := by
    ext n x
    exact Subtype.ext (mul_inv_cancel x.1)

end Published2.SimplicialGroup
