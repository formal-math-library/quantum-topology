/-
Centralising objects of a Drinfeld centre, after reversing the tensor product.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite

/-!
# Centralising objects and the reversed tensor product

* `FurtherTheory.centralize_toMonoidalOpposite`: central objects of `C` that centralise each other
  do so as central objects of `C` with the reversed tensor product.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat

universe v u

/-- Objects that centralise each other in the centre of `C` do so in the centre of its monoidal
opposite. -/
theorem centralize_toMonoidalOpposite {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : DrinfeldCenter C} (h : Centralize X Y) :
    Centralize ((DrinfeldCenter.toMonoidalOpposite C).obj X)
      ((DrinfeldCenter.toMonoidalOpposite C).obj Y) := by
  refine (cancel_mono (μ (DrinfeldCenter.toMonoidalOpposite C) X Y)).1 ?_
  rw [Category.assoc, ← DrinfeldCenter.μ_toMonoidalOpposite_map_braiding C Y X,
    ← reassoc_of% (DrinfeldCenter.μ_toMonoidalOpposite_map_braiding C X Y), ← Functor.map_comp,
    ← h.braiding_hom_eq_inv, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

end FurtherTheory

end
