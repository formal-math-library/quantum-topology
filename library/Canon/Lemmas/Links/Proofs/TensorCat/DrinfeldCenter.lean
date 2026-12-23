import Canon.Other.Proofs.Category.Center.Basic
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The two Drinfeld centres of a monoidal category

`TensorCat.DrinfeldCenter C` and `Canon.DrinfeldCenter C` are one braided monoidal category: the
objects of `C` with a half-braiding. The functors to `C` that forget the half-braiding are equal,
and so are the functors from a braided category `C` to its centre that equip an object with its
braiding. If `C` is linear, then the linear structures that the two centres inherit are equal too.

## Main results

* `Published.Links.DrinfeldCenter.drinfeldCenter_eq`: equality of the two centres, with their
  morphisms, tensor product and braiding.
* `Published.Links.DrinfeldCenter.linear_eq`: equality of their additive and linear structures.
* `Published.Links.DrinfeldCenter.forget_eq`: equality of the monoidal functors to `C`.
* `Published.Links.DrinfeldCenter.ofBraided_eq`: equality of the braided functors from `C`.
-/

noncomputable section

universe w v u

open CategoryTheory

namespace Published.Links.DrinfeldCenter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The Drinfeld centre `Canon.DrinfeldCenter` is the Drinfeld centre `TensorCat.DrinfeldCenter`,
with the same morphisms, the same tensor product and the same braiding. -/
theorem drinfeldCenter_eq :
    (⟨Canon.DrinfeldCenter C, inferInstance, inferInstance, inferInstance⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × BraidedCategory Z) =
      ⟨TensorCat.DrinfeldCenter C, inferInstance, inferInstance, inferInstance⟩ :=
  rfl

/-- The additive structure and the linear structure of the centre `Canon.DrinfeldCenter` of a linear
monoidal category are those of the centre `TensorCat.DrinfeldCenter`. -/
theorem linear_eq (k : Type w) [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] :
    (⟨Canon.DrinfeldCenter.preadditive, Canon.DrinfeldCenter.linear⟩ :
      (_ : Preadditive (Canon.DrinfeldCenter C)) × Linear k (Canon.DrinfeldCenter C)) =
      ⟨TensorCat.DrinfeldCenter.instPreadditive, TensorCat.DrinfeldCenter.instLinear k⟩ := by
  have key (P : Preadditive (TensorCat.DrinfeldCenter C))
      (L : Linear k (TensorCat.DrinfeldCenter C)) (h : TensorCat.DrinfeldCenter.IsInherited k C) :
      (⟨P, L⟩ : (_ : Preadditive (TensorCat.DrinfeldCenter C)) ×
        Linear k (TensorCat.DrinfeldCenter C)) =
      ⟨TensorCat.DrinfeldCenter.instPreadditive, TensorCat.DrinfeldCenter.instLinear k⟩ := by
    obtain rfl := h.preadditive_eq
    rw [h.linear_eq]
  exact key Canon.DrinfeldCenter.preadditive Canon.DrinfeldCenter.linear
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The functor `Canon.DrinfeldCenter.forget`, which forgets the half-braidings, is the functor
`TensorCat.DrinfeldCenter.forget`, with the same monoidal structure. -/
theorem forget_eq :
    (⟨Canon.DrinfeldCenter.forget C, inferInstance⟩ :
      (F : Canon.DrinfeldCenter C ⥤ C) × F.Monoidal) =
      ⟨TensorCat.DrinfeldCenter.forget C, TensorCat.DrinfeldCenter.instMonoidalForget⟩ :=
  rfl

/-- The functor `Canon.DrinfeldCenter.ofBraided` from a braided category to its centre, which equips
an object with its braiding, is the functor `TensorCat.DrinfeldCenter.ofBraided`, with the same
structure of a braided monoidal functor. -/
theorem ofBraided_eq [BraidedCategory C] :
    (⟨Canon.DrinfeldCenter.ofBraided C, inferInstance⟩ :
      (F : C ⥤ Canon.DrinfeldCenter C) × F.Braided) =
      ⟨TensorCat.DrinfeldCenter.ofBraided C, TensorCat.DrinfeldCenter.ofBraidedBraided C⟩ :=
  rfl

end Published.Links.DrinfeldCenter
