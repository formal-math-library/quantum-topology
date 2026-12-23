/-
The tensor product of a list of lax monoidal functors into a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The tensor product of a list of lax monoidal functors

Lax monoidal functors into a braided category multiply pointwise, as the tensor product of a
braided category is a monoidal functor. So a list of them has a tensor product, taken from the
head of the list, whose structure map moves each head past the tail of the other argument.

* `constUnit`: the constant functor at the unit, a lax monoidal functor.
* `listTensor L F`: the tensor product of the `F a` for `a` in the list `L`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂ u₃

namespace FockRoslyModel

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {C : Type u₂} [Category.{v₂} C]
  [MonoidalCategory C]

/-- The constant functor at the unit is lax monoidal. -/
@[instance_reducible]
def constUnitLax : ((Functor.const D).obj (𝟙_ C)).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ C)).hom
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by simp [unitors_equal]
  left_unitality _ := by simp
  right_unitality _ := by simp [unitors_equal]

attribute [local instance] constUnitLax

/-- The constant lax monoidal functor at the unit. -/
def constUnit : LaxMonoidalFunctor D C :=
  LaxMonoidalFunctor.of ((Functor.const D).obj (𝟙_ C))

variable [BraidedCategory C]

/-- The pointwise tensor product of two lax monoidal functors. -/
def tensorPair (F G : LaxMonoidalFunctor D C) : LaxMonoidalFunctor D C :=
  LaxMonoidalFunctor.of (F.toFunctor.prod' G.toFunctor ⋙ tensor C)

/-- The tensor product of a list of lax monoidal functors, from the head of the list. -/
def listTensor {α : Type u₃} (F : α → LaxMonoidalFunctor D C) :
    List α → LaxMonoidalFunctor D C
  | [] => constUnit
  | a :: L => tensorPair (F a) (listTensor F L)

/-- The structure map of a pointwise tensor product. -/
theorem tensorPair_μ (F G : LaxMonoidalFunctor D C) (x y : D) :
    μ (tensorPair F G).toFunctor x y =
      tensorμ (F.obj x) (G.obj x) (F.obj y) (G.obj y) ≫
        (μ F.toFunctor x y ⊗ₘ μ G.toFunctor x y) := by
  change μ (F.toFunctor.prod' G.toFunctor ⋙ tensor C) x y = _
  rw [Functor.LaxMonoidal.comp_μ, tensor_μ]
  congr 1
  change ((μ (F.toFunctor.prod' G.toFunctor) x y).1 ⊗ₘ _) = _
  rw [Functor.prod'_μ_fst, Functor.prod'_μ_snd]

/-- The unit map of a pointwise tensor product. -/
theorem tensorPair_ε (F G : LaxMonoidalFunctor D C) :
    ε (tensorPair F G).toFunctor = (λ_ (𝟙_ C)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor) := by
  change ε (F.toFunctor.prod' G.toFunctor ⋙ tensor C) = _
  rw [Functor.LaxMonoidal.comp_ε, tensor_ε]
  congr 1
  change ((ε (F.toFunctor.prod' G.toFunctor)).1 ⊗ₘ _) = _
  rw [Functor.prod'_ε_fst, Functor.prod'_ε_snd]

end FockRoslyModel
