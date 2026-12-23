import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Parts with equal products in both orders

Let `F` be a bifunctor between abelian categories that is left exact in each variable, and
`i : A ⟶ B` a part.  If the product of `A` with `B` lies in the product of `B` with `A`, both read
in the product of `B` with itself, then it is the product of `A` with itself: `F(A, B ⟶ B/A)` is
zero.  For bounded parts of a commutative idempotent this kills the products of lowest costalks on
distinct orbits.

## Main results

* `LanglandsTheory.map_cokernel_π_eq_zero_of_swap_factors`: the vanishing.
* `LanglandsTheory.isIso_map_of_swap_factors`: the two products are one.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits

namespace LanglandsTheory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ C ⥤ D) [∀ Z, (F.obj Z).Additive] {A B : C} (i : A ⟶ B) [Mono i]

/-- If `F(A, B)` lies in `F(B, A)`, then `F(A, B) ⟶ F(A, B/A)` is zero. -/
theorem map_cokernel_π_eq_zero_of_swap_factors [(F.flip.obj (cokernel i)).PreservesMonomorphisms]
    (g : (F.obj A).obj B ⟶ (F.obj B).obj A) (h : g ≫ (F.obj B).map i = (F.map i).app B) :
    (F.obj A).map (cokernel.π i) = 0 := by
  have : Mono ((F.map i).app (cokernel i)) :=
    inferInstanceAs (Mono ((F.flip.obj (cokernel i)).map i))
  rw [← cancel_mono ((F.map i).app (cokernel i)), zero_comp, NatTrans.naturality, ← h,
    Category.assoc, ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]

/-- If `F(A, B)` lies in `F(B, A)`, then `F(A, A) ⟶ F(A, B)` is an isomorphism. -/
theorem isIso_map_of_swap_factors [(F.flip.obj (cokernel i)).PreservesMonomorphisms]
    [PreservesFiniteLimits (F.obj A)] (g : (F.obj A).obj B ⟶ (F.obj B).obj A)
    (h : g ≫ (F.obj B).map i = (F.map i).app B) : IsIso ((F.obj A).map i) := by
  have hl := isLimitForkMapOfIsLimit' (F.obj A) (cokernel.condition i)
    (Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ _ (cokernel.condition i))
      (cokernelIsCokernel i))
  exact KernelFork.IsLimit.isIso_ι _ hl (map_cokernel_π_eq_zero_of_swap_factors F i g h)

end LanglandsTheory
