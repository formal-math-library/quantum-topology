/-
The grading shift of graded modules, up to isomorphism.
-/
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Basic

/-!
# The shift `M⟦a⟧` is `M` with the degrees raised by `a`

The shifts of the category of graded modules are a structure on it,
`GradedModuleCatB.instHasShift`. This file says what a shifted module is without that structure: a
graded module is isomorphic to `M⟦a⟧` exactly when there is a linear bijection from it to `M` that
lowers the degrees by `a`.
-/

universe u w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- **The shift `M⟦a⟧`.** For the shifts `GradedModuleCatB.instHasShift` of graded modules, a graded
module `N` is isomorphic to `M⟦a⟧` exactly when there is a linear bijection from `N` to `M` under
which the elements of degree `n` of `N` are the elements of degree `n - a` of `M`. -/
theorem nonempty_iso_instHasShift_iff (a : ℤ) (M N : GradedModuleCatB 𝒜) :
    Nonempty (N ≅ (@CategoryTheory.shiftFunctor (GradedModuleCatB 𝒜) ℤ _ _
        GradedModuleCatB.instHasShift a).obj M) ↔
      ∃ e : N ≃ₗ[A] M, ∀ (n : ℤ) (x : N), x ∈ N.deg n ↔ e x ∈ M.deg (n - a) :=
  nonempty_iso_iff (N := M.shift a)

end GradedModuleCatB
