import Canon.Lemmas.TensorCat.Dual.PairingAdjunction
import Canon.Published2.ModuleCategory.DualHom

/-!
# Duals and internal Homs

Let a monoidal category `A` act from the left on a category `M`, and let `a'` be a left dual of `a`
in `A`. The proofs about dual tensor categories and the official notion both identify the morphisms
`m ⟶ a' ⊙ₗ n` with the morphisms from `a` to an internal Hom from `m` to `n`. The bijections are
the same, and so are the bijections between the morphisms `a ⊙ₗ m ⟶ n` and `m ⟶ a' ⊙ₗ n` they are
made of.

## Main statements

* `Published2.Links.ModuleCategory.homEquiv_eq_dualHomEquiv`: morphisms out of `a ⊙ₗ m`.
* `Published2.Links.ModuleCategory.ihomTransposeEquiv_eq`: morphisms into an internal Hom.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

namespace Published2.Links.ModuleCategory

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] (a a' : A) [ExactPairing a' a] (m n : M)

/-- The bijections between the morphisms `a ⊙ₗ m ⟶ n` and `m ⟶ a' ⊙ₗ n` agree. -/
theorem homEquiv_eq_dualHomEquiv :
    (TensorCat.actionLeftAdjunction M a' a).homEquiv m n =
      Published2.ModuleCategory.dualHomEquiv a' a m n :=
  Equiv.ext fun _ => (Adjunction.homEquiv_unit ..).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

/-- The bijections between the morphisms `m ⟶ a' ⊙ₗ n` and the morphisms from `a` to the internal
Hom from `m` to `n` agree. -/
theorem ihomTransposeEquiv_eq (ih : ∀ m n : M, TensorCat.InternalHom A m n) :
    TensorCat.ihomTransposeEquiv ih a a' m n =
      Published2.ModuleCategory.internalHomDualEquiv a' a (ih m n) :=
  congrArg (·.symm.trans ((ih m n).homEquiv a)) (homEquiv_eq_dualHomEquiv a a' m n)

end Published2.Links.ModuleCategory
