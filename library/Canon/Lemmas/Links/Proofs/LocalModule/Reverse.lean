/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.Condensation.LocalModRev
import Canon.Published.LocalModule.Reverse

/-!
# Local modules for the reversed braiding

A local module over a commutative algebra `A` of a braided monoidal category is a local module for
the reversed braiding too, and this identification is a braided equivalence. It is constructed
twice, as the functor `TensorCat.LocalMod.toRev` and as `Published.LocalModule.reverse`. The two
functors are equal, and so are their braided structures.

## Main results

* `Published.Links.LocalModuleReverse.toRev_eq`: the functors are equal.
* `Published.Links.LocalModuleReverse.toRevBraided_eq`: the braided structures are equal.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published.Links.LocalModuleReverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The functor `TensorCat.LocalMod.toRev`, which reads a local module as a local module for the
reversed braiding, is `Published.LocalModule.reverse`. -/
theorem toRev_eq (A : C) [MonObj A] : LocalMod.toRev A = LocalModule.reverse A := rfl

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] LocalModule.isCommMonObj_reverseBraiding in
/-- The braided structure `TensorCat.LocalMod.toRevBraided` of the functor that reads a local module
as a local module for the reversed braiding is `Published.LocalModule.reverseBraided`. -/
theorem toRevBraided_eq (A : C) [MonObj A] [IsCommMonObj A] :
    LocalMod.toRevBraided (A := A) = LocalModule.reverseBraided A := by
  let _ := reverseBraiding (LocalMod A)
  refine Functor.Braided.toMonoidal_injective (LocalMod.toRev A)
    (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_))
  · apply LocalMod.hom_ext
    change 𝟙 A = (λ_ A).inv ≫ MonObj.one ▷ A ≫ MonObj.mul
    simp
  · funext M N
    apply LocalMod.hom_ext
    rw [← cancel_epi (LocalMod.tensorπ ((LocalMod.toRev A).obj M) ((LocalMod.toRev A).obj N))]
    exact (LocalMod.tensorπ_toRevTensorIso M N).trans
      (@LocalModule.IsLaxLift.tensorπ_tensorIso C _ _ (reverseBraiding C) A _ (LocalMod A) _ _ _ _ _
        _ (LocalModule.reverse A) _ LocalModule.isLaxLift_reverse M N).symm

end Published.Links.LocalModuleReverse
