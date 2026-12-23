/-
Local modules as a full monoidal subcategory of right modules: two constructions agree.
-/
import Canon.Published.LocalModule.MonoidalInclusion
import Canon.TensorCat.RightModule.Inclusion

/-!
# Local modules as a full monoidal subcategory of right modules

The inclusion of the local modules over an algebra `A` into its right modules is full and faithful,
and strict monoidal if `A` is commutative.  Both structures are constructed twice, for the functors
`TensorCat.LocalMod.toRightMod` and `Published.LocalModule.inclusion`.  The functors are equal, and
so are the structures.

## Main results

* `Published.Links.LocalModule.toRightModFullyFaithful_eq`: the inverse bijections on morphisms.
* `Published.Links.LocalModule.toRightModCore_eq`: the strict monoidal structures.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published.Links.LocalModule

open Published.LocalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `TensorCat.LocalMod.toRightModFullyFaithful` agrees with
`Published.LocalModule.inclusionFullyFaithful`: the inclusion of the local modules in the right
modules is the same functor, with the same inverse bijections on morphisms. -/
theorem toRightModFullyFaithful_eq (A : C) [MonObj A] :
    LocalMod.toRightModFullyFaithful A = inclusionFullyFaithful A :=
  rfl

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- `TensorCat.LocalMod.toRightModCore` agrees with `Published.LocalModule.inclusionMonoidal`: the
comparison isomorphisms of the two monoidal structures on the inclusion of the local modules in the
right modules are the same. -/
theorem toRightModCore_eq (A : C) [MonObj A] [IsCommMonObj A] :
    (LocalMod.toRightModCore : (LocalMod.toRightMod A).CoreMonoidal) = inclusionMonoidal A :=
  rfl

end Published.Links.LocalModule
