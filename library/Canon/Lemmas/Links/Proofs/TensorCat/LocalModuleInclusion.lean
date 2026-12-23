import Canon.Published.LocalModule.Inclusion
import Canon.TensorCat.RightModule.Local

/-!
# The inclusion of local modules into right modules

The inclusion of the local modules over an algebra in a braided monoidal category into all right
modules is defined twice, as `TensorCat.LocalMod.toRightMod` and as
`Published.LocalModule.inclusion`. The two functors are equal.

## Main results

* `Published.Links.LocalModuleInclusion.toRightMod_eq`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.Links.LocalModuleInclusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `TensorCat.LocalMod.toRightMod` is `Published.LocalModule.inclusion`: for every algebra in a
braided monoidal category, the two inclusions of the local modules into the right modules are the
same functor. -/
theorem toRightMod_eq (A : C) [MonObj A] :
    TensorCat.LocalMod.toRightMod A = Published.LocalModule.inclusion A :=
  rfl

end Published.Links.LocalModuleInclusion
