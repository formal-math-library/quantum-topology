import Canon.Lemmas.TensorCat.GroupTheoretical.StabilizerAlgebra
import Canon.Published.ModuleCategory.Stabilizer

/-!
# The stabilizer of an object of a module category over `Vec_G^ω`

For an object `m` of a right module category over the category `Vec_G^ω` of graded vector spaces,
the elements `g` of `G` with `m ⊗ δ_g ≅ m` form a subgroup of `G`. It is defined twice.

## Main results

* `Published.Links.Stabilizer.stabilizer_eq`: the two subgroups are equal.
-/

namespace Published.Links.Stabilizer

open CategoryTheory MonoidalCategory

universe u

/-- The subgroups `TensorCat.RightAction.stabilizer` and `Published.ModuleCategory.stabilizer` are
equal, for every object `m` of a right module category over `Vec_G^ω`. -/
theorem stabilizer_eq {k : Type u} [Field k] {G : Type} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {M : Type*} [Category* M]
    [MonoidalRightAction (TensorCat.VecG k ω) M] (m : M) :
    TensorCat.RightAction.stabilizer k ω m = ModuleCategory.stabilizer ω m :=
  rfl

end Published.Links.Stabilizer
