import Canon.Lemmas.TensorCat.GroupTheoretical.StabilizerCochain
import Canon.Published.VecG.ModuleCochain

/-!
# The 2-cochain of an object of a module category, in two versions

`TensorCat.RightAction.IsStableCochain` and `Published.VecG.IsModuleCochain` both say that a
2-cochain `ψ` on a subgroup `L` of `G` belongs to an object `m` of a right module category over
`Vec_G^ω`: there are isomorphisms `m ⊗ δ_a ≅ m` for the elements `a` of `L`, and their composites
along `δ_a ⊗ δ_b` are `ψ a b` times the isomorphisms for `a b`. The two conditions are equivalent.

## Main results

* `Published.Links.ModuleCochain.isStableCochain_iff`: the two conditions are equivalent.
-/

namespace Published.Links.ModuleCochain

open CategoryTheory MonoidalCategory TensorCat

universe u v w w'

/-- **The cochains of an object agree.** For every object `m` of a right module category over
`Vec_G^ω` and every subgroup `L` of `G`, the cochains `ψ` on `L` that belong to `m` are the same for
`TensorCat.RightAction.IsStableCochain` and for `Published.VecG.IsModuleCochain`. -/
theorem isStableCochain_iff {k : Type u} [Field k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {M : Type w} [Category.{w'} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (VecG k ω) M] (L : Subgroup G) (ψ : L → L → kˣ) (m : M) :
    RightAction.IsStableCochain (ω := ω) m L ψ ↔ VecG.IsModuleCochain ω L ψ m :=
  Iff.rfl

end Published.Links.ModuleCochain
