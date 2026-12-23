import Canon.Lemmas.SharedLemmasB.Proofs.SuperModular

/-!
# Super-modular categories

`TensorCat.IsSuperModular B θ` is a condition on a unitary braided fusion category `B`, whose dagger
is given, with a ribbon structure `θ`.  `Canon.IsSuperModular B` is a condition on a ribbon category
`B`; it asks that a dagger exist, and describes the Müger centre by its simple objects, the unit
object and one fermion.

## Main results

* `Published.Links.SuperModular.isSuperModular_iff`: for a unitary braided fusion category with a
  ribbon structure, the two conditions are equivalent.
* `Published.Links.SuperModular.isSuperModular_iff_exists_dagger`: a ribbon category satisfies the
  second condition exactly when it satisfies the first one for some dagger.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.SuperModular

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B]

/-- A ribbon category satisfies `Canon.IsSuperModular` exactly when it is a fusion category with a
unitary structure for which it satisfies `TensorCat.IsSuperModular`, with its own twist. -/
theorem isSuperModular_iff_exists_dagger [Canon.RibbonCategory B] :
    Canon.IsSuperModular B ↔ ∃ (_ : IsFusion ℂ B) (_ : DaggerCategory B)
      (_ : IsUnitaryBraidedFusion B), TensorCat.IsSuperModular B (otherTwist B) :=
  SharedLemmasB.SuperModular.isSuperModular_iff

/-- **Super-modular categories agree.** A unitary braided fusion category `B` with a ribbon
structure `θ` satisfies `TensorCat.IsSuperModular` exactly when it satisfies
`Canon.IsSuperModular`, as the ribbon category with the twist `θ`. -/
theorem isSuperModular_iff [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryBraidedFusion B]
    {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsRibbon θ) :
    TensorCat.IsSuperModular B θ ↔
      letI := toOtherRibbonCategory θ hθ
      Canon.IsSuperModular B := by
  refine ⟨fun h => h.toOtherSuperModular, fun h => ?_⟩
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨_, _, _, h⟩ := isSuperModular_iff_exists_dagger.mp h
  exact h

end Published.Links.SuperModular
