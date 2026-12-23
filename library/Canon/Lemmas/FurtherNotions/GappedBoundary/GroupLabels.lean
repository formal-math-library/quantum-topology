/-
Labels in a group on a lattice with a boundary: the module category and its unitary structure.
-/
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.TensorCat.CStarModule

/-!
# Labels in a group

The vector spaces graded by a finite group `H` act on those graded by a group `G` through a
homomorphism `φ : H → G`: the labels of a lattice with a boundary are elements of `H` in the bulk
and of `G` at the boundary.

* `FurtherNotions.GappedBoundary.isModuleCategory_pushforward`: this is a module category.
* `FurtherNotions.GappedBoundary.isCStarFusion_vecG`: graded vector spaces are a C*-fusion category.
* `FurtherNotions.GappedBoundary.isCStarModuleCategory_pushforward`: for a finite group `G` the module
  category is a C*-module category.
-/

namespace FurtherNotions.GappedBoundary

open CategoryTheory MonoidalCategory TensorCat VecG groupCohomology

variable {G H : Type} [Group G] [Group H] [Finite H] {ω : mulCocycles₃ G ℂˣ}
  {ωH : mulCocycles₃ H ℂˣ}

/-- The vector spaces graded by `G` are a module category over those graded by a finite group `H`,
which act through a homomorphism from `H` to `G`. -/
theorem isModuleCategory_pushforward (φ : CocycleHom ωH ω) :
    IsModuleCategory ℂ (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
  have : IsLocallyFinite ℂ (VecG ℂ ωH) := isTensor.toIsLocallyFinite
  have : IsLocallyFinite ℂ (RestrictAlong (pushforward φ) (VecG ℂ ω)) := isTensor.toIsLocallyFinite
  isModuleCategory_of_isSemisimple ℂ _ _

omit [Finite H] in
/-- The spaces of one degree are simple objects of this module category. -/
theorem simple_single_pushforward (φ : CocycleHom ωH ω) (g : G) :
    Simple (C := RestrictAlong (pushforward φ) (VecG ℂ ω)) (single ℂ ω g) :=
  single_simple g

/-- For a finite group and a 3-cocycle with values of absolute value one, graded vector spaces are a
C*-fusion category. -/
theorem isCStarFusion_vecG [IsUnitaryCocycle ωH] : IsCStarFusion (VecG ℂ ωH) :=
  { isUnitaryFusion with cstarPositive := isCStarPositive ωH }

attribute [local instance] isCStarFusion_vecG

/-- For finite groups and 3-cocycles with values of absolute value one, the vector spaces graded by
`G` are a C*-module category over those graded by `H`. -/
theorem isCStarModuleCategory_pushforward [Finite G] [IsUnitaryCocycle ω] [IsUnitaryCocycle ωH]
    (φ : CocycleHom ωH ω) :
    IsCStarModuleCategory (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω)) where
  toIsModuleCategory := isModuleCategory_pushforward φ
  finite_semisimple := ⟨inferInstanceAs (IsFiniteAbelian ℂ (VecG ℂ ω)), isSemisimple ω⟩
  eq_zero_of_dagger_comp_self f h := eq_zero_of_adjoint_comp_self (ω := ω) f h
  cstarPositive := isCStarPositive ω
  dagger_actionHom := RestrictAlong.dagger_actionHom (fun _ _ _ => rfl)
    IsUnitaryFusion.dagger_tensorHom
  dagger_actionAssocIso := RestrictAlong.dagger_actionAssocIso (dagger_μ_pushforward φ)
    IsUnitaryFusion.dagger_tensorHom IsUnitaryFusion.dagger_associator
  dagger_actionUnitIso := RestrictAlong.dagger_actionUnitIso (dagger_ε_pushforward φ)
    IsUnitaryFusion.dagger_tensorHom IsUnitaryFusion.dagger_leftUnitor

end FurtherNotions.GappedBoundary
