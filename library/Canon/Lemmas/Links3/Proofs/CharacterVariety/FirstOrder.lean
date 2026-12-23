import Canon.Lemmas.LinearAlgebraicGroup.SpecialLinear
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Cocycle
import Canon.Published3.CharacterVariety.FirstOrderDeformation

/-!
# First-order deformations of representations in two by two matrices

The proofs about tangent vectors at a character have their own traceless cocycles of a
representation `ρ` in `SL(2, ℂ)`, as functions to the matrices, and their own representation
`(1 + ε u) ρ` over the dual numbers. Both are the official ones for the algebraic group `SL(2, ℂ)`.

## Main definitions and results

* `Published3.Links.CharacterCocycles.cocycleEquiv`: the cocycles are the official ones.
* `Published3.Links.CharacterCocycles.tangentRep_eq`: the representations over the dual numbers are
  equal.
-/

open Canon.CharacterVariety.Tangent
open LinearAlgebraicGroup Matrix
open SpecialLinearGroup (toGL)
open scoped MatrixGroups

namespace Published3.Links.CharacterCocycles

variable {π : Type*} [Group π]

/-- The traceless cocycles of a representation in `SL(2, ℂ)`, function by function, are the official
ones. -/
def cocycleEquiv (ρ : π →* SL(2, ℂ)) :
    cocycles ρ ≃ₗ[ℂ] adjointCocycles (toGL.rangeRestrict.comp ρ) where
  toFun u := ⟨fun g => ⟨u.1 g, lieAlgebra_range_toGL.ge (u.2.1 g)⟩, fun g h => by
    change u.1 (g * h) = u.1 g + (ρ g).1 * u.1 h * (ρ g)⁻¹.1
    simpa only [adjointAction_apply] using u.2.2 g h⟩
  invFun u := ⟨fun g => (u.1 g).1, fun g => lieAlgebra_range_toGL.le (u.1 g).2, fun g h => by
    rw [adjointAction_apply]
    exact u.2 g h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_cocycleEquiv (ρ : π →* SL(2, ℂ)) (u : cocycles ρ) (g : π) :
    ((cocycleEquiv ρ u).1 g).1 = u.1 g :=
  rfl

/-- **The two representations over the dual numbers of a cocycle are equal.** -/
theorem tangentRep_eq {ρ : π →* SL(2, ℂ)} (u : cocycles ρ) :
    toGL.comp (tangentRep u.2) =
      (dualNumberPoints _).subtype.comp (firstOrderDeformation (cocycleEquiv ρ u)) := by
  refine MonoidHom.ext fun g => Units.ext (congrArg (· * _) (Matrix.ext fun i j => ?_))
  rw [Canon.CharacterVariety.Relator.coe_tangentOne]
  ext <;> simp [Matrix.one_apply, apply_ite, TrivSqZeroExt.algebraMap_eq_inl]

end Published3.Links.CharacterCocycles
