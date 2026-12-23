/-
The chains of a planar link diagram as functions on the enhanced states of its code.
-/
import Canon.Bridge.Proofs.LinkHomology.CodeChains

/-!
# The chains of a planar diagram

Khovanov's chains of a planar link diagram are the functions on the enhanced states of its code, up
to the signs between the two cubes.

## Main definitions

* `KhovanovB.planarChains`: the equivalence.

## Main results

* `KhovanovB.khovanovDifferential_planarChains`: the differentials.
* `KhovanovB.pointDot_planarChains`: the dots at the marked points.
-/

open Canon.LinkHomology

noncomputable section

namespace KhovanovB

open Diagram Diagram.PD

variable (R : Type) [CommRing R] (D : Canon.LinkDiagram) (hD : D.IsPlanar)

theorem stateTwist_mul_self (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    (stateTwist _ hD x : R) * stateTwist _ hD x = 1 := by
  rw [← Int.cast_mul, stateTwist, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, Int.cast_one]

/-- The chains of a planar diagram from the functions on the enhanced states of its code. -/
def planarChains :
    (EnhancedState (ofUnoriented D.toUnorientedDiagram hD) → R) ≃ₗ[R] Chains R D where
  toFun f g :=
    (stateTwist _ hD ((generatorEquiv _ hD).symm g) : R) * f ((generatorEquiv _ hD).symm g)
  map_add' f f' := funext fun g => mul_add _ _ _
  map_smul' r f := funext fun g => mul_left_comm _ _ _
  invFun v x := (stateTwist _ hD x : R) * v (generatorEquiv _ hD x)
  left_inv f := funext fun x => by
    dsimp only
    rw [Equiv.symm_apply_apply, ← mul_assoc, stateTwist_mul_self, one_mul]
  right_inv v := funext fun g => by
    dsimp only
    rw [Equiv.apply_symm_apply, ← mul_assoc, stateTwist_mul_self, one_mul]

theorem planarChains_generatorEquiv (f)
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    planarChains R D hD f (generatorEquiv _ hD x) = stateTwist _ hD x * f x := by
  show (_ : R) * _ = _
  rw [Equiv.symm_apply_apply]

/-- **The differentials of the two cubes.** -/
theorem khovanovDifferential_planarChains (f) :
    khovanovDifferential R D (planarChains R D hD f) =
      planarChains R D hD (differential R _ f) := by
  refine funext fun g => ?_
  obtain ⟨y, rfl⟩ := (generatorEquiv _ hD).surjective g
  rw [planarChains_generatorEquiv, differential_apply, Finset.mul_sum]
  simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp (generatorEquiv _ hD)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [planarChains_generatorEquiv, cast_differentialCoeff]
  have h := congrArg (Int.cast : ℤ → R) (differentialCoeff_generatorEquiv _ hD x y)
  push_cast at h
  linear_combination (stateTwist _ hD y * stateTwist _ hD x * f x : R) * h -
    (KhovanovGenerator.differentialCoeff (0 : ℤ) 0 (generatorEquiv _ hD x)
      (generatorEquiv _ hD y) * stateTwist _ hD x * f x : R) * stateTwist_mul_self R D hD y +
    (stateTwist _ hD y * f x * incidence _ x y : R) * stateTwist_mul_self R D hD x

/-- **The dots at the marked points.** -/
theorem pointDot_planarChains (p : MarkedPoint D.toUnorientedDiagram) (f) :
    pointDot R D p (planarChains R D hD f) =
      planarChains R D hD (basepointMap R _ (pointEdge D hD p) f) := by
  refine funext fun g => ?_
  obtain ⟨y, rfl⟩ := (generatorEquiv _ hD).surjective g
  rw [planarChains_generatorEquiv, pointDot_generatorEquiv, planarChains_generatorEquiv,
    basepointMap_apply, mul_ite, mul_zero]
  rfl

end KhovanovB

end
