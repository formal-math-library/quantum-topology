import Canon.Lemmas.FoundationalLemmas.Hochschild.FreeFlat
import Canon.Lemmas.FoundationalLemmas.Hochschild.TwoOddGenerators

/-!
# A ground ring with two odd scalars

The exterior algebra on `i` and `j` is a graded algebra and a graded bimodule over itself, flat
by equations, although `i j ≠ j i`: the sign rules admit it as a ground ring, and in `HH_{0,2}`
the class of `i j` has infinite order.
-/

open Algebra Algebra.GradedHochschildHomology FoundationalLemmas.HochschildKoszul

namespace FoundationalLemmas.TwoOddGenerators

attribute [local instance] gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- Over the exterior algebra on `i` and `j` as the ground ring the hypotheses of the Hochschild
homology can be met, and in `HH_{0,2}` the class of `i j` has infinite order. -/
theorem exists_zsmul_classOf_i_j_ne_zero_self
    [SetLike.GradedSMul (opGrading extGrading) extGrading] :
    ∃ hR hA hM hflat, ∀ c : ℤ, c ≠ 0 →
      c • classOf extGrading extGrading extGrading hR hA hM hflat 0 2
        ⟨(⟨0, 0, 0, 1⟩ : Ext2), i_mul_j_mem_extGrading.2.2.2⟩ ≠ 0 := by
  refine ⟨extGrading_comm, fun i j r a hr ha => ?_, fun i j r m hr hm => ?_,
    isFlatByEquations_self Ext2, fun c hc h => ?_⟩
  · rw [smul_eq_mul, smul_eq_mul, mul_one, extGrading_comm ha hr, mul_comm j i]
  · rw [smul_eq_mul, smul_eq_mul, mul_one, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact extGrading_comm hr hm
  · rw [← map_zsmul] at h
    have h1 := (classOf_zero_bijective _ _ _ _ extGrading_comm 2).1 (h.trans (map_zero _).symm)
    have h2 : c • (⟨0, 0, 0, 1⟩ : Ext2) = 0 := congrArg Subtype.val h1
    exact hc (by simpa using congrArg QuaternionAlgebra.imK h2)

end FoundationalLemmas.TwoOddGenerators
