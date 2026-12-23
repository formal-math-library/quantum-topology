import Canon.LambdaLattice.PrincipalGraph
import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Published3.LambdaLattice.TwoShift

/-!
# The sign vertex of the λ-lattice of index two

The λ-lattice of index two has one vertex of depth `2`, the class of `1 - e 1`.  Its square is the
base vertex, since `(1 - e 1) * (1 - e 3)` is conjugate to `e 1 * e 3`.

* `Published3.Links.signProjection`: the projection `1 - e 1`.
* `Published3.Links.projectionEquiv_signProjection_mul`: the class of its square.
-/

namespace Published3.Links

open LambdaLattice TracialLattice IndexTwoAlg

/-- The minimal projection `1 - e 1` of the algebra `A 0 2` of the λ-lattice of index two. It is not
in the ideal of `e 1`. -/
noncomputable def signProjection : {p : IndexTwoAlg //
    IsMinimalProjection (indexTwo.alg 0 (2 * 1)) p ∧ p ∉ indexTwo.basicIdeal (2 * 1)} :=
  ⟨1 - jones 1, ⟨sub_mem (one_mem _) (jones_mem_block le_rfl), isStarProjection_one_sub_jones_one,
    one_sub_jones_one_ne_zero, fun x hx => by
      obtain ⟨c, hc⟩ := exists_mul_one_sub_jones_one_eq hx
      exact ⟨c, by rw [mul_assoc, hc, mul_smul_comm,
        isStarProjection_one_sub_jones_one.isIdempotentElem.eq]⟩⟩, by
    have h : indexTwo.basicIdeal (2 * 1) = Submodule.span ℂ {jones 1} :=
      span_block_mul_jones_one_mul
    rw [h]
    exact one_sub_jones_one_notMem_span⟩

/-- In `A 0 4` the product of `1 - e 1` with its 2-shift `1 - e 3` is equivalent to `e 1 * e 3`. -/
theorem projectionEquiv_signProjection_mul :
    ProjectionEquiv (indexTwo.alg 0 4) (indexTwo.e 1 * indexTwo.e 3)
      (signProjection.1 * (twoShift indexTwo)^[1] signProjection.1) := by
  have hS : (twoShift indexTwo)^[1] signProjection.1 = 1 - jones 3 := by
    show twoShift indexTwo (1 - jones 1) = _
    rw [map_sub, map_one]
    exact congrArg (1 - ·) (indexTwo.shift_e le_rfl)
  have h1 : gen 1 * jones 1 = (1 - jones 1) * gen 1 := by
    rw [jones_succ, mul_smul_comm, mul_add, mul_one, sub_mul, one_mul, smul_mul_assoc, add_mul,
      one_mul, gen_mul_gen_succ 0]
    module
  have h3 : gen 1 * jones 3 = (1 - jones 3) * gen 1 := by
    rw [jones_succ, mul_smul_comm, mul_add, mul_one, sub_mul, one_mul, smul_mul_assoc, add_mul,
      one_mul, gen_mul_gen_succ 1]
    module
  have hc : Commute (jones 1) (jones 3) := jones_mul_comm le_rfl le_rfl
  have he := (isStarProjection_jones 1).mul (isStarProjection_jones 3) hc
  have hf := (isStarProjection_jones 1).one_sub.mul (isStarProjection_jones 3).one_sub
    ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc))
  rw [hS]
  refine ⟨gen 1 * (jones 1 * jones 3), mul_mem (gen_mem_block.2 ⟨by omega, by omega⟩)
    (mul_mem (indexTwo.alg_mono _ _ _ _ (by omega) (by omega) (indexTwo.e_mem 1 le_rfl))
      (indexTwo.alg_mono _ _ _ _ (by omega) (by omega) (indexTwo.e_mem 3 (by omega)))), ?_, ?_⟩
  · rw [star_mul, star_gen, he.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (gen 1),
      gen_mul_self, one_mul, he.isIdempotentElem.eq]
    rfl
  · have hv : gen 1 * (jones 1 * jones 3) = (1 - jones 1) * (1 - jones 3) * gen 1 := by
      rw [← mul_assoc, h1, mul_assoc, h3, mul_assoc]
    rw [hv, star_mul, star_gen, hf.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (gen 1),
      gen_mul_self, one_mul, hf.isIdempotentElem.eq]
    rfl

end Published3.Links
