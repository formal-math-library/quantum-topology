/-
The Khovanov differential between the chains of consecutive heights, over a graded ring.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.GradedModule.Free

/-!
# The Khovanov differential on chains of one height

The integer matrix `KhovanovB.differentialCoeff D` of the Khovanov differential is read in a
graded ring and cut into the blocks between the enhanced states of consecutive heights.  The
entries are homogeneous, of the degree by which the degree of the enhanced state drops, and the
product of two consecutive blocks vanishes.

## Main results

* `KhovanovB.intCast_differentialCoeff_mem`: the entry at `x`, `y` is homogeneous of the degree
  of `x` minus the degree of `y`.
* `KhovanovB.vecMul_vecMul_differentialCoeff`: two consecutive blocks compose to zero.
-/

universe u w

namespace KhovanovB

open Diagram

variable {A : Type u} [CommRing A] {D : PD}

/-- For a planar diagram and a graded ring, the coefficient of `y` in the Khovanov differential
of `x` is homogeneous of degree the degree of `x` minus the degree of `y`: it vanishes unless
the two degrees agree, and an integer has degree zero. -/
theorem intCast_differentialCoeff_mem {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℤ → σ) [GradedRing 𝒜] (h : D.IsPlanar) (x y : EnhancedState D) :
    ((differentialCoeff D y x : ℤ) : A) ∈ 𝒜 (x.qDegree - y.qDegree) := by
  unfold differentialCoeff
  by_cases h0 : incidence D x y = 0
  · rw [h0, Int.cast_zero]
    exact zero_mem _
  · rw [(incidence_ne_zero h h0).2, sub_self]
    exact SetLike.intCast_mem_graded 𝒜 _

/-- For a planar diagram the sum over the enhanced states `y` of one height of the products of
the coefficients of `y` in the differential of `x` and of `z` in the differential of `y`
vanishes, when that height is one more than the height of `x`. -/
theorem sum_subtype_differentialCoeff (h : D.IsPlanar) {r : ℤ} (x z : EnhancedState D)
    (hx : x.height + 1 = r) :
    ∑ y : {y : EnhancedState D // y.height = r},
      ((differentialCoeff D y.1 x : ℤ) : A) * ((differentialCoeff D z y.1 : ℤ) : A) = 0 := by
  have h0 := congrArg (Int.cast : ℤ → A) (incidence_comp_self h x z)
  rw [Int.cast_sum, Int.cast_zero] at h0
  rw [← h0, ← Finset.sum_subtype (Finset.univ.filter fun y : EnhancedState D => y.height = r)
      (by simp)
      (fun y => ((differentialCoeff D y x : ℤ) : A) * ((differentialCoeff D z y : ℤ) : A)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold differentialCoeff
  split_ifs with hy
  · rw [Int.cast_mul]
  · have h1 : incidence D x y = 0 := by
      by_contra h1
      exact hy (by rw [(incidence_ne_zero h h1).1, hx])
    rw [h1, zero_mul, Int.cast_zero]

/-- For a planar diagram the block of the Khovanov differential from the height `r₀` to the
height `r₁ = r₀ + 1` followed by the block from the height `r₁` to any height is zero. -/
theorem vecMul_vecMul_differentialCoeff (h : D.IsPlanar) {r₀ r₁ r₂ : ℤ} (h₁ : r₀ + 1 = r₁)
    (f : {x : EnhancedState D // x.height = r₀} → A) :
    Matrix.vecMul (Matrix.vecMul f
        (Matrix.of fun (x : {x : EnhancedState D // x.height = r₀})
          (y : {y : EnhancedState D // y.height = r₁}) =>
            ((differentialCoeff D y.1 x.1 : ℤ) : A)))
      (Matrix.of fun (y : {y : EnhancedState D // y.height = r₁})
        (z : {z : EnhancedState D // z.height = r₂}) =>
          ((differentialCoeff D z.1 y.1 : ℤ) : A)) = 0 := by
  rw [Matrix.vecMul_vecMul]
  have hM : (Matrix.of fun (x : {x : EnhancedState D // x.height = r₀})
        (y : {y : EnhancedState D // y.height = r₁}) =>
          ((differentialCoeff D y.1 x.1 : ℤ) : A)) *
      (Matrix.of fun (y : {y : EnhancedState D // y.height = r₁})
        (z : {z : EnhancedState D // z.height = r₂}) =>
          ((differentialCoeff D z.1 y.1 : ℤ) : A)) = 0 := by
    ext x z
    rw [Matrix.mul_apply]
    exact sum_subtype_differentialCoeff h x.1 z.1 (by rw [x.2, h₁])
  rw [hM, Matrix.vecMul_zero]

end KhovanovB
