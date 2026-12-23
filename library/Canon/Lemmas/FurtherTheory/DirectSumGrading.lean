import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Internal

/-!
# The summands of a direct sum as a grading

In a direct sum the images of the summands decompose it internally, and when the summands form
a graded algebra the product of two such images lies in the image of the summand of the sum of
the indices.

## Main results

* `FurtherTheory.isInternal_range_lof`: the images of the summands decompose the sum.
* `FurtherTheory.gradedMonoid_range_lof`: they contain the unit in degree zero and multiply by
  adding degrees.
-/

open DirectSum

namespace FurtherTheory

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (M : ι → Type*)
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- A direct sum of modules is the internal direct sum of the images of its summands. -/
theorem isInternal_range_lof :
    DirectSum.IsInternal fun i => LinearMap.range (DirectSum.lof R ι M i) := by
  let P := fun i => LinearMap.range (DirectSum.lof R ι M i)
  let f : (⨁ i, M i) →ₗ[R] ⨁ i, P i := DirectSum.toModule R ι _ fun i =>
    (DirectSum.lof R ι (fun j => P j) i).comp (DirectSum.lof R ι M i).rangeRestrict
  refine (DirectSum.Decomposition.ofLinearMap P f ?_ ?_).isInternal
  · refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun a => ?_
    simp [f, P, DirectSum.coeLinearMap_lof]
  · refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun a => ?_
    obtain ⟨a, b, rfl⟩ := a
    simp [f, P]
    rfl

variable [AddMonoid ι] [DirectSum.GSemiring M]

/-- In the direct sum of a graded algebra the images of the summands contain the unit in degree
zero, and a product of two of them lies in that of the sum of the degrees. -/
theorem gradedMonoid_range_lof :
    SetLike.GradedMonoid fun i => LinearMap.range (DirectSum.lof R ι M i) where
  one_mem := ⟨GradedMonoid.GOne.one, DirectSum.lof_eq_of R ι M 0 _⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨GradedMonoid.GMul.mul a b, ?_⟩
    simp only [DirectSum.lof_eq_of]
    exact (DirectSum.of_mul_of a b).symm

end FurtherTheory
