/-
The feet of the standard 1-handle are images of the half-space under diffeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Dumbbell

/-!
# The feet of the standard 1-handle

The maps `modelFoot b` of the half-space of dimension four are affine diffeomorphisms.

## Main definitions

* `FurtherNotions.RelativeHandlebody.modelFootDiffeomorph`: `modelFoot b` as a diffeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The map `modelFoot b` of the half-space of dimension four is a diffeomorphism. -/
def modelFootDiffeomorph (b : Bool) :
    EuclideanHalfSpace 4 ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ EuclideanHalfSpace 4 where
  toFun := modelFoot b
  invFun x := ⟨!₂[15 / 8 * x.1 0, 17 / 8 - 15 / 8 * ((if b then 1 else -1) * x.1 1),
    15 / 8 * x.1 2, 15 / 8 * x.1 3], mul_nonneg (by norm_num) x.2⟩
  left_inv x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    cases b <;> fin_cases i <;> simp [modelFoot] <;> ring
  right_inv x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    cases b <;> fin_cases i <;> simp [modelFoot] <;> ring
  contMDiff_toFun x := contMDiffAt_of_ambient (F := fun y => !₂[8 / 15 * y 0,
    (if b then 1 else -1) * (17 / 15 - 8 / 15 * y 1), 8 / 15 * y 2, 8 / 15 * y 3])
    (contDiffAt_euclidean.2 fun i => by cases b <;> fin_cases i <;> simp <;> fun_prop)
    (.of_forall fun _ => rfl)
  contMDiff_invFun x := contMDiffAt_of_ambient (F := fun y => !₂[15 / 8 * y 0,
    17 / 8 - 15 / 8 * ((if b then 1 else -1) * y 1), 15 / 8 * y 2, 15 / 8 * y 3])
    (contDiffAt_euclidean.2 fun i => by cases b <;> fin_cases i <;> simp <;> fun_prop)
    (.of_forall fun _ => rfl)

/-- The diffeomorphism is the foot of the standard 1-handle. -/
@[simp] theorem modelFootDiffeomorph_apply (b : Bool) (v : EuclideanHalfSpace 4) :
    modelFootDiffeomorph b v = modelFoot b v :=
  rfl

end FurtherNotions.RelativeHandlebody

end
