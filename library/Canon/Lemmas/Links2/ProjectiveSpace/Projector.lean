import Canon.Published2.ProjectiveSpace.Projector
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Projectors on the points of projective space

## Main results

* `Published2.ProjectiveSpace.projector_mk_mulVec`: the value of the projector on a vector.
* `Published2.ProjectiveSpace.projector_mul_self`: the projector is idempotent.
-/

open Matrix
open scoped LinearAlgebra.Projectivization ComplexOrder

namespace Published2.ProjectiveSpace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The projector on the line of a vector is the orthogonal projection. -/
theorem projector_mk_mulVec (v : ι → 𝕜) (hv : v ≠ 0) (w : ι → 𝕜) :
    projector (.mk 𝕜 v hv) *ᵥ w = ((star v ⬝ᵥ w) / (star v ⬝ᵥ v)) • v := by
  have h : projector (.mk 𝕜 v hv) = (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v) := rfl
  rw [h, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_eq_inv_mul]

/-- The projector on the line of a vector fixes it. -/
theorem projector_mk_mulVec_self (v : ι → 𝕜) (hv : v ≠ 0) :
    projector (.mk 𝕜 v hv) *ᵥ v = v := by
  rw [projector_mk_mulVec, div_self (dotProduct_star_self_eq_zero.not.2 hv), one_smul]

/-- The projectors are idempotent. -/
theorem projector_mul_self (p : ℙ 𝕜 (ι → 𝕜)) : projector p * projector p = projector p := by
  induction p with | h v hv
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, projector_mk_mulVec v hv (Pi.single i 1), mulVec_smul,
    projector_mk_mulVec_self]

end Published2.ProjectiveSpace
