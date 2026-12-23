import Mathlib.Algebra.Ring.Invertible
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairings with the images of the two halves of a pure tensor

Let `2` be invertible. For a pure tensor `x ⊗ y` of `M ⊗ M`, linear maps `P Q : M → N` and
linear forms `ξ`, `η` on `N`, the pairing of `ξ ⊗ η` with the image under `P ⊗ Q` of the
symmetric half `½ (x ⊗ y + y ⊗ x)` is `½ (ξ(P x) η(Q y) + ξ(P y) η(Q x))`, and likewise with a
minus sign for the antisymmetric half `½ (x ⊗ y - y ⊗ x)`.
-/

open scoped TensorProduct

namespace TensorProduct

variable {R M N : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The pairing of `ξ ⊗ η` with the image under `P ⊗ Q` of the symmetric half of `x ⊗ y`. -/
theorem dualDistrib_map_half_add (P Q : M →ₗ[R] N) (ξ η : Module.Dual R N) {x y : M}
    {px py qx qy : N} (hpx : P x = px) (hpy : P y = py) (hqx : Q x = qx) (hqy : Q y = qy) :
    dualDistrib R N N (ξ ⊗ₜ[R] η)
        (map P Q ((⅟2 : R) • (x ⊗ₜ[R] y + TensorProduct.comm R M M (x ⊗ₜ[R] y)))) =
      ⅟2 * (ξ px * η qy + ξ py * η qx) := by
  subst hpx hpy hqx hqy
  simp only [comm_tmul, map_smul, map_add, map_tmul, dualDistrib_apply, smul_eq_mul]

/-- The pairing of `ξ ⊗ η` with the image under `P ⊗ Q` of the antisymmetric half of `x ⊗ y`. -/
theorem dualDistrib_map_half_sub (P Q : M →ₗ[R] N) (ξ η : Module.Dual R N) {x y : M}
    {px py qx qy : N} (hpx : P x = px) (hpy : P y = py) (hqx : Q x = qx) (hqy : Q y = qy) :
    dualDistrib R N N (ξ ⊗ₜ[R] η)
        (map P Q ((⅟2 : R) • (x ⊗ₜ[R] y - TensorProduct.comm R M M (x ⊗ₜ[R] y)))) =
      ⅟2 * (ξ px * η qy - ξ py * η qx) := by
  subst hpx hpy hqx hqy
  simp only [comm_tmul, map_smul, map_sub, map_tmul, dualDistrib_apply, smul_eq_mul]

end TensorProduct
