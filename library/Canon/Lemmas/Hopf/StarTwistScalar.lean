/-
A twist equivalence of the ground field with a scalar twist.
-/
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.Analysis.Complex.Basic

/-!
# Scalar twists of the ground field

The field `ℂ`, with `R = 1 ⊗ 1` and `v = 1`, is a ribbon Hopf `*`-algebra. For a complex number
`c` with `c* c = 1` the identity of `ℂ` together with the twist `F = c ⊗ 1` is a twist
equivalence of it with itself, `HopfAlgebra.StarTwistEquiv.scalar`. Its twist is not its own
inverse unless `c = ±1`, which makes it a model in which the twist and its inverse can be told
apart.
-/

open TensorProduct

namespace HopfAlgebra.StarTwistEquiv

/-- `c ⊗ c* = 1 ⊗ 1` in `ℂ ⊗ ℂ` when `c* c = 1`. -/
theorem tmul_star_eq_one {c : ℂ} (hc : star c * c = 1) : c ⊗ₜ[ℂ] star c = (1 : ℂ ⊗[ℂ] ℂ) :=
  calc c ⊗ₜ[ℂ] star c = (c • (1 : ℂ)) ⊗ₜ[ℂ] star c := by rw [smul_eq_mul, mul_one]
    _ = (1 : ℂ) ⊗ₜ[ℂ] (c • star c) := TensorProduct.smul_tmul c 1 (star c)
    _ = 1 := by rw [smul_eq_mul, mul_comm, hc, Algebra.TensorProduct.one_def]

/-- The twist equivalence of `(ℂ, 1 ⊗ 1, 1)` with itself given by the identity and the twist
`F = c ⊗ 1`, for a complex number `c` with `c* c = 1`. -/
noncomputable def scalar (c : ℂ) (hc : star c * c = 1) :
    StarTwistEquiv (1 : ℂ ⊗[ℂ] ℂ) 1 (1 : ℂ ⊗[ℂ] ℂ) 1 where
  toAlgEquiv := AlgEquiv.refl
  map_star _ := rfl
  twist := c ⊗ₜ[ℂ] 1
  tensorStar_twist_mul := by
    change TensorProduct.comm ℂ ℂ ℂ (star (c ⊗ₜ[ℂ] (1 : ℂ))) * c ⊗ₜ[ℂ] (1 : ℂ) = 1
    rw [TensorProduct.star_tmul, TensorProduct.comm_tmul, star_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tmul_star_eq_one hc]
  twist_mul_tensorStar := by
    change c ⊗ₜ[ℂ] (1 : ℂ) * TensorProduct.comm ℂ ℂ ℂ (star (c ⊗ₜ[ℂ] (1 : ℂ))) = 1
    rw [TensorProduct.star_tmul, TensorProduct.comm_tmul, star_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, tmul_star_eq_one hc]
  counit_apply _ := rfl
  antipode_apply _ := rfl
  comul_apply x := by
    rw [mul_comm]
    congr 1
  map_rMatrix := by
    rw [map_one, mul_one, one_mul, TensorProduct.comm_tmul]
    have h : ∀ a : ℂ, (1 : ℂ) ⊗ₜ[ℂ] a = a ⊗ₜ[ℂ] (1 : ℂ) := fun a => by
      rw [← mul_one a, ← smul_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact h c
  map_ribbon := rfl

/-- The twist of the equivalence `scalar c hc` is `c ⊗ₜ 1`. -/
@[simp]
theorem scalar_twist (c : ℂ) (hc : star c * c = 1) : (scalar c hc).twist = c ⊗ₜ[ℂ] 1 := rfl

/-- The algebra equivalence underlying `scalar c hc` is the identity. -/
@[simp]
theorem scalar_toAlgEquiv (c : ℂ) (hc : star c * c = 1) :
    (scalar c hc).toAlgEquiv = AlgEquiv.refl := rfl

end HopfAlgebra.StarTwistEquiv
