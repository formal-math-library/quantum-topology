import Canon.Lemmas.LieSuper.SymmetricAlgebra
import Canon.Lemmas.LieSuper.Duflo.Gl11
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A monomial of degree two in the symmetric algebra of `gl(1|1)`

In the symmetric algebra of `gl(1|1)` the product `E ψ⁺` of the central even vector and an odd
vector is not zero: the algebra map to the dual numbers `ℚ[ε]` with `E ↦ 1`, `ψ⁺ ↦ ε` and
`N, ψ⁻ ↦ 0` sends it to `ε`.

* `LieSuper.gl11ToDual`: the algebra map from `S(gl(1|1))` to the dual numbers.
* `LieSuper.gl11_ι_E_mul_ι_P_ne_zero`: the product `E ψ⁺` is not zero.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra Duflo

/-- The linear map from `gl(1|1)` over `ℚ` to the dual numbers `ℚ[ε]` that sends a vector with
the coordinates `(e, n, p, q)` to `e + p ε`. -/
noncomputable def gl11CoordToDual : (Fin 4 → ℚ) →ₗ[ℚ] TrivSqZeroExt ℚ ℚ where
  toFun x := TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 2)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

/-- The algebra map from the symmetric algebra of `gl(1|1)` over `ℚ` to the dual numbers `ℚ[ε]`
with `E ↦ 1`, `ψ⁺ ↦ ε` and `N, ψ⁻ ↦ 0`. -/
noncomputable def gl11ToDual : SuperSymmetricAlgebra (gl11 ℚ) →ₐ[ℚ] TrivSqZeroExt ℚ ℚ :=
  UniversalEnveloping.lift
    (g := LieSuperalgebraB.abelian (gl11 ℚ).part (gl11 ℚ).isCompl) gl11CoordToDual (by
      intro i j x y hx hy
      have hb : (LieSuperalgebraB.abelian (gl11 ℚ).part (gl11 ℚ).isCompl).bracket x y = 0 := rfl
      rw [hb, map_zero, add_zero]
      rcases ZMod.two_eq_zero_or_one i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
      · rcases ZMod.two_eq_zero_or_one j with rfl | rfl
        · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, mul_comm]
        · obtain ⟨hx0, -⟩ := mem_gl11_part_one.1 hx
          obtain ⟨hy0, -⟩ := mem_gl11_part_one.1 hy
          change (TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 2)) *
              (TrivSqZeroExt.inl (y 0) + TrivSqZeroExt.inr (y 2)) =
            (-1 : ℚ) ^ ((1 : ZMod 2).val * (1 : ZMod 2).val) •
              ((TrivSqZeroExt.inl (y 0) + TrivSqZeroExt.inr (y 2)) *
                (TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 2)))
          rw [hx0, hy0, TrivSqZeroExt.inl_zero, zero_add, zero_add, TrivSqZeroExt.inr_mul_inr,
            TrivSqZeroExt.inr_mul_inr, smul_zero])

/-- The algebra map to the dual numbers is `(e, n, p, q) ↦ e + p ε` on `gl(1|1)`. -/
theorem gl11ToDual_ι (x : Fin 4 → ℚ) :
    gl11ToDual (SuperSymmetricAlgebra.ι (gl11 ℚ) x) =
      TrivSqZeroExt.inl (x 0) + TrivSqZeroExt.inr (x 2) :=
  UniversalEnveloping.lift_ι _ _ x

/-- In the symmetric algebra of `gl(1|1)` the product `E ψ⁺` is not zero. -/
theorem gl11_ι_E_mul_ι_P_ne_zero :
    SuperSymmetricAlgebra.ι (gl11 ℚ) (gl11E ℚ) * SuperSymmetricAlgebra.ι (gl11 ℚ) (gl11P ℚ)
      ≠ 0 := by
  intro h
  have h1 := congrArg (fun u => TrivSqZeroExt.snd (gl11ToDual u)) h
  simp [gl11ToDual_ι, gl11E, gl11P] at h1

end LieSuper
