/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Generation

/-!
# The vector of the highest root

The square of the bracket with the vector `E` of the highest root commutes with the raising
generators, which generate the Lie algebra from the vector of the lowest root.  So its values are
the multiples `-2 (E, x)` of `E`.

## Main results

* `LieAlgebra.AffineDatum.form_E_E`: the vector is isotropic.
* `LieAlgebra.AffineDatum.E_lie_E_lie`: the square of its bracket.
-/

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] (D : AffineDatum ι g)

/-- The vector of the highest root is isotropic. -/
theorem form_E_E : D.form D.E D.E = 0 := by
  have h := D.form_inv ⁅D.E, D.F⁆ D.E D.E
  rw [theta_lie_E] at h
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_ofNat] at h
  linear_combination h / 4

/-- **The square of the bracket with the vector of the highest root.** -/
theorem E_lie_E_lie [LieAlgebra.IsSimple ℂ g] (x : g) :
    ⁅D.E, ⁅D.E, x⁆⁆ = (-2 * D.form D.E x) • D.E := by
  let T : g →ₗ[ℂ] g := ad ℂ g D.E ∘ₗ ad ℂ g D.E - ((-2 : ℂ) • D.form D.E).smulRight D.E
  have hT : ∀ y, T y = ⁅D.E, ⁅D.E, y⁆⁆ - (-2 * D.form D.E y) • D.E := fun y => rfl
  have he : ∀ (i : ι) (y : g), ⁅D.E, ⁅D.gen.e i, y⁆⁆ = ⁅D.gen.e i, ⁅D.E, y⁆⁆ := fun i y => by
    rw [leibniz_lie, ← lie_skew D.E (D.gen.e i), D.e_lie_E, neg_zero, zero_lie, zero_add]
  have h : LinearMap.ker T = ⊤ := by
    refine eq_top_of_lie_e_mem D.gen D.F_ne_zero D.f_lie_F (a := fun i => -D.mark i)
      (fun i => by rw [D.h_lie_F, neg_smul]) (LinearMap.mem_ker.2 ?_) fun i y hy => ?_
    · rw [hT, ← lie_skew D.E ⁅D.E, D.F⁆, theta_lie_E, D.form_E_F]
      module
    · rw [LinearMap.mem_ker, hT, sub_eq_zero] at hy ⊢
      have h0 : D.form D.E ⁅D.gen.e i, y⁆ = 0 := by
        rw [← neg_eq_zero, ← D.form_inv, D.e_lie_E, map_zero, LinearMap.zero_apply]
      rw [he, he, hy, lie_smul, D.e_lie_E, h0, smul_zero, mul_zero, zero_smul]
  exact sub_eq_zero.1 (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : x ∈ LinearMap.ker T))

end LieAlgebra.AffineDatum
