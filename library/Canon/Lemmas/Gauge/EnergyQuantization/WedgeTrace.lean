/-
The trace of the square of a two-form on four vectors.
-/
import Canon.Lemmas.Gauge.EnergyQuantization.ChernSimons
import Canon.Lemmas.Manifold.WedgeAt

/-!
# The trace of a wedge product of two-forms

The value on four vectors of `τ (f ∧ f)` for a two-form `f` with values in a normed algebra, in
the antisymmetrisation of `Gauge.EnergyQuantization.alt4`.
-/

open Gauge.CurvatureEstimates (Space)
open Gauge.EnergyQuantization

namespace Gauge

/-- The trace of a wedge product of two two-forms on the standard frame of `ℝ⁴`. -/
theorem map_wedgeAt_two_two {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (τ : 𝔸 →L[ℝ] ℝ)
    (f : Space 4 [⋀^Fin 2]→L[ℝ] 𝔸) (v : Fin (2 + 2) → Space 4) :
    τ (Manifold.wedgeAt f f v) =
      1 / 4 * alt4 fun i j k l => τ (f ![v i, v j] * f ![v k, v l]) := by
  have key := Manifold.sum_perm_four fun t =>
    ((τ (f ![v (t 0), v (t 1)] * f ![v (t 2), v (t 3)]) : ℝ) : ℂ)
  have h2 : ∀ w : Fin 2 → Space 4, f w = f ![w 0, w 1] := fun w => by
    congr 1; funext i; fin_cases i <;> rfl
  have hsum : τ (Manifold.wedgeAt f f v) = 1 / 4 * ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * τ (f ![v (σ 0), v (σ 1)] * f ![v (σ 2), v (σ 3)]) := by
    simp only [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum,
      map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul, h2 (_ ∘ Fin.castAdd 2), h2 (_ ∘ Fin.natAdd 2)]
    norm_num [Nat.factorial]
    rfl
  rw [hsum]
  congr 1
  apply Complex.ofReal_injective
  push_cast
  refine key.trans ?_
  simp only [alt4, alt3]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Matrix.cons_val]
  ring

end Gauge
