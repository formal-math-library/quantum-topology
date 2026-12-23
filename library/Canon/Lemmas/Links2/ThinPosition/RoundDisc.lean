/-
The two halves of the disc of a round circle in a vertical plane, thickened.
-/
import Canon.Lemmas.Kontsevich.MorseLinks
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The disc of a round circle

The unit disc of a vertical plane of `ℝ³` is bounded by the round circle.  Linear maps place the plane of
complex numbers there, upright or upside down.

## Main definitions and results

* `Published2.ThinPosition.RoundDisc.thickening σ`: the plane of complex numbers with its normal
  direction, placed in `ℝ³`.
* `Published2.ThinPosition.RoundDisc.thickening_mem_carrier_iff`: the disc meets the circle in its rim.
-/

namespace Published2.ThinPosition.RoundDisc

open Set
open scoped Manifold ContDiff

noncomputable section

/-- The linear map that places the plane of complex numbers vertically in `ℝ³`, upright for `σ = 1` and
upside down for `σ = -1`. -/
def place (σ : ℤˣ) : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.2, (σ : ℤ) * p.1.im]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [mul_left_comm]
      invFun := fun x => (⟨x 0, (σ : ℤ) * x 2⟩, x 1)
      left_inv := fun p => by
        obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
      right_inv := fun x => by
        ext i
        obtain rfl | rfl := Int.units_eq_one_or σ <;> fin_cases i <;> simp }

/-- The thickening of the upper or of the lower half of the unit disc of a vertical plane. -/
def thickening (σ : ℤˣ) : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)
    (EuclideanSpace ℝ (Fin 3)) ∞ :=
  (place σ).toDiffeomorph.toPartialDiffeomorph

theorem thickening_apply (σ : ℤˣ) (p : ℂ × ℝ) :
    thickening σ p = !₂[p.1.re, p.2, (σ : ℤ) * p.1.im] := rfl

/-- The unit disc of the vertical plane meets the round circle in its rim. -/
theorem thickening_mem_carrier_iff (σ : ℤˣ) (z : ℂ) :
    thickening σ (z, 0) ∈ Kontsevich.roundUnknot.carrier ↔ ‖z‖ = 1 := by
  have hσ : (((σ : ℤˣ) : ℤ) : ℝ) ^ 2 = 1 := by
    obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
  have h1 : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ Kontsevich.roundUnknot.carrier ↔
      ∃ s, Kontsevich.roundCurve s = x := fun x =>
    ⟨fun hx => (mem_iUnion.1 hx).choose_spec, fun hx => mem_iUnion.2 ⟨0, hx⟩⟩
  rw [h1, thickening_apply, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
  constructor
  · rintro ⟨s, hs⟩
    have h2 : Real.cos s = z.re := congrFun (congrArg WithLp.ofLp hs) 0
    have h3 : Real.sin s = (σ : ℤ) * z.im := congrFun (congrArg WithLp.ofLp hs) 2
    have h4 := Real.sin_sq_add_cos_sq s
    rw [h2, h3, mul_pow, hσ, one_mul] at h4
    rw [add_comm]
    exact h4
  · intro hz
    have h2 : ‖(⟨z.re, (σ : ℤ) * z.im⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one, mul_pow, hσ, one_mul]
      exact hz
    refine ⟨Complex.arg ⟨z.re, (σ : ℤ) * z.im⟩, ?_⟩
    have h3 := Complex.norm_mul_cos_arg ⟨z.re, (σ : ℤ) * z.im⟩
    have h4 := Complex.norm_mul_sin_arg ⟨z.re, (σ : ℤ) * z.im⟩
    rw [h2, one_mul] at h3 h4
    simp only [Kontsevich.roundCurve, h3, h4]

end

end Published2.ThinPosition.RoundDisc
