/-
A turn of the lens space `L(3, 1)` that carries complex conjugation to the involution of the
covering of the trefoil.
-/
import Canon.Lemmas.Manifold3.LensSpace.TrefoilCover

/-!
# Complex conjugation on `L(3, 1)` and the trefoil

The map `(z, w) ↦ (z + iw, z - iw) / √2` of the unit sphere of `ℂ²` carries the involution
`(z, w) ↦ (z̄, w̄)` to `(z, w) ↦ (w̄, z̄)`.  It is complex linear, so it maps `L(3, 1)` to itself.

## Main results

* `Manifold3.TrefoilCover.lensTurn`: the homeomorphism of `L(3, 1)`.
* `Manifold3.TrefoilCover.lensTurn_conj`: it carries complex conjugation to the involution of the
  covering of the trefoil.
-/

open Metric

noncomputable section

namespace Manifold3.TrefoilCover

/-- The map `(z, w) ↦ (z + iw, z - iw) / √2` of the unit sphere of `ℂ²`. -/
def turn : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  (ComplexSphere.rot 1 ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩).trans hadamard

theorem turn_zero (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (turn x).1 0 = (x.1 0 + Complex.I * x.1 1) / (√2 : ℝ) := by
  change ((1 : Circle) * x.1 0 + Complex.I * x.1 1) / (√2 : ℝ) = _
  rw [Circle.coe_one, one_mul]

theorem turn_one (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (turn x).1 1 = (x.1 0 - Complex.I * x.1 1) / (√2 : ℝ) := by
  change ((1 : Circle) * x.1 0 - Complex.I * x.1 1) / (√2 : ℝ) = _
  rw [Circle.coe_one, one_mul]

theorem turn_rel (x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    lensSetoid 3 1 x y ↔ lensSetoid 3 1 (turn x) (turn y) := by
  refine exists_congr fun k => ?_
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  rw [turn_zero, turn_zero, turn_one, turn_one, one_mul, mul_div_assoc', mul_div_assoc',
    div_left_inj' h0, div_left_inj' h0]
  generalize ((Circle.exp _ ^ k : Circle) : ℂ) = ζ
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 + Complex.I * h2, by linear_combination h1 - Complex.I * h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by linear_combination (h1 + h2) / 2, ?_⟩
    linear_combination (-Complex.I / 2) * (h1 - h2) + (y.1 1 - ζ * x.1 1) * Complex.I_sq

/-- The map `(z, w) ↦ (z + iw, z - iw) / √2` on the lens space `L(3, 1)`. -/
def lensTurn : LensSpace 3 1 ≃ₜ LensSpace 3 1 where
  toEquiv := Quotient.congr turn.toEquiv turn_rel
  continuous_toFun := turn.continuous.quotient_map' fun _ _ => (turn_rel _ _).1
  continuous_invFun := turn.symm.continuous.quotient_map' fun x y h => (turn_rel _ _).2 (by
    simpa using h)

/-- The turn carries complex conjugation to the involution `(z, w) ↦ (w̄, z̄)`. -/
theorem lensTurn_conj {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h0 : y.1 0 = starRingEnd ℂ (x.1 0)) (h1 : y.1 1 = starRingEnd ℂ (x.1 1)) :
    lensTurn (LensSpace.mk 3 1 y) = lensInvolution (lensTurn (LensSpace.mk 3 1 x)) := by
  have key : turn y = involution (turn x) := by
    refine ComplexSphere.ext ?_ ?_
    · rw [involution_zero, turn_zero, turn_one, h0, h1]
      simp
    · rw [involution_one, turn_zero, turn_one, h0, h1]
      simp [sub_eq_add_neg]
  exact congrArg (LensSpace.mk 3 1) key

end Manifold3.TrefoilCover

end
