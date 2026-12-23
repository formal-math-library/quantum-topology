import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotExterior
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Filling the exterior of the unknot along its longitude

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`, and the longitude of the tube is the curve `u ↦ (u, 1)/√2`.

The radial tube is the standard tube `Knot.SphereTube.tube 0` of the great circle, the map
`(t, w) ↦ (e^{it}, w)/√(1 + |w|²)`:

* `FurtherProofs.DInvariant.Surgery.Unknot.openTube_tube_zero`,
  `FurtherProofs.DInvariant.Surgery.Unknot.exterior_tube_zero`,
  `FurtherProofs.DInvariant.Surgery.Unknot.boundaryTorus_tube_zero`: its open tube is the set `x₂²
  + x₃² < 1/2`, its exterior the set `x₂² + x₃² ≥ 1/2`, and its boundary torus the set `x₂² + x₃² =
  1/2`. -/

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- The standard tube of the great circle in `Knot.SphereTube` is the radial tube of this
folder: `(t, w) ↦ (e^{it}, w)/√(1 + |w|²)`. -/
lemma tubeMap_zero_eq (t : ℝ) (w : ℂ) :
    Knot.SphereTube.tubeMap 0 (t, w) = tubeFun (Circle.exp t) w := by
  have hrho : Knot.SphereTube.rho (t, w) = hyp w := by
    unfold Knot.SphereTube.rho hyp
    rw [nsq_eq_norm_sq]
  have htw : Knot.SphereTube.twist 0 (t, w) = w := by
    simp [Knot.SphereTube.twist]
  apply Subtype.ext
  rw [Knot.SphereTube.coe_tubeMap]
  ext i
  fin_cases i
  · show Knot.SphereTube.tubeFun 0 (t, w) 0 = ((Circle.exp t : Circle) : ℂ).re / hyp w
    rw [Knot.SphereTube.tubeFun_apply_zero, hrho, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 1 = ((Circle.exp t : Circle) : ℂ).im / hyp w
    rw [Knot.SphereTube.tubeFun_apply_one, hrho, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 2 = w.re / hyp w
    rw [Knot.SphereTube.tubeFun_apply_two, hrho, htw]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 3 = w.im / hyp w
    rw [Knot.SphereTube.tubeFun_apply_three, hrho, htw]
    ring

/-- The open tube of the standard tube of the great circle is the set `x₂² + x₃² < 1/2`. -/
lemma openTube_tube_zero :
    (Knot.SphereTube.tube 0).openTube = {y | y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2} := by
  ext y
  simp only [Knot.Tube.openTube, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, mem_ball_zero_iff, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨_, t, w, hw, rfl⟩
    show (Knot.SphereTube.tubeMap 0 (t, w)).1 2 ^ 2 + (Knot.SphereTube.tubeMap 0 (t, w)).1 3 ^ 2
      < 1 / 2
    rw [tubeMap_zero_eq]
    exact (tubeFun_radSq_lt_iff _ _).2 hw
  · intro hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_trans hy (by norm_num))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨0, t, w, (tubeFun_radSq_lt_iff _ _).1 hy, tubeMap_zero_eq t w⟩

/-- The exterior of the standard tube of the great circle is the set `x₂² + x₃² ≥ 1/2`. -/
lemma exterior_tube_zero :
    (Knot.SphereTube.tube 0).exterior = {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  ext y
  simp only [Knot.Tube.exterior, openTube_tube_zero, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

/-- The boundary torus of the standard tube of the great circle is the set
`x₂² + x₃² = 1/2`. -/
lemma boundaryTorus_tube_zero (i : Fin 1) :
    (Knot.SphereTube.tube 0).boundaryTorus i = {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  ext y
  simp only [Knot.Tube.boundaryTorus, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, w, hw, rfl⟩
    show (Knot.SphereTube.tubeMap 0 (t, w)).1 2 ^ 2 + (Knot.SphereTube.tubeMap 0 (t, w)).1 3 ^ 2
      = 1 / 2
    rw [tubeMap_zero_eq]
    exact (tubeFun_radSq_eq_iff _ _).2 hw
  · intro hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_of_eq_of_lt hy (by norm_num))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, w, (tubeFun_radSq_eq_iff _ _).1 hy, tubeMap_zero_eq t w⟩

end FurtherProofs.DInvariant.Surgery.Unknot

end
