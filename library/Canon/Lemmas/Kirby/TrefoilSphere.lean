/-
The torus knot `T(3, 2)` of the 3-sphere is knotted.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereTrefoil

/-!
# The torus knot `T(3, 2)` is not a great circle up to homeomorphism

The parametrized torus knot `Knot.torusKnot 3 2` runs along the trefoil curve
`s ↦ (s², s³) / √2` of `Canon.Lemmas.Knot.SphereTrefoil`, so no homeomorphism of the 3-sphere
maps it onto the great circle `Sphere3.greatCircle`, the unknot.
-/

open scoped Manifold
open Metric

namespace Kirby

/-- The torus knot `T(3, 2)` at the parameter `t` is the point of the trefoil curve
`s ↦ (s², s³) / √2` at `s = e^{it}`. -/
theorem torusKnot_three_two_apply (h : Int.gcd 3 2 = 1) (t : ℝ) :
    Knot.torusKnot 3 2 h 0 t = Knot.SphereTrefoil.curve (Circle.exp t) := by
  have h2 : Real.sqrt 2 ≠ 0 := Knot.SphereTrefoil.sqrt_two_ne_zero
  have e2 : (Circle.exp t : ℂ) ^ 2 = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have e3 : (Circle.exp t : ℂ) ^ 3 = Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  apply Subtype.ext
  rw [Knot.SphereTube.coe_torusKnot_apply]
  change _ = Knot.SphereTrefoil.pt ((Circle.exp t : ℂ) ^ 2) ((Circle.exp t : ℂ) ^ 3)
  rw [e2, e3, Knot.euclidean_four_ext_iff]
  simp only [Knot.SphereTrefoil.pt, Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one,
    Knot.torusPoint.apply_two, Knot.torusPoint.apply_three, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- The image of the torus knot `T(3, 2)` is the trefoil curve `s ↦ (s², s³) / √2`. -/
theorem range_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    Set.range (Knot.torusKnot 3 2 h 0) = Set.range Knot.SphereTrefoil.curve := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp t, (torusKnot_three_two_apply h t).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, torusKnot_three_two_apply h t⟩

/-- No homeomorphism of the 3-sphere maps the torus knot `T(3, 2)` onto the great circle
`Sphere3.greatCircle`: the fundamental group of its complement is not commutative. -/
theorem not_exists_homeomorph_image_range_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    ¬ ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' Set.range (Knot.torusKnot 3 2 h 0) = Sphere3.greatCircle := by
  rw [range_torusKnot_three_two]
  exact Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve

end Kirby
