/-
Twisting the 3-sphere about a great circle.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.WRT.CliffordSplitting

/-!
# Twists of the 3-sphere about a great circle

Write the points of the 3-sphere as pairs `(z, w)` of complex numbers.  The map
`(z, w) ↦ (z, w (z/|z|)^m)` twists the complement of the circle `z = 0` by `m` full turns.  It is a
shear on the Clifford torus, turns the tubes around the circle `w = 0`, and is a local
diffeomorphism off the circle `z = 0` which preserves orientation.

## Main results

* `FurtherTheory.TwistEigenvalue.coreTwist`: the twist.
* `FurtherTheory.TwistEigenvalue.coreTwist_bicollar`: the twist near the Clifford torus.
* `FurtherTheory.TwistEigenvalue.coreTwist_tube`: the twist adds `m` turns to a tube of the great
  circle.
-/

open scoped Manifold ContDiff
open Metric WRT WRT.Clifford

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- The twist `(z, w) ↦ (z, w (z/|z|)^m)` of the 3-sphere, where `z/|z|` is `1` on the circle
`z = 0`. -/
def coreTwist (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Complex.spherePair (coord₁ x) (coord₂ x * (PlanarDomain.dir (coord₁ x) ^ m : Circle)) (by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_coord₁_sq, norm_coord₂_sq, normSq_add])

theorem coord₁_coreTwist (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coord₁ (coreTwist m x : EuclideanSpace ℝ (Fin 4)) = coord₁ (x : EuclideanSpace ℝ (Fin 4)) :=
  coord₁_spherePair _ _ _

theorem coord₂_coreTwist (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coord₂ (coreTwist m x : EuclideanSpace ℝ (Fin 4)) =
      coord₂ (x : EuclideanSpace ℝ (Fin 4)) * (PlanarDomain.dir (coord₁ x) ^ m : Circle) :=
  coord₂_spherePair _ _ _

/-- A point of the 3-sphere is given by its two complex coordinates. -/
theorem ext_coord {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h₁ : coord₁ (x : EuclideanSpace ℝ (Fin 4)) = coord₁ (y : EuclideanSpace ℝ (Fin 4)))
    (h₂ : coord₂ (x : EuclideanSpace ℝ (Fin 4)) = coord₂ (y : EuclideanSpace ℝ (Fin 4))) :
    x = y := by
  have a := congrArg Complex.re h₁
  have b := congrArg Complex.im h₁
  have c := congrArg Complex.re h₂
  have d := congrArg Complex.im h₂
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> assumption

/-- Twists add up. -/
theorem coreTwist_coreTwist (m n : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coreTwist m (coreTwist n x) = coreTwist (m + n) x := by
  refine ext_coord (by simp only [coord₁_coreTwist]) ?_
  simp only [coord₁_coreTwist, coord₂_coreTwist]
  rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_comm n]

theorem coreTwist_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : coreTwist 0 x = x :=
  ext_coord (coord₁_coreTwist 0 x) (by simp [coord₂_coreTwist])

theorem normSq₂_coreTwist (m : ℤ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    normSq₂ (coreTwist m x : EuclideanSpace ℝ (Fin 4)) =
      normSq₂ (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [← norm_coord₂_sq, coord₂_coreTwist, norm_mul, Circle.norm_coe, mul_one, norm_coord₂_sq]

/-- On the collar of the Clifford torus the twist is a shear of the torus. -/
theorem coreTwist_bicollar (m : ℤ) (a b : Circle) (t : ℝ) :
    coreTwist m (bicollar ((a, b), t)) = bicollar ((a, b * a ^ m), t) := by
  have h : PlanarDomain.dir (coord₁ (bicollar ((a, b), t) : EuclideanSpace ℝ (Fin 4))) = a := by
    rw [coord₁_bicollar]
    exact PlanarDomain.dir_mul_coe (Real.sqrt_pos.2 (sub_pos.2 (weight_lt_one t))) a
  refine ext_coord ?_ ?_
  · rw [coord₁_coreTwist, coord₁_bicollar, coord₁_bicollar]
  · rw [coord₂_coreTwist, h, coord₂_bicollar, coord₂_bicollar, Circle.coe_mul, mul_assoc]

/-- The twist by `m` turns carries the tube of the great circle which turns `k` times to the one
which turns `k + m` times. -/
theorem coreTwist_tube (m k : ℤ) (p : ℝ × ℂ) :
    coreTwist m (Knot.SphereTube.tube k 0 p) = Knot.SphereTube.tube (k + m) 0 p := by
  have hc : ∀ k, coord₁ (Knot.SphereTube.tube k 0 p : EuclideanSpace ℝ (Fin 4)) =
      (((Knot.SphereTube.rho p)⁻¹ : ℝ) : ℂ) * (Circle.exp p.1 : ℂ) := fun k => by
    rw [Circle.coe_exp]
    apply Complex.ext <;> simp [coord₁, Knot.SphereTube.tube, Knot.SphereTube.coe_tubeMap,
      Knot.SphereTube.tubeFun, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hd : ∀ k, coord₂ (Knot.SphereTube.tube k 0 p : EuclideanSpace ℝ (Fin 4)) =
      (((Knot.SphereTube.rho p)⁻¹ : ℝ) : ℂ) * (p.2 * (Circle.exp p.1 ^ k : Circle)) := fun k => by
    have h : p.2 * (Circle.exp p.1 ^ k : Circle) = Knot.SphereTube.twist k p := by
      rw [Knot.SphereTube.twist, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul, mul_comm,
        mul_assoc]
    rw [h]
    apply Complex.ext <;> simp [coord₂, Knot.SphereTube.tube, Knot.SphereTube.coe_tubeMap,
      Knot.SphereTube.tubeFun]
  refine ext_coord (by rw [coord₁_coreTwist, hc, hc]) ?_
  rw [coord₂_coreTwist, hc, hd, hd,
    PlanarDomain.dir_mul_coe (inv_pos.2 (Knot.SphereTube.rho_pos p)), zpow_add, Circle.coe_mul]
  ring

private theorem exists_tube_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) : ∃ p, Knot.SphereTube.tube 0 0 p = x := by
  have h := normSq_add x
  have h1 := (normSq₁_pos_iff (x : EuclideanSpace ℝ (Fin 4))).2 hx
  obtain ⟨t, w, hp, -⟩ := Knot.SphereTube.exists_tube_eq x (by
    have h2 : ‖Knot.SphereTube.lastCoords (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = normSq₂ x :=
      norm_coord₂_sq _
    have h3 : ‖Knot.SphereTube.lastCoords (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 1 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 one_pos.le h3)
  exact ⟨_, hp⟩

/-- Off the circle `z = 0` the twist is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coreTwist (m : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (coreTwist m) x := by
  obtain ⟨p, rfl⟩ := exists_tube_eq hx
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    ((Knot.SphereTube.tube 0).isLocalDiffeomorphAt_self 0 p)
    ((Knot.SphereTube.tube (0 + m)).isLocalDiffeomorphAt_self 0 p)
    (Filter.Eventually.of_forall (coreTwist_tube m 0))

/-- Off the circle `z = 0` the twist preserves orientation. -/
theorem preservesAt_coreTwist (m : ℤ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) (coreTwist m) x := by
  have hd := (isLocalDiffeomorphAt_coreTwist m hx).mdifferentiableAt (by simp)
  obtain ⟨p, rfl⟩ := exists_tube_eq hx
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Knot.SphereTube.preservesOrientation_tube 0 0 p) ?_ hd
    (((Knot.SphereTube.tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
  rw [show coreTwist m ∘ Knot.SphereTube.tube 0 0 = Knot.SphereTube.tube (0 + m) 0 from
    funext (coreTwist_tube m 0)]
  exact Knot.SphereTube.preservesOrientation_tube (0 + m) 0 p

end FurtherTheory.TwistEigenvalue
