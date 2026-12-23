/-
The rotations of the 3-sphere in the plane of the first two coordinates.
-/
import Canon.Knot.Periodic
import Canon.Lemmas.Knot.FlatDisc
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The rotations of the 3-sphere about a great circle

The rotation `Knot.fourTurnBy θ` of `ℝ⁴` carries the 3-sphere to itself.

## Main definitions

* `Knot.sphereTurn θ`: the rotation, as a diffeomorphism of the 3-sphere.

## Main results

* `Knot.sphereTurn_iterate`, `Knot.preserves_sphereTurn`: its powers; it preserves orientation.
* `Knot.sphereTurn_eq_self_iff`: a rotation that is not the identity fixes only the points of the
  great circle `Knot.Link.poleCircle`.
* `Knot.cos_turn_ne_one`: when the rotation by a multiple of `2π / p` is not the identity.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem coordRotation_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    InnerProductGeometry.coordRotation 0 1 (by decide) θ x = fourTurnBy θ x := by
  ext k
  rw [InnerProductGeometry.coordRotation_apply]
  fin_cases k <;> simp [fourTurnBy]

private theorem fourTurnBy_add (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    fourTurnBy a (fourTurnBy b x) = fourTurnBy (a + b) x := by
  ext k
  fin_cases k <;> simp [fourTurnBy, cos_add, sin_add] <;> ring

/-- The rotation of the 3-sphere by the angle `θ` in the plane of the first two coordinates. -/
def sphereTurn (θ : ℝ) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := Manifold.sphereEquiv (InnerProductGeometry.coordRotation 0 1 (by decide) θ)
  contMDiff_toFun := by
    have := Manifold.fact_finrank_euclideanSpace_succ 3
    exact (Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top
  contMDiff_invFun := by
    have := Manifold.fact_finrank_euclideanSpace_succ 3
    exact (Manifold.contMDiff_sphereEquiv (n := 3) (LinearIsometryEquiv.symm _)).of_le le_top

/-- The rotation of the sphere is that of `ℝ⁴`. -/
theorem coe_sphereTurn (θ : ℝ) (x : S3) :
    (sphereTurn θ x : EuclideanSpace ℝ (Fin 4)) = fourTurnBy θ x :=
  coordRotation_eq θ x

/-- The powers of a rotation are rotations by the multiples of the angle. -/
theorem sphereTurn_iterate (θ : ℝ) (m : ℕ) : (⇑(sphereTurn θ))^[m] = sphereTurn (m * θ) := by
  induction m with
  | zero =>
    funext x
    refine Subtype.ext ((coe_sphereTurn _ x).trans ?_).symm
    ext k
    fin_cases k <;> simp [fourTurnBy]
  | succ m ih =>
    funext x
    rw [Function.iterate_succ_apply', ih]
    refine Subtype.ext ?_
    rw [coe_sphereTurn, coe_sphereTurn, coe_sphereTurn, fourTurnBy_add]
    push_cast
    ring_nf

/-- The rotations preserve orientation. -/
theorem preserves_sphereTurn (θ : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (sphereTurn θ) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 _).2 ?_
  let A := fun θ : ℝ => ((InnerProductGeometry.coordRotation (ι := Fin 4) 0 1 (by decide)
    θ).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
  have h : A θ = A (θ / 2) ∘ₗ A (θ / 2) := LinearMap.ext fun x => by
    refine (coordRotation_eq θ x).trans ?_
    rw [← add_halves θ, ← fourTurnBy_add, add_halves]
    exact (coordRotation_eq _ _).symm.trans (congrArg _ (coordRotation_eq _ _).symm)
  rw [show LinearMap.det (A θ) = LinearMap.det (A (θ / 2)) * LinearMap.det (A (θ / 2)) by
    rw [h, LinearMap.det_comp]]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The points of the great circle are those whose first two coordinates vanish. -/
theorem mem_carrier_poleCircle_iff {x : S3} : x ∈ Link.poleCircle.carrier ↔
    (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    simp [Link.coe_poleCircle_apply]
  · rintro ⟨h0, h1⟩
    have hn : (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 = 1 := by
      have h6 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 x.2, one_pow, Fin.sum_univ_four] at h6
      simpa [h0, h1, add_comm] using h6.symm
    obtain ⟨t, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one hn
    refine Set.mem_iUnion.2 ⟨0, t, Subtype.ext ?_⟩
    rw [Link.coe_poleCircle_apply]
    ext k
    fin_cases k <;> simp [h0, h1, hc, hs]

/-- A rotation that is not the identity fixes only the points of its axis. -/
theorem sphereTurn_eq_self_iff {θ : ℝ} (hθ : cos θ ≠ 1) {x : S3} :
    sphereTurn θ x = x ↔ x ∈ Link.poleCircle.carrier := by
  rw [mem_carrier_poleCircle_iff, ← Subtype.coe_inj, coe_sphereTurn]
  constructor
  · intro he
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) he
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) he
    simp only [fourTurnBy, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have h0 : 0 < 1 - cos θ := sub_pos.2 (lt_of_le_of_ne (cos_le_one θ) hθ)
    have hs := sin_sq_add_cos_sq θ
    constructor
    · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        linear_combination -(1 - cos θ) / 2 * e0 + sin θ / 2 * e1 -
          (x : EuclideanSpace ℝ (Fin 4)) 0 / 2 * hs
      exact (mul_eq_zero.1 this).resolve_left h0.ne'
    · have : (1 - cos θ) * (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
        linear_combination -sin θ / 2 * e0 - (1 - cos θ) / 2 * e1 -
          (x : EuclideanSpace ℝ (Fin 4)) 1 / 2 * hs
      exact (mul_eq_zero.1 this).resolve_left h0.ne'
  · rintro ⟨h0, h1⟩
    ext k
    fin_cases k <;> simp [fourTurnBy, h0, h1]

/-- The rotation by a whole number of turns is the identity. -/
theorem sphereTurn_two_pi_mul (k : ℕ) : ⇑(sphereTurn (k * (2 * π))) = id := by
  funext x
  refine Subtype.ext ((coe_sphereTurn _ x).trans ?_)
  ext j
  have hs : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  fin_cases j <;> simp [fourTurnBy, cos_nat_mul_two_pi, hs]

/-- The multiple `m` of the angle `2π / p` is a whole number of turns only if `p` divides `m`. -/
theorem cos_turn_ne_one {p m : ℕ} (hp : 0 < p) (hm : ¬ p ∣ m) : cos (m * (2 * π / p)) ≠ 1 := by
  intro hc
  obtain ⟨j, hj⟩ := (cos_eq_one_iff _).1 hc
  have hjR : (j : ℝ) * p = m := by
    field_simp at hj
    nlinarith [pi_pos]
  have hjZ : j * p = m := by exact_mod_cast hjR
  exact hm (Int.natCast_dvd_natCast.1 ⟨j, by rw [← hjZ, mul_comm]⟩)

end Knot
