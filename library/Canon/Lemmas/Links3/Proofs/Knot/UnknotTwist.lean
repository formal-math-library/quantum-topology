import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Published3.Knot.RolfsenTwist.Witnesses.Sphere

/-!
# The twist along the great circle

The proof that surgery on the unknot with framing minus one gives the 3-sphere back twists the
complement of the great circle.  This twist is an official Rolfsen twist.

## Main result

* `Published3.Links.UnknotTwist.exists_isRolfsenTwist`
-/

open Manifold3.UnknotSurgery Knot.SphereTube Published3.RolfsenTwist

namespace Published3.Links.UnknotTwist

/-- The chart of the 3-sphere by stereographic projection makes the great circle of the unit circle
of the plane. -/
theorem image_modelCircle : sphereChart '' modelCircle = greatCircle.carrier := by
  ext x
  have h := mem_complement_greatCircle x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact by_contra fun hn => h.1 hn (sndCoord_of_mem hp)
  · exact fun hx => by_contra fun hn => h.2 (sndCoord_ne_zero hn) hx

/-- The twist along the great circle turns the first coordinate by the argument of the second. -/
theorem sphereTwist_one (x : S3) : sphereTwist 1 x = unknotTwist x := by
  apply Subtype.ext
  change mulFst (Complex.exp (Complex.arg (wCoord x) * Complex.I) ^ (1 : ℤ)) x = _
  rw [zpow_one]
  by_cases h : x ∈ greatCircle.complement
  · have hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := (mem_complement_greatCircle x).1 h
    have hu : Complex.exp (Complex.arg (wCoord x) * Complex.I) = phase (wCoord x) := by
      rw [phase, eq_div_iff (by simpa using hw), mul_comm, Complex.norm_mul_exp_arg_mul_I]
    rw [unknotTwist_coe ⟨x, h⟩, coe_twistMap, hu, twistFun, neg_neg, zpow_one, mul_comm]
    rfl
  · have hw : wCoord (x : EuclideanSpace ℝ (Fin 4)) = 0 :=
      by_contra fun hw => h ((mem_complement_greatCircle x).2 hw)
    rw [unknotTwist, dif_neg h, hw, Complex.arg_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mulFst_one]

/-- **The twist along the great circle** is a Rolfsen twist of order one, in the chart of the
3-sphere by stereographic projection, which makes the great circle of the unit circle of the
plane. -/
theorem exists_isRolfsenTwist : sphereChart '' modelCircle = greatCircle.carrier ∧
    ∃ T : S3 ≃ S3, (∀ x, T x = unknotTwist x) ∧ IsRolfsenTwist sphereChart 1 T :=
  ⟨image_modelCircle, sphereTwist 1, sphereTwist_one, isRolfsenTwist_sphereTwist 1⟩

end Published3.Links.UnknotTwist
