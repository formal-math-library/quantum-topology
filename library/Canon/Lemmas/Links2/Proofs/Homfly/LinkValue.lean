/-
The value of a link in the skein module of three-space and the HOMFLY polynomial.
-/
import Canon.Homfly.Polynomial
import Canon.Lemmas.Homfly.InvariantSpecialization
import Canon.Lemmas.Homfly.PlaneValue.Basic

/-!
# The value of a link of three-space is a multiple of its HOMFLY polynomial

The proofs use the value `Homfly.linkValue v hz K` of a link `K` of three-space: the multiple of the
class of the empty link that is the class of `K` in the skein module.  It is normalised by the empty
link, the HOMFLY polynomial by the unknot.

## Main results

* `Published2.Links.Homfly.mul_linkValue`: for a link with a component the value is the HOMFLY
  polynomial at `l = v`, `m = z`, times `(v⁻¹ - v) / z`.
* `Published2.Links.Homfly.linkValue_of_empty`: the value of the link without components is `1`.
* `Published2.Links.Homfly.linkValue_laurentV`: the case of the two variables themselves.
-/

open scoped Manifold

namespace Published2.Links.Homfly

open _root_.Homfly LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- For a HOMFLY polynomial with the same parameters in the same ring: the value of a link with a
component is the value of the circle times the polynomial. -/
theorem mul_linkValue_of_isHomflyPolynomial {v : Rˣ} {z : R} (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) {n : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) :
    z * linkValue v hz K = ((↑v⁻¹ : R) - v) * P n K.toSphere := by
  have h := congrArg (exists_linkValue v hz).choose
    (SkeinModule.Over.mk_trivialKnot (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0)
      Knot.isTrivialKnot_unknot)
  rw [map_sub, map_smul, map_smul, map_smul, (exists_linkValue v hz).choose_spec] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [linkValue, SkeinModule.Over.mk_eq_smul_mk_unknot_euclidean hz hP n K, map_smul, smul_eq_mul,
    mul_left_comm, ← h, mul_comm]

/-- The HOMFLY polynomial at `l = v` and `m = z`, for units `v` and `z` of a commutative ring, is a
HOMFLY polynomial with the parameters `v⁻¹` and `z`. -/
theorem isHomflyPolynomial_laurentHom (v z : Rˣ) :
    IsHomflyPolynomial v⁻¹ (z : R) fun _ K => laurentHom v z (polynomial K) := by
  have h := exists_isHomflyPolynomial_laurent.choose_spec.map (laurentHom v z)
    ((isUnit_T 1).map (laurentHom v z)).isRegular.left
  have e : Units.map (laurentHom v z : LaurentPolynomial (LaurentPolynomial ℤ) →* R) laurentV⁻¹ =
      v⁻¹ := by
    rw [map_inv]
    exact congrArg _ (Units.ext ((laurentHom_C_T v z 1).trans (by rw [zpow_one])))
  rwa [e, laurentHom_T, zpow_one] at h

/-- **The value of a link of three-space and its HOMFLY polynomial.**  For all units `v` and `z` of
a commutative ring and every link with at least one component, `z` times the value is `v⁻¹ - v`
times the HOMFLY polynomial at `l = v` and `m = z`. -/
theorem mul_linkValue (v z : Rˣ) {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) :
    z * linkValue v z.isUnit K = ((↑v⁻¹ : R) - v) * laurentHom v z (polynomial K.toSphere) :=
  mul_linkValue_of_isHomflyPolynomial z.isUnit (isHomflyPolynomial_laurentHom v z) K

/-- The link without components has the value `1`. -/
theorem linkValue_of_empty (v : Rˣ) {z : R} (hz : IsUnit z)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) : linkValue v hz K = 1 := by
  rw [show K = Knot.unlink 0 from Knot.Link.ext fun i => i.elim0, linkValue_unlink_zero]

/-- In the ring `ℤ[l, l⁻¹, m, m⁻¹]` the value of a link with at least one component is the HOMFLY
polynomial times the value `(l⁻¹ - l) / m` of a circle. -/
theorem linkValue_laurentV {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) :
    linkValue laurentV (isUnit_T 1) K =
      T (-1) * (C (T (-1)) - C (T 1)) * polynomial K.toSphere := by
  have h := mul_linkValue_of_isHomflyPolynomial (isUnit_T 1)
    exists_isHomflyPolynomial_laurent.choose_spec K
  rw [mul_assoc]
  refine Eq.trans ?_ (congrArg (T (-1) * ·) h)
  simp only [← mul_assoc, ← T_add]
  simp

end Published2.Links.Homfly
