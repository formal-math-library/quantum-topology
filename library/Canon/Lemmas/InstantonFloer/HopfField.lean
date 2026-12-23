/-
The left-invariant vector fields of the 3-sphere of unit quaternions along the two great circles
of the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# The left-invariant fields along two great circles

The left-invariant vector field `e_b` of the sphere of unit quaternions has the value `x u_b` at
`x`, where `u_b` is the imaginary unit `i`, `j` or `k`; its components in the left-invariant
frame are constant.  Along the great circle `(cos t, sin t, 0, 0)` the field `e₁` is the velocity
of the circle, and along the great circle `(0, 0, cos t, sin t)` it is minus the velocity.

## Main definitions

* `SingularInstanton.frameField`: the components of the left-invariant field `e_b`.
* `SingularInstanton.sphereField`: the components of `e_b` on the sphere, extended by zero.
* `SingularInstanton.emptyLink`: the link without components in the 3-sphere.
-/

open scoped Manifold Quaternion

noncomputable section

namespace SingularInstanton

/-- The components of the imaginary quaternion `c₀ i + c₁ j + c₂ k`. -/
theorem sum_smul_imUnit_components (c : Fin 3 → ℝ) :
    (∑ a, c a • imUnit a).re = 0 ∧ (∑ a, c a • imUnit a).imI = c 0 ∧
      (∑ a, c a • imUnit a).imJ = c 1 ∧ (∑ a, c a • imUnit a).imK = c 2 := by
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_three]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, e0.1,
    e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2, e2.1, e2.2.1, e2.2.2.1,
    e2.2.2.2, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The components of the left-invariant field `e_b`: the constant `1` for the index `b` and
`0` for the others. -/
def frameField (b : Fin 3) : Fin 3 → ℍ[ℝ] → ℝ := fun a _ => if a = b then 1 else 0

/-- The value at `x` of the left-invariant field `e_b` is `x u_b`. -/
theorem sum_frameField (b : Fin 3) (x : ℍ[ℝ]) :
    ∑ a, frameField b a x • (x * imUnit a) = x * imUnit b := by
  simp [frameField]

/-- The components of the left-invariant field `e_b` on the sphere, extended by zero to the
quaternions off the sphere. -/
def sphereField (b : Fin 3) : Fin 3 → ℍ[ℝ] → ℝ := fun a x =>
  if ‖x‖ = 1 then frameField b a x else 0

/-- The value at a unit quaternion `x` of the field `e_b` on the sphere is `x u_b`. -/
theorem sum_sphereField (b : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∑ a, sphereField b a x • (x * imUnit a) = x * imUnit b := by
  simp [sphereField, hx, sum_frameField]

/-- Off the sphere the components of the field `e_b` on the sphere are zero. -/
theorem sphereField_eq_zero (b a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ ≠ 1) : sphereField b a x = 0 :=
  if_neg hx

/-- The components of the field `e_b` on the sphere are smooth on the sphere. -/
theorem smoothOn_sphereField (b a : Fin 3) : SmoothOn (sphereField b a) (Metric.sphere 0 1) := by
  refine (contDiffOn_const (c := if a = b then (1 : ℝ) else 0)).congr fun x hx => ?_
  have h1 : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  simp [sphereField, frameField, h1]

/-- Multiplication by `i` on the right, in the coordinates of `ℝ⁴`:
`(a, b, c, d) ↦ (-b, a, d, -c)`. -/
theorem toQuaternion_mul_imUnit_zero (y : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion y * imUnit 0 = toQuaternion !₂[-y 1, y 0, y 3, -y 2] := by
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have ey : ∀ z : EuclideanSpace ℝ (Fin 4), (toQuaternion z).re = z 0 ∧
      (toQuaternion z).imI = z 1 ∧ (toQuaternion z).imJ = z 2 ∧ (toQuaternion z).imK = z 3 :=
    fun z => ⟨rfl, rfl, rfl, rfl⟩
  ext
  · rw [Quaternion.re_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, (ey y).1, (ey y).2.1, (ey y).2.2.1,
      (ey y).2.2.2, (ey !₂[-y 1, y 0, y 3, -y 2]).1]
    simp
  · rw [Quaternion.imI_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, (ey y).1, (ey y).2.1, (ey y).2.2.1,
      (ey y).2.2.2, (ey !₂[-y 1, y 0, y 3, -y 2]).2.1]
    simp
  · rw [Quaternion.imJ_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, (ey y).1, (ey y).2.1, (ey y).2.2.1,
      (ey y).2.2.2, (ey !₂[-y 1, y 0, y 3, -y 2]).2.2.1]
    simp
  · rw [Quaternion.imK_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, (ey y).1, (ey y).2.1, (ey y).2.2.1,
      (ey y).2.2.2, (ey !₂[-y 1, y 0, y 3, -y 2]).2.2.2]
    simp

/-- On the first great circle, multiplication by `i` on the right gives the velocity. -/
theorem greatCircle_zero_mul_imUnit (t : ℝ) :
    toQuaternion (greatCircle 0 t) * imUnit 0 = toQuaternion (deriv (greatCircle 0) t) := by
  rw [toQuaternion_mul_imUnit_zero, (hasDerivAt_greatCircle_zero t).deriv, greatCircle_zero]
  ext <;> simp [toQuaternion]

/-- On the second great circle, multiplication by `i` on the right gives minus the velocity. -/
theorem greatCircle_one_mul_imUnit (t : ℝ) :
    toQuaternion (greatCircle 1 t) * imUnit 0 =
      (-1 : ℝ) • toQuaternion (deriv (greatCircle 1) t) := by
  rw [toQuaternion_mul_imUnit_zero, (hasDerivAt_greatCircle_one t).deriv, greatCircle_one]
  ext
  · rw [Quaternion.re_smul]
    simp [toQuaternion]
  · rw [Quaternion.imI_smul]
    simp [toQuaternion]
  · rw [Quaternion.imJ_smul]
    simp [toQuaternion]
  · rw [Quaternion.imK_smul]
    simp [toQuaternion]

/-- The points of a link in the 3-sphere are unit quaternions. -/
theorem norm_toQuaternion_link {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) (t : ℝ) :
    ‖toQuaternion (K i t)‖ = 1 := by
  rw [norm_toQuaternion]
  exact mem_sphere_zero_iff_norm.1 (K i t).2

/-- The link without components in the 3-sphere, as a sublink of the Hopf link of the two great
circles. -/
def emptyLink : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
  greatLink.sublink ⟨fun j => j.elim0, fun j => j.elim0⟩

end SingularInstanton
