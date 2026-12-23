/-
Rotation of a coordinate plane of a real vector space with a basis.
-/
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rotations in a coordinate plane

For a real vector space `V` with a basis `b` indexed by a finite type and two distinct indices
`i`, `j`, a complex number `z` acts on `V` through the plane spanned by `b i` and `b j`,
identified with `ℂ` by `b i ↦ 1`, `b j ↦ i`, and trivially on the other basis vectors.  For `z`
on the unit circle this is the rotation of that plane from `b i` towards `b j`.

## Main definitions

* `PlaneRotation.coord i j z`: the action on coordinate vectors.
* `PlaneRotation.toLinearMap b i j z`: the action on `V`.
* `PlaneRotation.toLinearEquiv b i j h z`: the same for `z` on the unit circle and `i ≠ j`, a
  linear automorphism of positive determinant.
-/

open Module

namespace PlaneRotation

variable {ι : Type*} [DecidableEq ι]

/-- Multiplication by the complex number `z` in the coordinates `i` and `j` of a coordinate
vector, the pair `(x i, x j)` being read as the complex number `x i + x j * I`; the other
coordinates are unchanged. -/
def coord (i j : ι) (z : ℂ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x k :=
    if k = i then z.re * x i - z.im * x j else if k = j then z.im * x i + z.re * x j else x k
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem coord_apply (i j : ι) (z : ℂ) (x : ι → ℝ) (k : ι) :
    coord i j z x k =
      if k = i then z.re * x i - z.im * x j else if k = j then z.im * x i + z.re * x j
      else x k := rfl

/-- The actions of two complex numbers compose to the action of their product. -/
theorem coord_comp {i j : ι} (h : i ≠ j) (z w : ℂ) :
    (coord i j z).comp (coord i j w) = coord i j (z * w) := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp only [LinearMap.comp_apply, coord_apply, Complex.mul_re, Complex.mul_im]
  have hji : j ≠ i := h.symm
  by_cases hki : k = i
  · subst hki
    simp only [if_true, if_neg hji]
    ring
  · by_cases hkj : k = j
    · subst hkj
      simp only [if_true, if_neg hki]
      ring
    · simp only [if_neg hki, if_neg hkj]

/-- The complex number `1` acts as the identity. -/
theorem coord_one (i j : ι) : coord i j 1 = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp only [coord_apply, Complex.one_re, Complex.one_im, LinearMap.id_apply]
  split_ifs with h1 h2
  · subst h1; ring
  · subst h2; ring
  · rfl

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The action of the complex number `z` on `V` through the plane spanned by the basis vectors
`b i` and `b j`: in the coordinates of the basis `b` it is `PlaneRotation.coord i j z`. -/
noncomputable def toLinearMap (b : Basis ι ℝ V) (i j : ι) (z : ℂ) : V →ₗ[ℝ] V :=
  b.equivFun.symm.toLinearMap.comp ((coord i j z).comp b.equivFun.toLinearMap)

theorem toLinearMap_comp (b : Basis ι ℝ V) {i j : ι} (h : i ≠ j) (z w : ℂ) :
    (toLinearMap b i j z).comp (toLinearMap b i j w) = toLinearMap b i j (z * w) := by
  refine LinearMap.ext fun v => ?_
  simp only [toLinearMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← coord_comp h, LinearMap.comp_apply]

theorem toLinearMap_one (b : Basis ι ℝ V) (i j : ι) : toLinearMap b i j 1 = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp [toLinearMap, coord_one]

/-- The image of a vector, expanded in the basis. -/
theorem toLinearMap_apply (b : Basis ι ℝ V) (i j : ι) (z : ℂ) (v : V) :
    toLinearMap b i j z v = ∑ k, coord i j z (b.equivFun v) k • b k := by
  simp [toLinearMap, Basis.equivFun_symm_apply]

/-- The rotation of the plane spanned by `b i` and `b j`, from `b i` towards `b j`, by the point
`z` of the unit circle: the linear automorphism of `V` with
`b i ↦ (Re z) • b i + (Im z) • b j`, `b j ↦ -(Im z) • b i + (Re z) • b j` and `b k ↦ b k` for the
other indices `k`. -/
noncomputable def toLinearEquiv (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) :
    V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (toLinearMap b i j z) (toLinearMap b i j (z⁻¹ : Circle))
    (by rw [toLinearMap_comp b h, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      toLinearMap_one])
    (by rw [toLinearMap_comp b h, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      toLinearMap_one])

theorem toLinearEquiv_apply (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) (v : V) :
    toLinearEquiv b i j h z v = toLinearMap b i j z v := rfl

/-- The rotation moves `b i` to `(Re z) • b i + (Im z) • b j`. -/
theorem toLinearEquiv_apply_left (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) :
    toLinearEquiv b i j h z (b i) = (z : ℂ).re • b i + (z : ℂ).im • b j := by
  rw [toLinearEquiv_apply, toLinearMap_apply]
  have hji : j ≠ i := h.symm
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) h]
  · simp [coord_apply, hji]
  · intro k _ hk
    simp [coord_apply, hk.1, hk.2]

/-- The rotation moves `b j` to `-(Im z) • b i + (Re z) • b j`. -/
theorem toLinearEquiv_apply_right (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) :
    toLinearEquiv b i j h z (b j) = -(z : ℂ).im • b i + (z : ℂ).re • b j := by
  rw [toLinearEquiv_apply, toLinearMap_apply]
  have hji : j ≠ i := h.symm
  rw [Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) h]
  · simp [coord_apply, hji, h]
  · intro k _ hk
    simp [coord_apply, hk.1, hk.2]

/-- The rotation fixes the basis vectors other than `b i` and `b j`. -/
theorem toLinearEquiv_apply_of_ne (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) {k : ι}
    (hki : k ≠ i) (hkj : k ≠ j) : toLinearEquiv b i j h z (b k) = b k := by
  have h1 : coord i j (z : ℂ) (Pi.single k (1 : ℝ)) = Pi.single k (1 : ℝ) := by
    funext l
    rw [coord_apply]
    split_ifs with h2 h3
    · subst h2
      simp [Ne.symm hki, Ne.symm hkj]
    · subst h3
      simp [Ne.symm hki, Ne.symm hkj]
    · rfl
  have h4 : b.equivFun (b k) = Pi.single k (1 : ℝ) := by
    funext l
    simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  change b.equivFun.symm (coord i j (z : ℂ) (b.equivFun (b k))) = b k
  rw [h4, h1, ← h4, LinearEquiv.symm_apply_apply]

/-- The rotation has positive determinant: it is the square of the rotation by a square root
of `z`. -/
theorem det_toLinearEquiv_pos (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) :
    0 < LinearMap.det (toLinearEquiv b i j h z : V →ₗ[ℝ] V) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (z : ℂ)
  have h1 : (toLinearEquiv b i j h z : V →ₗ[ℝ] V) =
      (toLinearMap b i j u).comp (toLinearMap b i j u) := by
    rw [toLinearMap_comp b h, ← hu]
    rfl
  have h2 : LinearMap.det (toLinearEquiv b i j h z : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' (toLinearEquiv b i j h z)).ne_zero
  rw [h1, LinearMap.det_comp] at h2 ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm h2)

/-- Rotating a basis in one of its coordinate planes does not change its orientation. -/
theorem orientation_map_toLinearEquiv (b : Basis ι ℝ V) (i j : ι) (h : i ≠ j) (z : Circle) :
    (b.map (toLinearEquiv b i j h z)).orientation = b.orientation :=
  (b.orientation_comp_linearEquiv_eq_iff_det_pos _).2 (det_toLinearEquiv_pos b i j h z)

end PlaneRotation
