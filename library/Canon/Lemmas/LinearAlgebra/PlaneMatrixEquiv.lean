/-
The linear automorphisms of the plane given by invertible two by two matrices.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Orientation

/-!
# Linear automorphisms of the plane from their matrices

The linear automorphism of the Euclidean plane `ℝ²` with a given invertible two by two matrix,
its values, its determinant, and the effect on the orientations of the plane: an automorphism
with negative determinant turns every orientation into its opposite.

## Main definitions and results

* `LinearEquiv.ofPlaneMatrix a b c d h`: the automorphism `(x, y) ↦ (a x + b y, c x + d y)`,
  for `a d - b c ≠ 0`.
* `LinearEquiv.det_ofPlaneMatrix`: its determinant is `a d - b c`.
* `LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff`, `_eq_self_iff`: it reverses an
  orientation of the plane exactly when `a d - b c < 0` and keeps it exactly when
  `0 < a d - b c`.
* `LinearEquiv.rayMap_ofPlaneMatrix_single_zero_iff`: it carries the ray of the first coordinate
  vector to itself exactly when `0 < a` and `c = 0`.
* `LinearEquiv.exists_plane_rayMap_eq_and_orientationMap_eq`: for two rays and two orientations
  of the plane there is a linear automorphism which carries the first ray to the second ray and
  the first orientation to the second orientation.
-/

open Module

noncomputable section

namespace LinearEquiv

/-- The linear automorphism `(x, y) ↦ (a x + b y, c x + d y)` of the Euclidean plane, for real
numbers `a`, `b`, `c`, `d` with `a d - b c ≠ 0`. -/
def ofPlaneMatrix (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toLinearEquiv (PiLp.basisFun 2 ℝ (Fin 2)) !![a, b; c, d]
    (by rw [Matrix.det_fin_two_of]; exact h.isUnit)

/-- The values of the automorphism with matrix `!![a, b; c, d]`. -/
theorem ofPlaneMatrix_apply (a b c d : ℝ) (h : a * d - b * c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ofPlaneMatrix a b c d h x = !₂[a * x 0 + b * x 1, c * x 0 + d * x 1] := by
  have h1 : ofPlaneMatrix a b c d h x = Matrix.toLpLin 2 2 !![a, b; c, d] x := by
    rw [Matrix.toLpLin_eq_toLin]
    rfl
  rw [h1]
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The determinant of the automorphism with matrix `!![a, b; c, d]` is `a d - b c`. -/
theorem det_ofPlaneMatrix (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    LinearMap.det (ofPlaneMatrix a b c d h : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      a * d - b * c := by
  have h1 : (ofPlaneMatrix a b c d h : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) =
      Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 2)) !![a, b; c, d] := rfl
  rw [h1, LinearMap.det_toLin, Matrix.det_fin_two_of]

/-- An automorphism of the plane turns an orientation of the plane into its opposite exactly
when its determinant is negative. -/
theorem orientationMap_ofPlaneMatrix_eq_neg_iff (a b c d : ℝ) (h : a * d - b * c ≠ 0)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Orientation.map _ (ofPlaneMatrix a b c d h) o = -o ↔ a * d - b * c < 0 := by
  rw [Orientation.map_eq_neg_iff_det_neg o _ (Fintype.card_fin _), det_ofPlaneMatrix]

/-- An automorphism of the plane keeps an orientation of the plane exactly when its determinant
is positive. -/
theorem orientationMap_ofPlaneMatrix_eq_self_iff (a b c d : ℝ) (h : a * d - b * c ≠ 0)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Orientation.map _ (ofPlaneMatrix a b c d h) o = o ↔ 0 < a * d - b * c := by
  rw [Orientation.map_eq_iff_det_pos o _ (Fintype.card_fin _), det_ofPlaneMatrix]

/-- The automorphism of the plane with matrix `!![a, b; c, d]` carries the ray of the first
coordinate vector to itself exactly when `0 < a` and `c = 0`. -/
theorem rayMap_ofPlaneMatrix_single_zero_iff (a b c d : ℝ) (h : a * d - b * c ≠ 0)
    (h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0) :
    Module.Ray.map (ofPlaneMatrix a b c d h) (rayOfNeZero ℝ _ h0) = rayOfNeZero ℝ _ h0 ↔
      0 < a ∧ c = 0 := by
  have h1 : ofPlaneMatrix a b c d h (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = !₂[a, c] := by
    rw [ofPlaneMatrix_apply]
    simp
  rw [Module.Ray.map_apply, ray_eq_iff, h1]
  constructor
  · intro hs
    have hne : (!₂[a, c] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [← h1]
      exact (ofPlaneMatrix a b c d h).map_ne_zero_iff.2 h0
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := hs.exists_pos hne h0
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hr
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hr
    simp at e0 e1
    refine ⟨?_, e1.resolve_left hr₁.ne'⟩
    by_contra ha
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr₁.le (not_lt.1 ha)]
  · rintro ⟨ha, rfl⟩
    have h2 : (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) =
        a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [h2]
    exact SameRay.sameRay_pos_smul_left _ ha

/-- A non-zero vector of the plane has a positive sum of squares of coordinates. -/
theorem sq_add_sq_pos_of_ne_zero {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) :
    0 < a 0 * a 0 + a 1 * a 1 := by
  by_contra hneg
  have h0 : a 0 * a 0 + a 1 * a 1 = 0 :=
    le_antisymm (not_lt.1 hneg) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have h1 : a 0 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
  have h2 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
  apply ha
  ext i
  fin_cases i
  · exact h1
  · exact h2

/-- For two rays `v`, `w` and two orientations `o`, `o'` of the plane there is a linear
automorphism of the plane which carries `v` to `w` and `o` to `o'`. -/
theorem exists_plane_rayMap_eq_and_orientationMap_eq
    (o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (v w : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      Module.Ray.map A v = w ∧ Orientation.map _ A o = o' := by
  induction v using Module.Ray.ind with
  | h a ha =>
  induction w using Module.Ray.ind with
  | h b hb =>
  have hpa := sq_add_sq_pos_of_ne_zero ha
  have hpb := sq_add_sq_pos_of_ne_zero hb
  have key : ∀ s : ℝ,
      (b 0 * a 0 + s * b 1 * a 1) * (b 1 * a 1 + s * b 0 * a 0) -
        (b 0 * a 1 - s * b 1 * a 0) * (b 1 * a 0 - s * b 0 * a 1) =
        s * ((a 0 * a 0 + a 1 * a 1) * (b 0 * b 0 + b 1 * b 1)) := by
    intro s
    ring
  have hray : ∀ (s : ℝ) (h : (b 0 * a 0 + s * b 1 * a 1) * (b 1 * a 1 + s * b 0 * a 0) -
      (b 0 * a 1 - s * b 1 * a 0) * (b 1 * a 0 - s * b 0 * a 1) ≠ 0),
      Module.Ray.map (ofPlaneMatrix (b 0 * a 0 + s * b 1 * a 1) (b 0 * a 1 - s * b 1 * a 0)
        (b 1 * a 0 - s * b 0 * a 1) (b 1 * a 1 + s * b 0 * a 0) h) (rayOfNeZero ℝ a ha) =
        rayOfNeZero ℝ b hb := by
    intro s h
    rw [Module.Ray.map_apply, ray_eq_iff]
    have h1 : ofPlaneMatrix (b 0 * a 0 + s * b 1 * a 1) (b 0 * a 1 - s * b 1 * a 0)
        (b 1 * a 0 - s * b 0 * a 1) (b 1 * a 1 + s * b 0 * a 0) h a =
        (a 0 * a 0 + a 1 * a 1) • b := by
      rw [ofPlaneMatrix_apply]
      ext i
      fin_cases i
      · simp
        ring
      · simp
        ring
    rw [h1]
    exact SameRay.sameRay_pos_smul_left _ hpa
  rcases Orientation.eq_or_eq_neg o' o (Fintype.card_fin _) with h | h
  · have hdet : 0 < (b 0 * a 0 + 1 * b 1 * a 1) * (b 1 * a 1 + 1 * b 0 * a 0) -
        (b 0 * a 1 - 1 * b 1 * a 0) * (b 1 * a 0 - 1 * b 0 * a 1) := by
      rw [key 1, one_mul]
      exact mul_pos hpa hpb
    exact ⟨_, hray 1 hdet.ne',
      by rw [h]; exact (orientationMap_ofPlaneMatrix_eq_self_iff _ _ _ _ _ o).2 hdet⟩
  · have hdet : (b 0 * a 0 + -1 * b 1 * a 1) * (b 1 * a 1 + -1 * b 0 * a 0) -
        (b 0 * a 1 - -1 * b 1 * a 0) * (b 1 * a 0 - -1 * b 0 * a 1) < 0 := by
      rw [key (-1)]
      nlinarith [mul_pos hpa hpb]
    exact ⟨_, hray (-1) hdet.ne,
      by rw [h]; exact (orientationMap_ofPlaneMatrix_eq_neg_iff _ _ _ _ _ o).2 hdet⟩

end LinearEquiv
