/-
Rotations of the 3-sphere that carry a given point to the pole of the stereographic projection.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination

/-!
# The turn of the sphere that moves a point to the pole

Read `ℝ⁴` as the quaternions, the last coordinate being the real one, so that the pole
`(0, 0, 0, 1)` of the stereographic projection is the unit.  For a point `p` of the unit sphere
the multiplication `x ↦ conj p * x` is a rotation that carries `p` to the pole, is bilinear in
`p` and `x`, and is the identity for `p` the pole.  So a point to be deleted from the sphere can
be moved to the pole smoothly in the point, with no choice.

* `Lasagna.Pole.mulConj p x`: the product `conj p * x`.
* `Lasagna.Pole.turn p`: the rotation `x ↦ conj p * x` for a point `p` of the unit sphere.
* `Lasagna.Pole.sphereTurn p`: its restriction to the sphere, a diffeomorphism.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.Pole

/-- The product `conj p * x` of quaternions written as `(i, j, k, 1)`-coordinates. -/
def mulConj (p x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 3 * x 0 - p 0 * x 3 - p 1 * x 2 + p 2 * x 1,
    p 3 * x 1 - p 1 * x 3 - p 2 * x 0 + p 0 * x 2,
    p 3 * x 2 - p 2 * x 3 - p 0 * x 1 + p 1 * x 0,
    p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3]

/-- The pole of the stereographic projection, the quaternion one. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single (3 : Fin 4) (1 : ℝ), by simp⟩

/-- The conjugate of a quaternion. -/
def conj (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-p 0, -p 1, -p 2, p 3]

/-- The product `conj p * x` is smooth in the two factors together. -/
theorem contDiff_mulConj :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
      mulConj q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [mulConj] <;> fun_prop

/-- Multiplication by a conjugate multiplies squares of norms by the square of its norm. -/
theorem norm_mulConj (p x : EuclideanSpace ℝ (Fin 4)) : ‖mulConj p x‖ = ‖p‖ * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, mulConj]
  ring

/-- Multiplying by a conjugate and then by the quaternion gives back the square of the norm. -/
theorem mulConj_conj_mulConj (p x : EuclideanSpace ℝ (Fin 4)) :
    mulConj (conj p) (mulConj p x) = ‖p‖ ^ 2 • x := by
  ext i
  fin_cases i <;>
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, mulConj, conj] <;> ring

/-- A quaternion and its conjugate have the same norm. -/
theorem norm_conj (p : EuclideanSpace ℝ (Fin 4)) : ‖conj p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, conj]

/-- Conjugation is an involution. -/
theorem conj_conj (p : EuclideanSpace ℝ (Fin 4)) : conj (conj p) = p := by
  ext i
  fin_cases i <;> simp [conj]

/-- The product `conj p * x` as a linear map of `x`. -/
def mulConjₗ (p : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := mulConj p
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mulConj] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mulConj] <;> ring

/-- The linear map acts as the product. -/
@[simp] theorem mulConjₗ_apply (p x : EuclideanSpace ℝ (Fin 4)) : mulConjₗ p x = mulConj p x :=
  rfl

/-- The rotation `x ↦ conj p * x` of `ℝ⁴` by a point `p` of the unit sphere. -/
def turn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv := LinearEquiv.ofLinearMap (mulConjₗ p) (mulConjₗ (conj p))
    (LinearMap.ext fun x => by
      have h := mulConj_conj_mulConj (conj p) x
      rw [conj_conj, norm_conj, norm_eq_of_mem_sphere] at h
      simpa using h)
    (LinearMap.ext fun x => by
      have h := mulConj_conj_mulConj (p : EuclideanSpace ℝ (Fin 4)) x
      rw [norm_eq_of_mem_sphere] at h
      simpa using h)
  norm_map' x := by
    show ‖mulConj p x‖ = ‖x‖
    rw [norm_mulConj, norm_eq_of_mem_sphere, one_mul]

/-- The rotation of a point acts as the product with its conjugate. -/
@[simp] theorem turn_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 4)) : turn p x = mulConj p x := rfl

/-- The inverse rotation is the product with the quaternion itself. -/
theorem turn_symm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 4)) : (turn p).symm x = mulConj (conj p) x := rfl

/-- The rotation of a point carries it to the pole. -/
theorem turn_self (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    turn p p = (pole : EuclideanSpace ℝ (Fin 4)) := by
  have h := norm_eq_of_mem_sphere p
  have h2 := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
  simp [Fin.sum_univ_four, h] at h2
  ext i
  fin_cases i <;> simp [mulConj, pole] <;> linarith

/-- The rotation of the pole is the identity. -/
theorem turn_pole : turn pole = LinearIsometryEquiv.refl ℝ _ := by
  ext x i
  fin_cases i <;> simp [mulConj, pole]

/-- The rotations by points of the sphere have determinant one. -/
theorem det_turn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    LinearMap.det ((turn p).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  have h := norm_eq_of_mem_sphere p
  have h2 := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
  simp [Fin.sum_univ_four, h] at h2
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, LinearMap.toMatrix_apply, mulConj,
    Fin.succAbove]
  linear_combination
    (-((p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) - 1) * h2

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The rotation that carries `p` to the pole, as a diffeomorphism of the sphere. -/
def sphereTurn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv (turn p)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 3) (turn p)).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 3) (turn p).symm).of_le le_top

/-- The diffeomorphism acts as the product with the conjugate. -/
@[simp] theorem coe_sphereTurn (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereTurn p x : EuclideanSpace ℝ (Fin 4)) = mulConj p x := rfl

/-- The rotation of `p` carries it to the pole of the sphere. -/
theorem sphereTurn_self (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphereTurn p p = pole :=
  Subtype.ext (turn_self p)

/-- A point reaches the pole under the rotation of `p` exactly when it is `p`. -/
theorem sphereTurn_eq_pole_iff (p x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereTurn p x = pole ↔ x = p := by
  rw [← sphereTurn_self p]
  exact (sphereTurn p).injective.eq_iff

/-- The rotation of the pole does not move any point. -/
theorem sphereTurn_pole (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphereTurn pole x = x :=
  Subtype.ext congr($turn_pole x)

/-- The rotation moving `p` to the pole preserves the orientation of the sphere. -/
theorem preserves_sphereTurn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (sphereTurn p) :=
  (Manifold.preserves_sphereEquiv_iff 3 (turn p)).2 (by rw [det_turn]; exact one_pos)

/-- The rotations are smooth in the point moved to the pole and the point moved together. -/
theorem contMDiff_sphereTurn :
    ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        sphereTurn q.1 q.2 := by
  have h : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        mulConj q.1 q.2 :=
    contDiff_mulConj.comp_contMDiff ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd))
  exact h.codRestrict_sphere fun q => (sphereTurn q.1 q.2).2

/-- The inverse rotations are smooth in the two points together. -/
theorem contMDiff_sphereTurn_symm :
    ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (sphereTurn q.1).symm q.2 := by
  have hconj : ContDiff ℝ ∞ conj := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [conj] <;> fun_prop
  have h : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        mulConj (conj q.1) q.2 :=
    contDiff_mulConj.comp_contMDiff
      ((hconj.comp_contMDiff (contMDiff_coe_sphere.comp contMDiff_fst)).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd))
  exact h.codRestrict_sphere fun q => ((sphereTurn q.1).symm q.2).2

end Lasagna.Pole
