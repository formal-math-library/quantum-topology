/-
The three-sphere without a point is contactomorphic to Euclidean space.
-/
import Canon.Knot.Sphere
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.Stereographic

/-!
# The standard contact structure of the three-sphere

The standard contact structure of the unit sphere of `ℂ²` is the kernel of the form
`x₁ dy₁ - y₁ dx₁ + x₂ dy₂ - y₂ dx₂`, where `z_j = x_j + i y_j`.  The Cayley transform of the unit
ball carries it, off one point, to the kernel of `dz + x dy - y dx` in `ℝ³`.  Written with the
stereographic projection, the map is `(x + i y, z) ↦ ((1 + i s) (x + i y), s)` of `ℝ³ = ℂ × ℝ` to
itself, where `s = 2 z / (1 + x² + y²)`.

* `FurtherNotions.TransverseSphere.sphereForm`: the contact form of the sphere;
* `FurtherNotions.TransverseSphere.spaceMap`: the map of space, joined to the identity by a family;
* `FurtherNotions.TransverseSphere.sphereForm_deriv`: it carries the one contact form to a positive
  multiple of the other.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace FurtherNotions.TransverseSphere

/-- The standard contact form `x₁ dy₁ - y₁ dx₁ + x₂ dy₂ - y₂ dx₂` of the unit sphere of `ℂ²`. -/
def sphereForm (p v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  p 0 * v 1 - p 1 * v 0 + (p 2 * v 3 - p 3 * v 2)

/-- The last coordinate of `spaceMap u x`: `z` for `u = 0` and `2 z / (1 + x² + y²)` for
`u = 1`. -/
def height (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 2 * (1 - u + 2 * u / (1 + x 0 ^ 2 + x 1 ^ 2))

/-- A family of maps of space: the identity for `u = 0`; for `u = 1` the map that carries the
standard contact structure of space to that of the sphere seen by stereographic projection. -/
def spaceMap (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 - u * height u x * x 1, x 1 + u * height u x * x 0, height u x]

/-- The inverse of `spaceMap u`. -/
def spaceInv (u : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(y 0 + u * y 2 * y 1) / (1 + (u * y 2) ^ 2), (y 1 - u * y 2 * y 0) / (1 + (u * y 2) ^ 2),
    y 2 / (1 - u + 2 * u / (1 + (y 0 ^ 2 + y 1 ^ 2) / (1 + (u * y 2) ^ 2)))]

/-- The factor of the last coordinate is positive. -/
theorem factor_pos {u a : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : 0 < a) :
    0 < 1 - u + 2 * u / a := by
  rcases hu.2.eq_or_lt with rfl | h1
  · simp only [sub_self, zero_add]
    positivity
  · have h2 : 0 ≤ 2 * u / a := div_nonneg (by linarith [hu.1]) ha.le
    linarith

/-- The map `spaceInv u` undoes `spaceMap u` for `0 ≤ u ≤ 1`. -/
theorem spaceInv_spaceMap {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 3)) :
    spaceInv u (spaceMap u x) = x := by
  have h : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
  have hg : 0 < 1 - u + 2 * u / (1 + x 0 ^ 2 + x 1 ^ 2) := factor_pos hu h
  have h1 : 0 < 1 + (u * height u x) ^ 2 := by positivity
  have hr : ((x 0 - u * height u x * x 1) ^ 2 + (x 1 + u * height u x * x 0) ^ 2) /
      (1 + (u * height u x) ^ 2) = x 0 ^ 2 + x 1 ^ 2 := by
    field_simp
    ring
  ext i
  fin_cases i
  · simp [spaceInv, spaceMap]
    field_simp
    ring
  · simp [spaceInv, spaceMap]
    field_simp
    ring
  · simp only [spaceInv, spaceMap]
    simp [hr]
    rw [← add_assoc, height, mul_div_assoc, div_self hg.ne', mul_one]

/-- The map `spaceMap 1` undoes `spaceInv 1`. -/
theorem spaceMap_spaceInv_one (y : EuclideanSpace ℝ (Fin 3)) :
    spaceMap 1 (spaceInv 1 y) = y := by
  have h1 : 0 < 1 + (1 * y 2) ^ 2 := by positivity
  have hr : (spaceInv 1 y 0) ^ 2 + (spaceInv 1 y 1) ^ 2 =
      (y 0 ^ 2 + y 1 ^ 2) / (1 + (1 * y 2) ^ 2) := by
    simp [spaceInv]
    field_simp
    ring
  have hh : height 1 (spaceInv 1 y) = y 2 := by
    have h2 : 0 < 1 + (y 0 ^ 2 + y 1 ^ 2) / (1 + (1 * y 2) ^ 2) := by positivity
    rw [height, add_assoc, hr]
    simp [spaceInv]
    field_simp
  ext i
  fin_cases i
  · simp [spaceMap, hh]
    simp [spaceInv]
    field_simp
    ring
  · simp [spaceMap, hh]
    simp [spaceInv]
    field_simp
    ring
  · simp [spaceMap, hh]

/-- The map `spaceMap 1` followed by the inverse stereographic projection, in coordinates. -/
theorem stereoInv_spaceMap_one (x : EuclideanSpace ℝ (Fin 3)) :
    (stereoInv (spaceMap 1 x) : EuclideanSpace ℝ (Fin 4)) =
      ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 2 ^ 2)⁻¹ •
        !₂[2 * (x 0 * (1 + x 0 ^ 2 + x 1 ^ 2) - 2 * x 1 * x 2),
          2 * (x 1 * (1 + x 0 ^ 2 + x 1 ^ 2) + 2 * x 0 * x 2), 4 * x 2,
          (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 2 ^ 2 - 2 * (1 + x 0 ^ 2 + x 1 ^ 2)] := by
  have h : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
  have h2 : 0 < (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 2 ^ 2 := by positivity
  have h3 : ‖spaceMap 1 x‖ ^ 2 =
      ((1 + x 0 ^ 2 + x 1 ^ 2) ^ 2 + 4 * x 2 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) - 1 := by
    rw [norm_sq_eq_sum_three]
    simp [spaceMap, height]
    field_simp
    ring
  rw [stereoInv_apply, h3]
  ext i
  fin_cases i <;> simp [spaceMap, height] <;> field_simp <;> ring

/-- The contact form of the sphere on a moving multiple of a moving vector. -/
theorem sphereForm_smul (a a' : ℝ) (p v : EuclideanSpace ℝ (Fin 4)) :
    sphereForm (a • p) (a • v + a' • p) = a ^ 2 * sphereForm p v := by
  simp [sphereForm]
  ring

/-- The derivative of a curve of `ℝ⁴` given by its coordinates. -/
theorem hasDerivAt_four {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => (!₂[a s, b s, c s, d s] : EuclideanSpace ℝ (Fin 4)))
      !₂[a', b', c', d'] t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption)

/-- The map `spaceMap 1` followed by the inverse stereographic projection carries the standard
contact structure of space to that of the sphere. -/
theorem sphereForm_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : HasDerivAt γ v t) :
    sphereForm (stereoInv (spaceMap 1 (γ t)))
        (deriv (fun s => (stereoInv (spaceMap 1 (γ s)) : EuclideanSpace ℝ (Fin 4))) t) =
      4 / ((1 + γ t 0 ^ 2 + γ t 1 ^ 2) ^ 2 + 4 * γ t 2 ^ 2) * standardContactForm (γ t) v := by
  have hc : ∀ i, HasDerivAt (fun s => γ s i) (v i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  have hq : HasDerivAt (fun s => 1 + γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * γ t 0 * v 0 + 2 * γ t 1 * v 1) t :=
    ((((hc 0).pow 2).const_add 1).add ((hc 1).pow 2)).congr_deriv (by simp)
  have hQ : HasDerivAt (fun s => (1 + γ s 0 ^ 2 + γ s 1 ^ 2) ^ 2 + 4 * γ s 2 ^ 2)
      (2 * (1 + γ t 0 ^ 2 + γ t 1 ^ 2) * (2 * γ t 0 * v 0 + 2 * γ t 1 * v 1) +
        4 * (2 * γ t 2 * v 2)) t :=
    ((hq.pow 2).add (((hc 2).pow 2).const_mul 4)).congr_deriv (by simp)
  have hQ0 : 0 < (1 + γ t 0 ^ 2 + γ t 1 ^ 2) ^ 2 + 4 * γ t 2 ^ 2 := by positivity
  have hP : HasDerivAt (fun s => (!₂[2 * (γ s 0 * (1 + γ s 0 ^ 2 + γ s 1 ^ 2) - 2 * γ s 1 * γ s 2),
      2 * (γ s 1 * (1 + γ s 0 ^ 2 + γ s 1 ^ 2) + 2 * γ s 0 * γ s 2), 4 * γ s 2,
      (1 + γ s 0 ^ 2 + γ s 1 ^ 2) ^ 2 + 4 * γ s 2 ^ 2 - 2 * (1 + γ s 0 ^ 2 + γ s 1 ^ 2)] :
        EuclideanSpace ℝ (Fin 4))) _ t := hasDerivAt_four
    ((((hc 0).mul hq).sub (((hc 1).const_mul 2).mul (hc 2))).const_mul 2)
    ((((hc 1).mul hq).add (((hc 0).const_mul 2).mul (hc 2))).const_mul 2)
    ((hc 2).const_mul 4) (hQ.sub (hq.const_mul 2))
  have hd := ((hQ.fun_inv hQ0.ne').fun_smul hP).deriv
  simp only [stereoInv_spaceMap_one]
  refine (congrArg (sphereForm _) hd).trans ?_
  rw [sphereForm_smul]
  simp [sphereForm, standardContactForm]
  field_simp
  ring

end FurtherNotions.TransverseSphere
