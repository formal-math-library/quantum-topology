import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Sum
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Coordinates on the 3-sphere for the plumbing of a torus knot

The plumbing of a torus knot starts from the great circle with two meridian circles, which the
twist along the great circle and a rotation carry to the two axes.

## Main results

* `Plumbing.TorusModel.eq_tubeMap_of_coords`: a point from its two complex coordinates.
* `Plumbing.TorusModel.tilt`: the rotation.
* `Plumbing.TorusModel.unwind`: the inverse of the twist along the great circle.
-/

open scoped Manifold ContDiff
open Metric Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace Plumbing.TorusModel

/-- The first complex coordinate. -/
abbrev zS (x : S3) : ℂ := zCoord (x : EuclideanSpace ℝ (Fin 4))

/-- The second complex coordinate. -/
abbrev wS (x : S3) : ℂ := wCoord (x : EuclideanSpace ℝ (Fin 4))

/-- A point of the sphere is determined by its two complex coordinates. -/
theorem ext_zS_wS {x y : S3} (hz : zS x = zS y) (hw : wS x = wS y) : x = y :=
  Subtype.ext (by rw [← ofCoords_zCoord_wCoord (x : EuclideanSpace ℝ (Fin 4)),
    ← ofCoords_zCoord_wCoord (y : EuclideanSpace ℝ (Fin 4))]; exact congrArg₂ ofCoords hz hw)

/-- The first coordinate in a tube around the great circle. -/
theorem zS_tubeMap (k : ℤ) (p : ℝ × ℂ) :
    zS (tubeMap k p) = ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) :=
  zCoord_tubeFun k p

/-- The second coordinate in a tube around the great circle. -/
theorem wS_tubeMap (k : ℤ) (p : ℝ × ℂ) :
    wS (tubeMap k p) = ((rho p)⁻¹ : ℝ) * (Complex.exp ((k : ℂ) * p.1 * Complex.I) * p.2) :=
  wCoord_tubeFun k p

/-- The absolute value of the first coordinate in a tube. -/
theorem norm_zS_tubeMap (k : ℤ) (p : ℝ × ℂ) : ‖zS (tubeMap k p)‖ = (rho p)⁻¹ :=
  norm_zCoord_tubeFun k p

/-- The absolute value of the second coordinate in a tube. -/
theorem norm_wS_tubeMap (k : ℤ) (p : ℝ × ℂ) : ‖wS (tubeMap k p)‖ = (rho p)⁻¹ * ‖p.2‖ := by
  rw [wS, coe_tubeMap, wCoord_tubeFun, norm_mul, Complex.norm_real, norm_twist,
    Real.norm_of_nonneg (inv_pos.2 (rho_pos p)).le]

/-- A point with coordinates proportional to `(e^{iθ}, w)` is the point `(θ, w)` of the standard
tube. -/
theorem eq_tubeMap_of_coords {x : S3} {r θ : ℝ} (hr : 0 < r) {w : ℂ}
    (hz : zS x = r * Complex.exp (θ * Complex.I)) (hw : wS x = r * w) :
    x = tubeMap 0 (θ, w) := by
  have h1 : ‖zS x‖ ^ 2 + ‖wS x‖ ^ 2 = 1 := norm_sq_coords x
  rw [hz, hw, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at h1
  have h2 := rho_sq ((θ, w) : ℝ × ℂ)
  have h3 : r = (rho ((θ, w) : ℝ × ℂ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ((sq_eq_sq₀ (mul_nonneg hr.le (rho_pos _).le) zero_le_one).1 ?_)
    rw [mul_pow, h2, one_pow]
    linear_combination h1
  refine ext_zS_wS ?_ ?_
  · rw [hz, zS_tubeMap, h3]
  · rw [hw, wS_tubeMap, h3]
    simp

/-- Every point off both axes is a point of the punctured standard tube. -/
theorem exists_tubeMap_eq {x : S3} (hz : zS x ≠ 0) :
    x = tubeMap 0 ((zS x).arg, wS x / ‖zS x‖) := by
  refine eq_tubeMap_of_coords (norm_pos_iff.2 hz) (Complex.norm_mul_exp_arg_mul_I _).symm ?_
  rw [mul_div_cancel₀]
  exact_mod_cast norm_ne_zero_iff.2 hz

/-- The two coordinates exchanged. -/
def swap (x : S3) : S3 := Manifold.sphereEquiv Manifold.swapPairs x

/-- The exchange puts the second coordinate first. -/
theorem zS_swap (x : S3) : zS (swap x) = wS x := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, swap, Manifold.swapPairs_apply, Manifold.coe_sphereEquiv]

/-- The exchange puts the first coordinate second. -/
theorem wS_swap (x : S3) : wS (swap x) = zS x := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, swap, Manifold.swapPairs_apply, Manifold.coe_sphereEquiv]

/-- The exchange is an involution. -/
theorem swap_swap (x : S3) : swap (swap x) = x :=
  ext_zS_wS (by rw [zS_swap, wS_swap]) (by rw [wS_swap, zS_swap])

/-- The turn of the plane of the two complex coordinates by the angle `φ`. -/
def turnLinear (φ : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[Real.cos φ * x 0 + Real.sin φ * x 2, Real.cos φ * x 1 + Real.sin φ * x 3,
    -(Real.sin φ * x 0) + Real.cos φ * x 2, -(Real.sin φ * x 1) + Real.cos φ * x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- A turn preserves the norm. -/
theorem norm_turnLinear (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖turnLinear φ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp [turnLinear]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq φ

/-- The turn, as an isometry. -/
def turn (φ : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv ⟨turnLinear φ, norm_turnLinear φ⟩ rfl

/-- The isometry of a turn acts by the linear map. -/
theorem turn_apply (φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turn φ x = turnLinear φ x := rfl

/-- Turns add their angles. -/
theorem turnLinear_add (φ ψ : ℝ) : turnLinear (φ + ψ) = turnLinear φ ∘ₗ turnLinear ψ := by
  refine LinearMap.ext fun x => ?_
  ext i
  fin_cases i <;> simp [turnLinear, Real.cos_add, Real.sin_add] <;> ring

/-- The turn by zero is the identity. -/
theorem turnLinear_zero : turnLinear 0 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  ext i
  fin_cases i <;> simp [turnLinear]

/-- A turn has positive determinant. -/
theorem det_turn_pos (φ : ℝ) :
    0 < LinearMap.det ((turn φ).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  change 0 < LinearMap.det (turnLinear φ)
  have h : LinearMap.det (turnLinear (φ / 2)) * LinearMap.det (turnLinear (-(φ / 2))) = 1 := by
    rw [← map_mul, Module.End.mul_eq_comp, ← turnLinear_add, add_neg_cancel, turnLinear_zero,
      LinearMap.det_id]
  rw [← add_halves φ, turnLinear_add, LinearMap.det_comp]
  exact mul_self_pos.2 (left_ne_zero_of_mul_eq_one h)

/-- The angle whose tangent is one half. -/
def tiltAngle : ℝ := Real.arctan (1 / 2)

/-- The cosine of the tilt angle is positive. -/
theorem cos_tiltAngle_pos : 0 < Real.cos tiltAngle := Real.cos_arctan_pos _

/-- The sine of the tilt angle is half its cosine. -/
theorem sin_tiltAngle : Real.sin tiltAngle = Real.cos tiltAngle / 2 := by
  have h : Real.tan tiltAngle = 1 / 2 := Real.tan_arctan (1 / 2)
  rw [Real.tan_eq_sin_div_cos, div_eq_iff cos_tiltAngle_pos.ne'] at h
  rw [h]
  ring

/-- The turn by `tiltAngle`. -/
def tilt (x : S3) : S3 := Manifold.sphereEquiv (turn tiltAngle) x

/-- Its inverse. -/
def untilt (x : S3) : S3 := Manifold.sphereEquiv (turn (-tiltAngle)) x

/-- Tilting undoes untilting. -/
theorem tilt_untilt (x : S3) : tilt (untilt x) = x := by
  refine Subtype.ext ?_
  change turnLinear tiltAngle (turnLinear (-tiltAngle) x) = x
  rw [← LinearMap.comp_apply, ← turnLinear_add, add_neg_cancel, turnLinear_zero, LinearMap.id_apply]

/-- Untilting undoes tilting. -/
theorem untilt_tilt (x : S3) : untilt (tilt x) = x := by
  refine Subtype.ext ?_
  change turnLinear (-tiltAngle) (turnLinear tiltAngle x) = x
  rw [← LinearMap.comp_apply, ← turnLinear_add, neg_add_cancel, turnLinear_zero, LinearMap.id_apply]

/-- The first coordinate of a tilted point. -/
theorem zS_tilt (x : S3) :
    zS (tilt x) = (Real.cos tiltAngle : ℂ) * (zS x + wS x / 2) := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, tilt, turn_apply, turnLinear, Manifold.coe_sphereEquiv,
      sin_tiltAngle, Complex.cos_ofReal_re] <;> ring

/-- The second coordinate of a tilted point. -/
theorem wS_tilt (x : S3) :
    wS (tilt x) = (Real.cos tiltAngle : ℂ) * (-zS x / 2 + wS x) := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, tilt, turn_apply, turnLinear, Manifold.coe_sphereEquiv,
      sin_tiltAngle, Complex.cos_ofReal_re] <;> ring

/-- The first coordinate of an untilted point. -/
theorem zS_untilt (x : S3) :
    zS (untilt x) = (Real.cos tiltAngle : ℂ) * (zS x - wS x / 2) := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, untilt, turn_apply, turnLinear, Manifold.coe_sphereEquiv,
      sin_tiltAngle, Complex.cos_ofReal_re] <;> ring

/-- The second coordinate of an untilted point. -/
theorem wS_untilt (x : S3) :
    wS (untilt x) = (Real.cos tiltAngle : ℂ) * (zS x / 2 + wS x) := by
  apply Complex.ext <;>
    simp [zS, wS, zCoord, wCoord, untilt, turn_apply, turnLinear, Manifold.coe_sphereEquiv,
      sin_tiltAngle, Complex.cos_ofReal_re] <;> ring

/-- A linear isometry restricts to a smooth map of the sphere. -/
theorem contMDiff_sphereEquiv (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv A : S3 → S3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (Manifold.contMDiff_sphereEquiv A).of_le le_top

/-- Tilting preserves orientation. -/
theorem preserves_tilt :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) tilt :=
  (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_turn_pos _)

/-- Untilting preserves orientation. -/
theorem preserves_untilt :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) untilt :=
  (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_turn_pos _)

/-- Exchanging the two coordinates preserves orientation. -/
theorem preserves_swap :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) swap :=
  (Manifold.preserves_sphereEquiv_iff 3 _).2 (by
    rw [Manifold3.TorusKnotSum.det_swapPairs]; exact one_pos)

open scoped Classical in
/-- The inverse of `unknotTwist`. -/
def unwind (x : S3) : S3 :=
  if h : x ∈ greatCircle.complement then twistMap 1 ⟨x, h⟩ else x

/-- Unwinding is the inverse twist off the great circle. -/
theorem unwind_coe (y : greatCircle.complement) : unwind y = twistMap 1 y := dif_pos y.2

/-- Unwinding keeps the complement of the great circle. -/
theorem unwind_mem_complement {x : S3} (hx : x ∈ greatCircle.complement) :
    unwind x ∈ greatCircle.complement := by
  rw [unwind_coe ⟨x, hx⟩]
  exact twistMap_mem_complement 1 _

/-- The twist keeps the complement of the great circle. -/
theorem unknotTwist_mem_complement {x : S3} (hx : x ∈ greatCircle.complement) :
    unknotTwist x ∈ greatCircle.complement := by
  rw [unknotTwist_coe ⟨x, hx⟩]
  exact twistMap_mem_complement (-1) _

/-- The twist undoes unwinding. -/
theorem unknotTwist_unwind {x : S3} (hx : x ∈ greatCircle.complement) :
    unknotTwist (unwind x) = x := by
  rw [unwind_coe ⟨x, hx⟩, unknotTwist_coe ⟨_, twistMap_mem_complement 1 _⟩]
  exact congrArg Subtype.val (twistSelf_twistSelf 1 ⟨x, hx⟩)

/-- Unwinding undoes the twist. -/
theorem unwind_unknotTwist {x : S3} (hx : x ∈ greatCircle.complement) :
    unwind (unknotTwist x) = x := by
  rw [unknotTwist_coe ⟨x, hx⟩, unwind_coe ⟨_, twistMap_mem_complement (-1) _⟩]
  exact congrArg Subtype.val (twistSelf_twistSelf (-1) ⟨x, hx⟩)

/-- Unwinding turns the first coordinate back by the phase of the second. -/
theorem zS_unwind {x : S3} (hx : wS x ≠ 0) : zS (unwind x) = zS x * (phase (wS x))⁻¹ := by
  have h := (mem_complement_greatCircle x).2 hx
  rw [unwind_coe ⟨x, h⟩, zS, coe_twistMap, zCoord_twistFun, zpow_neg, zpow_one]

/-- Unwinding keeps the second coordinate. -/
theorem wS_unwind {x : S3} (hx : wS x ≠ 0) : wS (unwind x) = wS x := by
  have h := (mem_complement_greatCircle x).2 hx
  rw [unwind_coe ⟨x, h⟩, wS, coe_twistMap, wCoord_twistFun]

/-- The twist turns the first coordinate by the phase of the second. -/
theorem zS_unknotTwist {x : S3} (hx : wS x ≠ 0) : zS (unknotTwist x) = zS x * phase (wS x) := by
  have h := (mem_complement_greatCircle x).2 hx
  rw [unknotTwist_coe ⟨x, h⟩, zS, coe_twistMap, zCoord_twistFun, neg_neg, zpow_one]

/-- The twist keeps the second coordinate. -/
theorem wS_unknotTwist {x : S3} (hx : wS x ≠ 0) : wS (unknotTwist x) = wS x := by
  have h := (mem_complement_greatCircle x).2 hx
  rw [unknotTwist_coe ⟨x, h⟩, wS, coe_twistMap, wCoord_twistFun]

/-- Unwinding is smooth off the great circle. -/
theorem contMDiffAt_unwind {x : S3} (hx : x ∈ greatCircle.complement) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ unwind x := by
  refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : greatCircle.complement))).1 ?_
  rw [show (fun y : greatCircle.complement => unwind y) = twistMap 1 from funext unwind_coe]
  exact (contMDiff_twistMap 1).contMDiffAt

/-- Unwinding preserves orientation off the great circle. -/
theorem preservesAt_unwind {x : S3} (hx : x ∈ greatCircle.complement) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) unwind x := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
    ((Manifold.sphereOrientation 3).restrictOpens_preserves greatCircle.complement ⟨x, hx⟩) ?_
    ((contMDiffAt_unwind hx).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [show (unwind ∘ Subtype.val : greatCircle.complement → S3) = twistMap 1 from funext unwind_coe]
  exact twistMap_preserves 1 _ ⟨x, hx⟩

end Plumbing.TorusModel

end
