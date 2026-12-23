/-
The tangent planes of a projected conormal torus and their squared phases.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.WeightUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant

/-!
# The tangent planes of a projected conormal torus

At a point of the lift of a knot with covector `p`, unit tangent `T` and normal curvature `κ` the
tangent plane of the Lagrangian projection only depends on `p`, `T`, `κ` and the height `z` of the
point in the direction of `p`.  Its squared phase has a lift that is continuous in these data.

## Main definitions

* `KnotContact.spherePlane p T κ z`, `KnotContact.spherePhase κ z`: the plane and the lift.
-/

open EmbeddedKahler Module
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- A vector of three-space as a real vector of the complexification. -/
def realVector (v : Space) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun j => (v j : ℂ)

/-- The two vectors that span the plane. -/
def sphereFrame (p T : Space) (κ z : ℝ) : Fin 2 → EuclideanSpace ℂ (Fin 3) :=
  ![(-κ + (1 + z * κ) * Complex.I : ℂ) • realVector T,
    (1 - z * Complex.I : ℂ) • realVector (cross T p)]

/-- The tangent plane of the Lagrangian projection of a conormal torus at a point of height `z` with
covector `p`, where the knot has the unit tangent `T` and the curvature `κ` in the direction `p`. -/
def spherePlane (p T : Space) (κ z : ℝ) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℝ (Set.range (sphereFrame p T κ z))

/-- A lift of the squared phase of the plane. -/
def spherePhase (κ z : ℝ) : ℝ :=
  1 / 2 + (Complex.arg (1 + (z + Complex.I) * κ) - Real.arctan z) / Real.pi

variable {p T : Space} {κ z : ℝ}

theorem inner_realVector (v w : Space) : inner ℂ (realVector v) (realVector w) = (⟪v, w⟫ : ℝ) := by
  simp [realVector, PiLp.inner_apply, Fin.sum_univ_three]

theorem realVector_ne_zero {v : Space} (hv : ‖v‖ = 1) : realVector v ≠ 0 := fun h => by
  have h1 := inner_realVector v v
  rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hv] at h1
  norm_num at h1

/-- Two complex vectors are equal if their real and imaginary parts are. -/
theorem realVector_add_I_smul_inj {v w v' w' : Space} :
    realVector v + Complex.I • realVector w = realVector v' + Complex.I • realVector w' ↔
      v = v' ∧ w = w' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' (j : Fin 3) := congrArg (fun ζ : EuclideanSpace ℂ (Fin 3) => ζ j) h
  exact ⟨PiLp.ext fun j => by simpa [realVector] using congrArg Complex.re (h' j),
    PiLp.ext fun j => by simpa [realVector] using congrArg Complex.im (h' j)⟩

/-- The vectors of the plane. -/
theorem mem_spherePlane_iff {ζ : EuclideanSpace ℂ (Fin 3)} : ζ ∈ spherePlane p T κ z ↔
    ∃ (b : ℝ) (w : Space), (∃ d : ℝ, w = -(b * κ) • T + d • cross T p) ∧
      ζ = realVector w + Complex.I • realVector (b • T - z • w) := by
  have h (b d : ℝ) : b • sphereFrame p T κ z 0 + d • sphereFrame p T κ z 1 =
      realVector (-(b * κ) • T + d • cross T p) +
        Complex.I • realVector (b • T - z • (-(b * κ) • T + d • cross T p)) := by
    ext j
    simp [sphereFrame, realVector]
    ring
  rw [spherePlane, Submodule.mem_span_range_iff_exists_fun]
  simp only [Fin.sum_univ_two, h]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, _, ⟨c 1, rfl⟩, rfl⟩
  · rintro ⟨b, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨![b, d], rfl⟩

/-- The inner product in coordinates. -/
theorem ofReal_inner (v w : Space) :
    ((⟪v, w⟫ : ℝ) : ℂ) = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The area of the frame. -/
theorem volume_sphereFrame (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (h : ⟪p, T⟫ = 0) :
    AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det (realVector p)
        (sphereFrame p T κ z) = -((-κ + (1 + z * κ) * Complex.I) * (1 - z * Complex.I)) := by
  have h1 := ofReal_inner p p
  have h2 := ofReal_inner T T
  have h3 := ofReal_inner p T
  rw [real_inner_self_eq_norm_sq, hp] at h1
  rw [real_inner_self_eq_norm_sq, hT] at h2
  rw [h] at h3
  rw [AlternatingMap.curryLeft_apply_apply, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, sphereFrame, realVector, cross, crossProduct] at h1 h2 h3 ⊢
  linear_combination (-κ + (1 + z * κ) * Complex.I) * (1 - z * Complex.I) *
    ((T 0 * T 0 + T 1 * T 1 + T 2 * T 2) * h1 + h2 - (p 0 * T 0 + p 1 * T 1 + p 2 * T 2) * h3)

/-- The factor of the tangent vector is never a negative real number. -/
theorem one_add_mul_mem_slitPlane (κ z : ℝ) : (1 + (z + Complex.I) * κ : ℂ) ∈ Complex.slitPlane := by
  rcases eq_or_ne κ 0 with rfl | h
  · simp
  · exact .inr (by simpa using h)

/-- The frame is a real basis of the plane, with the squared phase given by `spherePhase`. -/
theorem hasSquaredPhase_spherePlane (hp : ‖p‖ = 1) (hT : ‖T‖ = 1) (h : ⟪p, T⟫ = 0) (κ z : ℝ) :
    HasSquaredPhase
      (AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det (realVector p))
      (spherePlane p T κ z) (Circle.exp (2 * Real.pi * spherePhase κ z)) := by
  have hv := volume_sphereFrame (κ := κ) (z := z) hp hT h
  set ω := AlternatingMap.curryLeft (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.det (realVector p)
  set a : ℂ := 1 + (z + Complex.I) * κ with ha
  set b : ℂ := 1 - z * Complex.I with hb
  have ha0 : a ≠ 0 := Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane κ z)
  have hb0 : b ≠ 0 := fun h0 => by simpa [hb] using congrArg Complex.re h0
  have hab : ω (sphereFrame p T κ z) = -(Complex.I * a * b) := by
    rw [hv]
    linear_combination κ * b * Complex.I_sq
  have hv0 : ω (sphereFrame p T κ z) ≠ 0 := by
    simp [hab, ha0, hb0]
  have hl : LinearIndependent ℝ (sphereFrame p T κ z) :=
    LinearIndependent.restrict_scalars' ℝ (K := ℂ) (not_not.1 fun hd =>
      hv0 (AlternatingMap.map_linearDependent _ _ hd))
  have hs : (fun i => (Basis.span hl i : EuclideanSpace ℂ (Fin 3))) = sphereFrame p T κ z :=
    funext fun i => congrArg _ (Basis.span_apply hl i)
  rw [spherePlane]
  refine ⟨Basis.span hl, (congrArg ω hs).trans_ne hv0, ?_⟩
  have harg : Complex.arg b = -Real.arctan z := by
    have h1 := Complex.tan_arg b
    have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by simp [hb] : 0 < b.re)))
    rw [← Real.arctan_tan h2.1 h2.2, h1]
    simp [hb]
  have e1 := Complex.norm_mul_exp_arg_mul_I a
  have e2 := Complex.norm_mul_exp_arg_mul_I b
  have hn : ‖ω (sphereFrame p T κ z)‖ = ‖a‖ * ‖b‖ := by
    simp [hab]
  have ha1 : (‖a‖ : ℂ) ≠ 0 := by simpa
  have hb1 : (‖b‖ : ℂ) ≠ 0 := by simpa
  have hE : (Circle.exp (2 * Real.pi * spherePhase κ z) : ℂ) =
      -(Complex.exp (a.arg * Complex.I) ^ 2 * Complex.exp (b.arg * Complex.I) ^ 2) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, neg_eq_neg_one_mul,
      ← Complex.exp_pi_mul_I, ← Complex.exp_add, Circle.coe_exp, harg, spherePhase, ← ha]
    congr 1
    have := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hsq : (-(Complex.I * a * b)) ^ 2 = -((‖a‖ * Complex.exp (a.arg * Complex.I)) ^ 2 *
      (‖b‖ * Complex.exp (b.arg * Complex.I)) ^ 2) := by
    rw [e1, e2]
    linear_combination a ^ 2 * b ^ 2 * Complex.I_sq
  rw [hs, hn, hab, hE, hsq, eq_div_iff (by simp [ha0, hb0])]
  push_cast
  ring

end KnotContact

end
