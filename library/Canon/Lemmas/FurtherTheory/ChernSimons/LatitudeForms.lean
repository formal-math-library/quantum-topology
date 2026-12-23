/-
The invariant forms of the unit quaternions and the latitude spheres.
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.LatitudeSphere

/-!
# The level forms of `SU(2)`

The invariant form `-(k/8π²) Tr` of the unit quaternions, and the integral of its Wess–Zumino
three-form over the ball that a latitude sphere bounds.

## Main results

* `FurtherTheory.UnitQuaternion.levelForm`: the form of level `k`.
* `FurtherTheory.UnitQuaternion.chainIntegral_levelForm`: the integral over the ball.
* `FurtherTheory.UnitQuaternion.chainBoundary_latitudeBall_eq_sub`: the boundary of the ball is the
  latitude sphere less a constant sphere.
* `FurtherTheory.UnitQuaternion.latitudeMap_mul_self`: the square of a latitude sphere.
-/

open Metric Quaternion LieGroup Manifold
open scoped Quaternion Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.UnitQuaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere

/-- The invariant form `-(k/8π²) Tr` of the unit quaternions. -/
def levelForm (k : ℝ) : InvariantQuadraticForm (𝓡 3) (sphere (0 : ℍ) 1) :=
  -(k / (8 * π ^ 2)) • unitTrace

/-- The Wess–Zumino three-form of the form of level `k`. -/
theorem wessZuminoThreeForm_levelForm (k : ℝ) : (levelForm k).wessZuminoThreeForm =
    -(k / (8 * π ^ 2)) • unitTrace.wessZuminoThreeForm := by
  funext g
  ext v
  have h : ∀ x y, (levelForm k).trCLM x y = -(k / (8 * π ^ 2)) * unitTrace.trCLM x y :=
    fun _ _ => rfl
  show (48 * π ^ 2)⁻¹ * wedgeOne (𝓡 3) (levelForm k).trCLM (leftMaurerCartan (𝓡 3))
      (wedgeOne (𝓡 3) (lieBracketCLM (𝓡 3) (sphere (0 : ℍ) 1)) (leftMaurerCartan (𝓡 3))
        (leftMaurerCartan (𝓡 3))) g v =
    -(k / (8 * π ^ 2)) * ((48 * π ^ 2)⁻¹ * wedgeOne (𝓡 3) unitTrace.trCLM (leftMaurerCartan (𝓡 3))
      (wedgeOne (𝓡 3) (lieBracketCLM (𝓡 3) (sphere (0 : ℍ) 1)) (leftMaurerCartan (𝓡 3))
        (leftMaurerCartan (𝓡 3))) g v)
  rw [wedgeOne_apply, wedgeOne_apply, mul_left_comm]
  simp only [h, Finset.mul_sum, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The integral of the three-form over the ball that a latitude sphere bounds. -/
theorem chainIntegral_levelForm (k a : ℝ) :
    chainIntegral (𝓡 3) (levelForm k).wessZuminoThreeForm (Finsupp.single (latitudeBall a) 1) =
      k * (a - Real.sin a * Real.cos a) / (8 * π ^ 3) := by
  rw [wessZuminoThreeForm_levelForm, chainIntegral_const_smul, chainIntegral_latitudeBall]
  field_simp

/-- The latitude sphere of angle zero is a constant map. -/
theorem latitudeMap_zero : latitudeMap 0 = fun _ => 1 :=
  funext fun u => Subtype.ext (by
    show Real.cos 0 • (1 : ℍ) + Real.sin 0 • _ = 1
    rw [Real.cos_zero, Real.sin_zero, zero_smul, add_zero, one_smul])

/-- A constant map sends the fundamental cycle of the sphere to zero. -/
theorem pushChain_sphereCycle_eq_zero {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : ℍ) 1} (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {p : sphere (0 : ℍ) 1}
    (h : ∀ x, f x = p) : pushChain hf 2 sphereCycle = 0 := by
  have h : ∀ j, (sphereFace j).map hf = (sphereFace 0).map hf := fun j =>
    Subtype.ext (funext fun t => (h _).trans (h _).symm)
  rw [sphereCycle, map_sum]
  simp only [map_smul, pushChain_single, h, ← Finset.sum_smul]
  simp [Fin.sum_univ_four]

/-- The boundary of the ball is the latitude sphere less a constant sphere. -/
theorem chainBoundary_latitudeBall_eq_sub (a : ℝ) :
    chainBoundary 2 (Finsupp.single (latitudeBall a) 1) =
      pushChain (contMDiff_latitudeMap a) 2 sphereCycle -
        pushChain (contMDiff_latitudeMap 0) 2 sphereCycle := by
  rw [chainBoundary_latitudeBall,
    pushChain_sphereCycle_eq_zero (contMDiff_latitudeMap 0) (congrFun latitudeMap_zero), sub_zero]

/-- The ball that is the whole group has no boundary. -/
theorem chainBoundary_latitudeBall_pi :
    chainBoundary 2 (Finsupp.single (latitudeBall π) 1) = 0 := by
  rw [chainBoundary_latitudeBall]
  refine pushChain_sphereCycle_eq_zero (contMDiff_latitudeMap π) (p := -1) fun x =>
    Subtype.ext ?_
  show Real.cos π • (1 : ℍ) + Real.sin π • _ = -1
  rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul]

/-- The square of a latitude sphere. -/
theorem latitudeMap_mul_self (a : ℝ) : latitudeMap a * latitudeMap a = latitudeMap (2 * a) := by
  funext u
  have hu : ofEuclidean (u : EuclideanSpace ℝ (Fin 3)) * ofEuclidean u = -1 := by
    have h : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 u.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [ofEuclidean_components]
    ext <;> simp <;> linarith
  refine Subtype.ext ?_
  show (Real.cos a • (1 : ℍ) + Real.sin a • ofEuclidean u) *
    (Real.cos a • (1 : ℍ) + Real.sin a • ofEuclidean u) =
      Real.cos (2 * a) • (1 : ℍ) + Real.sin (2 * a) • ofEuclidean u
  rw [Real.cos_two_mul', Real.sin_two_mul, add_mul, mul_add, mul_add, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, hu, one_mul, one_mul, mul_one]
  module

end FurtherTheory.UnitQuaternion
