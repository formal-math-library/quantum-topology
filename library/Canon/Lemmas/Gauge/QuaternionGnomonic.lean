/-
The central projection of a hemisphere of unit quaternions, and the triple product of its
derivatives.
-/
import Mathlib
import Canon.Lemmas.Gauge.QuaternionMatrix

/-!
# The central projection of a hemisphere of unit quaternions

The unit quaternions with positive real part are parametrised by Euclidean three-space: a
vector `y` is sent to the quaternion `1 + y`, with `y` read as a quaternion with zero real part,
divided by its norm. The file records this parametrisation and computes the trace of the
triple product of its derivatives, translated to the identity, in the coordinate directions:
the density, in this parametrisation, of the cubic form of the left-invariant form of the unit
quaternions.

## Main definitions

* `Quaternion.pureCLM`: the quaternion with zero real part and given coordinates.
* `Quaternion.gnomonic`: the parametrisation.

## Main results

* `Quaternion.norm_gnomonic`, `Quaternion.re_gnomonic_pos`: its values are unit quaternions
  with positive real part.
* `Quaternion.gnomonic_injective`, `Quaternion.gnomonic_of_norm_eq_one`: it is a bijection
  onto them.
* `Quaternion.contDiff_gnomonic`, `Quaternion.hasFDerivAt_gnomonic`: it is smooth, with its
  derivative.
* `Quaternion.trace_gnomonic_triple`: the trace of the triple product at `y` is
  `-4 / (1 + ‖y‖ ^ 2) ^ 2`.
-/

open Matrix
open scoped Quaternion ContDiff

noncomputable section

namespace Quaternion

/-- The inverse of the central projection of the unit quaternions with positive real part onto
the quaternions with real part one: it sends `y` to the quaternion `1 + y` divided by its
norm. -/
def gnomonic (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • (⟨1, y 0, y 1, y 2⟩ : ℍ[ℝ])

/-- The quaternion with zero real part and given imaginary coordinates, as a continuous linear
map. -/
def pureCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (⟨0, y 0, y 1, y 2⟩ : ℍ[ℝ])
      map_add' := fun _ _ => Quaternion.ext _ _ (add_zero 0).symm rfl rfl rfl
      map_smul' := fun c _ => Quaternion.ext _ _ (mul_zero c).symm rfl rfl rfl }

/-- The real part of `pureCLM y` is zero. -/
theorem pureCLM_re (y : EuclideanSpace ℝ (Fin 3)) : (pureCLM y).re = 0 :=
  rfl

/-- The first imaginary coordinate of `pureCLM y`. -/
theorem pureCLM_imI (y : EuclideanSpace ℝ (Fin 3)) : (pureCLM y).imI = y 0 :=
  rfl

/-- The second imaginary coordinate of `pureCLM y`. -/
theorem pureCLM_imJ (y : EuclideanSpace ℝ (Fin 3)) : (pureCLM y).imJ = y 1 :=
  rfl

/-- The third imaginary coordinate of `pureCLM y`. -/
theorem pureCLM_imK (y : EuclideanSpace ℝ (Fin 3)) : (pureCLM y).imK = y 2 :=
  rfl

/-- The quaternion `gnomonic y` is `1 + y` divided by its norm. -/
theorem gnomonic_eq (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonic y = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • ((1 : ℍ[ℝ]) + pureCLM y) := by
  ext <;> simp [gnomonic, pureCLM_re, pureCLM_imI, pureCLM_imJ, pureCLM_imK]

/-- The number `1 + ‖y‖ ^ 2` is positive. -/
private theorem one_add_norm_sq_pos (y : EuclideanSpace ℝ (Fin 3)) : 0 < 1 + ‖y‖ ^ 2 := by
  positivity

/-- The square of the norm of a vector of Euclidean three-space. -/
private theorem norm_sq_eq_sum_three (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The square of the norm of the quaternion `1 + y`. -/
theorem normSq_one_add_pureCLM (y : EuclideanSpace ℝ (Fin 3)) :
    normSq ((1 : ℍ[ℝ]) + pureCLM y) = 1 + ‖y‖ ^ 2 := by
  rw [Quaternion.normSq_def', norm_sq_eq_sum_three]
  simp [pureCLM_re, pureCLM_imI, pureCLM_imJ, pureCLM_imK]
  ring

/-- The quaternion `gnomonic y` has norm one. -/
theorem norm_gnomonic (y : EuclideanSpace ℝ (Fin 3)) : ‖gnomonic y‖ = 1 := by
  have h := one_add_norm_sq_pos y
  have hQ : ‖(1 : ℍ[ℝ]) + pureCLM y‖ = Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [← Real.sqrt_mul_self (norm_nonneg ((1 : ℍ[ℝ]) + pureCLM y)),
      ← Quaternion.normSq_eq_norm_mul_self, normSq_one_add_pureCLM]
  rw [gnomonic_eq, norm_smul, hQ, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']

/-- The real part of `gnomonic y`. -/
theorem gnomonic_re (y : EuclideanSpace ℝ (Fin 3)) :
    (gnomonic y).re = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
  simp [gnomonic_eq, pureCLM_re]

/-- The first imaginary coordinate of `gnomonic y`. -/
theorem gnomonic_imI (y : EuclideanSpace ℝ (Fin 3)) :
    (gnomonic y).imI = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 0 := by
  simp [gnomonic_eq, pureCLM_imI]

/-- The second imaginary coordinate of `gnomonic y`. -/
theorem gnomonic_imJ (y : EuclideanSpace ℝ (Fin 3)) :
    (gnomonic y).imJ = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 1 := by
  simp [gnomonic_eq, pureCLM_imJ]

/-- The third imaginary coordinate of `gnomonic y`. -/
theorem gnomonic_imK (y : EuclideanSpace ℝ (Fin 3)) :
    (gnomonic y).imK = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 2 := by
  simp [gnomonic_eq, pureCLM_imK]

/-- The quaternion `gnomonic y` has positive real part. -/
theorem re_gnomonic_pos (y : EuclideanSpace ℝ (Fin 3)) : 0 < (gnomonic y).re := by
  rw [gnomonic_re]
  exact inv_pos.2 (Real.sqrt_pos.2 (one_add_norm_sq_pos y))

/-- The normalising factor of `gnomonic` is smooth. -/
theorem contDiff_inv_sqrt_one_add_norm_sq :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => (one_add_norm_sq_pos y).ne').inv
    fun y => (Real.sqrt_pos.2 (one_add_norm_sq_pos y)).ne'

/-- The map `gnomonic` is smooth. -/
theorem contDiff_gnomonic : ContDiff ℝ ∞ gnomonic := by
  have h : gnomonic = fun y => (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • ((1 : ℍ[ℝ]) + pureCLM y) :=
    funext gnomonic_eq
  rw [h]
  exact contDiff_inv_sqrt_one_add_norm_sq.smul (contDiff_const.add pureCLM.contDiff)

/-- The map `gnomonic` is injective. -/
theorem gnomonic_injective : Function.Injective gnomonic := by
  intro y z h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  rw [gnomonic_re, gnomonic_re] at h0
  rw [gnomonic_imI, gnomonic_imI, h0] at h1
  rw [gnomonic_imJ, gnomonic_imJ, h0] at h2
  rw [gnomonic_imK, gnomonic_imK, h0] at h3
  have hz : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (one_add_norm_sq_pos z)).ne'
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hz h1
  · exact mul_left_cancel₀ hz h2
  · exact mul_left_cancel₀ hz h3

/-- Every unit quaternion with positive real part is a value of `gnomonic`. -/
theorem gnomonic_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (hre : 0 < q.re) :
    gnomonic (WithLp.toLp 2 ![q.imI / q.re, q.imJ / q.re, q.imK / q.re]) = q := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  have hy : ‖(WithLp.toLp 2 ![q.imI / q.re, q.imJ / q.re, q.imK / q.re] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2
        = (q.imI / q.re) ^ 2 + (q.imJ / q.re) ^ 2 + (q.imK / q.re) ^ 2 := by
    rw [norm_sq_eq_sum_three]
    rfl
  have hs : Real.sqrt (1 + ‖(WithLp.toLp 2 ![q.imI / q.re, q.imJ / q.re, q.imK / q.re] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2) = (q.re)⁻¹ := by
    have : (1 : ℝ) + ((q.imI / q.re) ^ 2 + (q.imJ / q.re) ^ 2 + (q.imK / q.re) ^ 2)
        = (q.re)⁻¹ * (q.re)⁻¹ := by
      field_simp
      linarith
    rw [hy, this, Real.sqrt_mul_self (inv_pos.2 hre).le]
  ext
  · rw [gnomonic_re, hs, inv_inv]
  · rw [gnomonic_imI, hs, inv_inv]
    simp
    field_simp
  · rw [gnomonic_imJ, hs, inv_inv]
    simp
    field_simp
  · rw [gnomonic_imK, hs, inv_inv]
    simp
    field_simp

/-- The derivative of `gnomonic`. -/
theorem hasFDerivAt_gnomonic (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt gnomonic
      ((Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • pureCLM +
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹)
          y).smulRight ((1 : ℍ[ℝ]) + pureCLM y)) y := by
  have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹)
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) y) y :=
    (contDiff_inv_sqrt_one_add_norm_sq.differentiable (by simp) y).hasFDerivAt
  have hQ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (1 : ℍ[ℝ]) + pureCLM z) pureCLM y :=
    pureCLM.hasFDerivAt.const_add 1
  have h : gnomonic = fun y => (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • ((1 : ℍ[ℝ]) + pureCLM y) :=
    funext gnomonic_eq
  rw [h]
  exact hc.smul hQ

/-- The left translate to the identity of a derivative of `gnomonic` is, up to a real
quaternion, a multiple of the product of the conjugate of `1 + y` and the direction. -/
theorem exists_star_gnomonic_mul_fderiv (y v : EuclideanSpace ℝ (Fin 3)) :
    ∃ r : ℝ, star (gnomonic y) * fderiv ℝ gnomonic y v =
      (1 + ‖y‖ ^ 2)⁻¹ • (star ((1 : ℍ[ℝ]) + pureCLM y) * pureCLM v) + (r : ℍ[ℝ]) := by
  have h := one_add_norm_sq_pos y
  have hc : (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ = (1 + ‖y‖ ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  refine ⟨(Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ *
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹) y v *
      (1 + ‖y‖ ^ 2), ?_⟩
  rw [(hasFDerivAt_gnomonic y).fderiv, gnomonic_eq, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, Quaternion.star_smul,
    mul_add, smul_mul_smul_comm, smul_mul_smul_comm, Quaternion.star_mul_self, hc,
    normSq_one_add_pureCLM, Quaternion.smul_coe]

/-- The real part of the product of a quaternion and a commutator does not change when real
quaternions are added to the three factors. -/
theorem re_mul_commutator_add_coe (p₀ p₁ p₂ : ℍ[ℝ]) (t₀ t₁ t₂ : ℝ) :
    ((p₀ + t₀) * ((p₁ + t₁) * (p₂ + t₂) - (p₂ + t₂) * (p₁ + t₁))).re =
      (p₀ * (p₁ * p₂ - p₂ * p₁)).re := by
  simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
  ring

/-- The triple product of the translated derivatives of `gnomonic` in the coordinate
directions, before the trace. -/
theorem re_gnomonic_triple (y : EuclideanSpace ℝ (Fin 3)) :
    (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 0 1) *
      (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 1 1) *
          (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 2 1)) -
        star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 2 1) *
          (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 1 1)))).re =
      -2 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2 := by
  obtain ⟨r₀, h₀⟩ := exists_star_gnomonic_mul_fderiv y (EuclideanSpace.single 0 1)
  obtain ⟨r₁, h₁⟩ := exists_star_gnomonic_mul_fderiv y (EuclideanSpace.single 1 1)
  obtain ⟨r₂, h₂⟩ := exists_star_gnomonic_mul_fderiv y (EuclideanSpace.single 2 1)
  have h := one_add_norm_sq_pos y
  rw [h₀, h₁, h₂, re_mul_commutator_add_coe]
  simp only [Quaternion.re_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    pureCLM_re, pureCLM_imI, pureCLM_imJ, pureCLM_imK, smul_eq_mul]
  rw [norm_sq_eq_sum_three] at h ⊢
  simp
  field_simp
  ring

/-- The trace of the triple product of the translated derivatives of `gnomonic` in the
coordinate directions. -/
theorem trace_gnomonic_triple (y : EuclideanSpace ℝ (Fin 3)) :
    (toMatrix (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 0 1)) *
      (toMatrix (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 1 1)) *
          toMatrix (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 2 1)) -
        toMatrix (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 2 1)) *
          toMatrix (star (gnomonic y) * fderiv ℝ gnomonic y (EuclideanSpace.single 1 1)))
      ).trace.re = -4 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2 := by
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, trace_toMatrix, Complex.ofReal_re,
    re_gnomonic_triple]
  ring

end Quaternion

end
