/-
The stereographic parametrization of the unit quaternions and the determinant of four
quaternions.
-/
import Canon.Lemmas.Gauge.QuaternionMatrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# The stereographic parametrization of the unit quaternions

The inverse of the stereographic projection from the point `1` sends a vector `y` of `ℝ³` to the
unit quaternion `((|y|² - 1) + 2 y) / (1 + |y|²)`, where `y` is read as a quaternion with zero
real part.  It is a smooth injective map onto the unit quaternions other than `1`.  Along it,
the product `x⁻¹ ∂ᵢx` of the conjugate with the partial derivatives is explicit, and the trace of
the triple product of the corresponding matrices of `su(2)` is `32 / (1 + |y|²)³`.

## Main definitions

* `Quaternion.ofEuclidean`: a vector of `ℝ³` as a quaternion with zero real part.
* `Quaternion.stereographic`: the stereographic parametrization.

## Main results

* `Quaternion.norm_stereographic`, `Quaternion.contDiff_stereographic`,
  `Quaternion.stereographic_injective`, `Quaternion.stereographic_of_norm_eq_one`: the
  parametrization is a smooth bijection of `ℝ³` onto the unit quaternions other than `1`.
* `Quaternion.trace_stereographic_triple`: the trace of the triple product.
* `Quaternion.re_star_mul_mul_commutator`: for quaternions `x`, `u₀`, `u₁`, `u₂`, the real part of
  `p (q r - r q)`, where `p = x̄ u₀`, `q = x̄ u₁`, `r = x̄ u₂`, is `-2 |x|²` times the determinant
  of `x`, `u₀`, `u₁`, `u₂` in the coordinates of quaternions.
-/

open Matrix Module
open scoped Quaternion ContDiff

noncomputable section

namespace Quaternion


/-- The quaternion with zero real part and given coordinates. -/
def ofIm (a b c : ℝ) : ℍ[ℝ] := ⟨0, a, b, c⟩

/-- The real part of `Quaternion.ofIm a b c` is zero. -/
@[simp]
theorem ofIm_re (a b c : ℝ) : (ofIm a b c).re = 0 :=
  rfl

/-- The first imaginary coordinate of `Quaternion.ofIm a b c`. -/
@[simp]
theorem ofIm_imI (a b c : ℝ) : (ofIm a b c).imI = a :=
  rfl

/-- The second imaginary coordinate of `Quaternion.ofIm a b c`. -/
@[simp]
theorem ofIm_imJ (a b c : ℝ) : (ofIm a b c).imJ = b :=
  rfl

/-- The third imaginary coordinate of `Quaternion.ofIm a b c`. -/
@[simp]
theorem ofIm_imK (a b c : ℝ) : (ofIm a b c).imK = c :=
  rfl

/-- The quaternion with zero real part whose coordinates are those of a vector of `ℝ³`, as a
continuous linear map. -/
def ofEuclidean : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ofIm (y 0) (y 1) (y 2)
      map_add' := fun y z => by
        refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp
      map_smul' := fun c y => by
        refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp }

/-- The coordinates of the quaternion of a vector of `ℝ³`. -/
theorem ofEuclidean_apply (y : EuclideanSpace ℝ (Fin 3)) :
    ofEuclidean y = ofIm (y 0) (y 1) (y 2) :=
  rfl

/-- The inverse of the stereographic projection of the unit sphere of the quaternions from the
point `1`: the vector `y` of `ℝ³` is sent to `((|y|² - 1) + 2 y) / (1 + |y|²)`. -/
def stereographic (y : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  (1 + ‖y‖ ^ 2)⁻¹ • ((‖y‖ ^ 2 - 1) • (1 : ℍ[ℝ]) + (2 : ℝ) • ofEuclidean y)

/-- The square of the norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_eq_three (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The real part of the stereographic parametrization. -/
theorem stereographic_re (y : EuclideanSpace ℝ (Fin 3)) :
    (stereographic y).re = (1 + ‖y‖ ^ 2)⁻¹ * (‖y‖ ^ 2 - 1) := by
  simp [stereographic, ofEuclidean_apply]

/-- The first imaginary coordinate of the stereographic parametrization. -/
theorem stereographic_imI (y : EuclideanSpace ℝ (Fin 3)) :
    (stereographic y).imI = (1 + ‖y‖ ^ 2)⁻¹ * (2 * y 0) := by
  simp [stereographic, ofEuclidean_apply]

/-- The second imaginary coordinate of the stereographic parametrization. -/
theorem stereographic_imJ (y : EuclideanSpace ℝ (Fin 3)) :
    (stereographic y).imJ = (1 + ‖y‖ ^ 2)⁻¹ * (2 * y 1) := by
  simp [stereographic, ofEuclidean_apply]

/-- The third imaginary coordinate of the stereographic parametrization. -/
theorem stereographic_imK (y : EuclideanSpace ℝ (Fin 3)) :
    (stereographic y).imK = (1 + ‖y‖ ^ 2)⁻¹ * (2 * y 2) := by
  simp [stereographic, ofEuclidean_apply]

/-- The stereographic parametrization takes its values in the unit quaternions. -/
theorem norm_stereographic (y : EuclideanSpace ℝ (Fin 3)) : ‖stereographic y‖ = 1 := by
  have h1 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have h : ‖stereographic y‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', stereographic_re,
      stereographic_imI, stereographic_imJ, stereographic_imK]
    have h2 := norm_sq_eq_three y
    field_simp
    nlinarith
  have h0 : 0 ≤ ‖stereographic y‖ := norm_nonneg _
  nlinarith

/-- The stereographic parametrization is smooth. -/
theorem contDiff_stereographic : ContDiff ℝ ∞ stereographic := by
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (1 + ‖y‖ ^ 2)⁻¹ :=
    (contDiff_const.add h1).inv fun y => by positivity
  have h3 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (‖y‖ ^ 2 - 1) • (1 : ℍ[ℝ]) :=
    (h1.sub contDiff_const).smul contDiff_const
  have h4 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • ofEuclidean y :=
    ofEuclidean.contDiff.const_smul (2 : ℝ)
  exact h2.smul (h3.add h4)

/-- The derivative of the stereographic parametrization. -/
theorem fderiv_stereographic_apply (y v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ stereographic y v =
      (1 + ‖y‖ ^ 2)⁻¹ • ((2 * inner ℝ y v) • (1 : ℍ[ℝ]) + (2 : ℝ) • ofEuclidean v) -
        (2 * inner ℝ y v * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2) •
          ((‖y‖ ^ 2 - 1) • (1 : ℍ[ℝ]) + (2 : ℝ) • ofEuclidean y) := by
  have h0 : (1 + ‖y‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (1 + ‖y‖ ^ 2)⁻¹)
      (-((1 + ‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
    HasDerivAt.comp_hasFDerivAt y (hasDerivAt_inv h0) (h1.const_add 1)
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (‖y‖ ^ 2 - 1) • (1 : ℍ[ℝ]))
      ((2 • innerSL ℝ y).smulRight (1 : ℍ[ℝ])) y :=
    (h1.sub_const 1).smul_const (1 : ℍ[ℝ])
  have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • ofEuclidean y)
      ((2 : ℝ) • ofEuclidean) y :=
    ofEuclidean.hasFDerivAt.const_smul (2 : ℝ)
  have h5 := h2.smul (h3.add h4)
  have h6 : fderiv ℝ stereographic y = _ := h5.fderiv
  rw [h6]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [inv_pow]
  push_cast
  ring

/-- The inner product of a vector of `ℝ³` with a vector of the standard basis is a
coordinate. -/
theorem inner_single_one (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    inner ℝ y (EuclideanSpace.single i (1 : ℝ)) = y i := by
  simp [EuclideanSpace.inner_single_right]

/-- The quaternion of the first vector of the standard basis of `ℝ³`. -/
theorem ofEuclidean_single_zero :
    ofEuclidean (EuclideanSpace.single 0 (1 : ℝ)) = ofIm 1 0 0 := by
  simp [ofEuclidean_apply]

/-- The quaternion of the second vector of the standard basis of `ℝ³`. -/
theorem ofEuclidean_single_one :
    ofEuclidean (EuclideanSpace.single 1 (1 : ℝ)) = ofIm 0 1 0 := by
  simp [ofEuclidean_apply]

/-- The quaternion of the third vector of the standard basis of `ℝ³`. -/
theorem ofEuclidean_single_two :
    ofEuclidean (EuclideanSpace.single 2 (1 : ℝ)) = ofIm 0 0 1 := by
  simp [ofEuclidean_apply]

/-- The product of the conjugate of the stereographic parametrization with its first partial
derivative. -/
theorem star_mul_fderiv_stereographic_zero (y : EuclideanSpace ℝ (Fin 3)) :
    star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 0 1) =
      (2 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2) •
        ofIm (‖y‖ ^ 2 - 1 - 2 * y 0 ^ 2) (-2 * y 0 * y 1 - 2 * y 2) (-2 * y 0 * y 2 + 2 * y 1) := by
  have h0 : (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) ≠ 0 := by positivity
  have hs := norm_sq_eq_three y
  rw [fderiv_stereographic_apply, inner_single_one, ofEuclidean_single_zero]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
  · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      stereographic_re, stereographic_imI, stereographic_imJ, stereographic_imK,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      ofEuclidean_apply, ofIm_re, ofIm_imI, ofIm_imJ, ofIm_imK, smul_eq_mul, hs]
    field_simp
    ring

/-- The product of the conjugate of the stereographic parametrization with its second partial
derivative. -/
theorem star_mul_fderiv_stereographic_one (y : EuclideanSpace ℝ (Fin 3)) :
    star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 1 1) =
      (2 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2) •
        ofIm (-2 * y 1 * y 0 + 2 * y 2) (‖y‖ ^ 2 - 1 - 2 * y 1 ^ 2) (-2 * y 1 * y 2 - 2 * y 0) := by
  have h0 : (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) ≠ 0 := by positivity
  have hs := norm_sq_eq_three y
  rw [fderiv_stereographic_apply, inner_single_one, ofEuclidean_single_one]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
  · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      stereographic_re, stereographic_imI, stereographic_imJ, stereographic_imK,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      ofEuclidean_apply, ofIm_re, ofIm_imI, ofIm_imJ, ofIm_imK, smul_eq_mul, hs]
    field_simp
    ring

/-- The product of the conjugate of the stereographic parametrization with its third partial
derivative. -/
theorem star_mul_fderiv_stereographic_two (y : EuclideanSpace ℝ (Fin 3)) :
    star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 2 1) =
      (2 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2) •
        ofIm (-2 * y 2 * y 0 - 2 * y 1) (-2 * y 2 * y 1 + 2 * y 0) (‖y‖ ^ 2 - 1 - 2 * y 2 ^ 2) := by
  have h0 : (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) ≠ 0 := by positivity
  have hs := norm_sq_eq_three y
  rw [fderiv_stereographic_apply, inner_single_one, ofEuclidean_single_two]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
  · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      stereographic_re, stereographic_imI, stereographic_imJ, stereographic_imK,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      ofEuclidean_apply, ofIm_re, ofIm_imI, ofIm_imJ, ofIm_imK, smul_eq_mul, hs]
    field_simp
    ring

/-- The trace of the triple product of the Maurer–Cartan form along the stereographic
parametrization: the density of the round volume of the three-sphere, `8 / (1 + |y|²)³`, times
four. -/
theorem trace_stereographic_triple (y : EuclideanSpace ℝ (Fin 3)) :
    (toMatrix (star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 0 1)) *
      (toMatrix (star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 1 1)) *
          toMatrix (star (stereographic y) *
            fderiv ℝ stereographic y (EuclideanSpace.single 2 1)) -
        toMatrix (star (stereographic y) * fderiv ℝ stereographic y (EuclideanSpace.single 2 1)) *
          toMatrix (star (stereographic y) *
            fderiv ℝ stereographic y (EuclideanSpace.single 1 1)))).trace.re =
      32 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 3 := by
  have h0 : (1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) : ℝ) ≠ 0 := by positivity
  have hs := norm_sq_eq_three y
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, trace_toMatrix, Complex.ofReal_re,
    star_mul_fderiv_stereographic_zero, star_mul_fderiv_stereographic_one,
    star_mul_fderiv_stereographic_two]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    ofIm_re, ofIm_imI, ofIm_imJ, ofIm_imK, smul_eq_mul, hs]
  field_simp
  ring

/-- The stereographic parametrization is injective. -/
theorem stereographic_injective : Function.Injective stereographic := by
  intro y z h
  have hy : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hz : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hre : (stereographic y).re = (stereographic z).re := by rw [h]
  rw [stereographic_re, stereographic_re] at hre
  have ht : (1 + ‖y‖ ^ 2)⁻¹ = (1 + ‖z‖ ^ 2)⁻¹ := by
    have e : ∀ s : ℝ, 0 < 1 + s → (1 + s)⁻¹ * (s - 1) = 1 - 2 * (1 + s)⁻¹ := fun s hs => by
      field_simp
      ring
    rw [e _ hy, e _ hz] at hre
    linarith
  have hI : (stereographic y).imI = (stereographic z).imI := by rw [h]
  have hJ : (stereographic y).imJ = (stereographic z).imJ := by rw [h]
  have hK : (stereographic y).imK = (stereographic z).imK := by rw [h]
  rw [stereographic_imI, stereographic_imI, ht] at hI
  rw [stereographic_imJ, stereographic_imJ, ht] at hJ
  rw [stereographic_imK, stereographic_imK, ht] at hK
  have hpos : (0 : ℝ) < (1 + ‖z‖ ^ 2)⁻¹ := inv_pos.2 hz
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (two_ne_zero' ℝ) (mul_left_cancel₀ hpos.ne' hI)
  · exact mul_left_cancel₀ (two_ne_zero' ℝ) (mul_left_cancel₀ hpos.ne' hJ)
  · exact mul_left_cancel₀ (two_ne_zero' ℝ) (mul_left_cancel₀ hpos.ne' hK)

/-- Every quaternion of norm one other than `1` is in the image of the stereographic
parametrization. -/
theorem stereographic_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h1 : q ≠ 1) :
    stereographic (WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)]) =
      q := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  have hre : q.re ≠ 1 := by
    intro h
    apply h1
    have h2 : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 0 := by rw [h] at hn; linarith
    have hI : q.imI = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have hJ : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    have hK : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    exact Quaternion.ext _ _ (by simpa using h) (by simpa using hI) (by simpa using hJ)
      (by simpa using hK)
  have hd : (1 - q.re) ≠ 0 := sub_ne_zero.2 (Ne.symm hre)
  have e0 : (WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)] :
      EuclideanSpace ℝ (Fin 3)) 0 = q.imI / (1 - q.re) := rfl
  have e1 : (WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)] :
      EuclideanSpace ℝ (Fin 3)) 1 = q.imJ / (1 - q.re) := rfl
  have e2 : (WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)] :
      EuclideanSpace ℝ (Fin 3)) 2 = q.imK / (1 - q.re) := rfl
  have hs : ‖(WithLp.toLp 2 ![q.imI / (1 - q.re), q.imJ / (1 - q.re), q.imK / (1 - q.re)] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (1 + q.re) / (1 - q.re) := by
    rw [norm_sq_eq_three, e0, e1, e2]
    field_simp
    nlinarith
  have ht : (1 + (1 + q.re) / (1 - q.re))⁻¹ = (1 - q.re) / 2 := by
    field_simp
    ring
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · rw [stereographic_re, hs, ht]
    field_simp
    ring
  · rw [stereographic_imI, hs, ht, e0]
    field_simp
  · rw [stereographic_imJ, hs, ht, e1]
    field_simp
  · rw [stereographic_imK, hs, ht, e2]
    field_simp

/-! ### The determinant of four quaternions -/

/-- The determinant of four quaternions, written in the coordinates `re`, `imI`, `imJ`, `imK`. -/
theorem det_linearIsometryEquivTuple (x : ℍ[ℝ]) (u : Fin 3 → ℍ[ℝ]) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (linearIsometryEquivTuple x) fun j => linearIsometryEquivTuple (u j)) =
      x.re * ((u 0).imI * ((u 1).imJ * (u 2).imK - (u 1).imK * (u 2).imJ) -
          (u 0).imJ * ((u 1).imI * (u 2).imK - (u 1).imK * (u 2).imI) +
          (u 0).imK * ((u 1).imI * (u 2).imJ - (u 1).imJ * (u 2).imI)) -
        x.imI * ((u 0).re * ((u 1).imJ * (u 2).imK - (u 1).imK * (u 2).imJ) -
          (u 0).imJ * ((u 1).re * (u 2).imK - (u 1).imK * (u 2).re) +
          (u 0).imK * ((u 1).re * (u 2).imJ - (u 1).imJ * (u 2).re)) +
        x.imJ * ((u 0).re * ((u 1).imI * (u 2).imK - (u 1).imK * (u 2).imI) -
          (u 0).imI * ((u 1).re * (u 2).imK - (u 1).imK * (u 2).re) +
          (u 0).imK * ((u 1).re * (u 2).imI - (u 1).imI * (u 2).re)) -
        x.imK * ((u 0).re * ((u 1).imI * (u 2).imJ - (u 1).imJ * (u 2).imI) -
          (u 0).imI * ((u 1).re * (u 2).imJ - (u 1).imJ * (u 2).re) +
          (u 0).imJ * ((u 1).re * (u 2).imI - (u 1).imI * (u 2).re)) := by
  have c0 : ∀ (a : EuclideanSpace ℝ (Fin 4)) (f : Fin 3 → EuclideanSpace ℝ (Fin 4)),
      (Fin.cons a f : Fin 4 → EuclideanSpace ℝ (Fin 4)) 0 = a := fun _ _ => rfl
  have c1 : ∀ (a : EuclideanSpace ℝ (Fin 4)) (f : Fin 3 → EuclideanSpace ℝ (Fin 4)),
      (Fin.cons a f : Fin 4 → EuclideanSpace ℝ (Fin 4)) 1 = f 0 := fun _ _ => rfl
  have c2 : ∀ (a : EuclideanSpace ℝ (Fin 4)) (f : Fin 3 → EuclideanSpace ℝ (Fin 4)),
      (Fin.cons a f : Fin 4 → EuclideanSpace ℝ (Fin 4)) 2 = f 1 := fun _ _ => rfl
  have c3 : ∀ (a : EuclideanSpace ℝ (Fin 4)) (f : Fin 3 → EuclideanSpace ℝ (Fin 4)),
      (Fin.cons a f : Fin 4 → EuclideanSpace ℝ (Fin 4)) 3 = f 2 := fun _ _ => rfl
  rw [Basis.det_apply, ← Matrix.det_transpose, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.transpose_apply, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Matrix.submatrix_apply]
  simp [Fin.succAbove, linearIsometryEquivTuple_apply, c0, c1, c2, c3]
  ring

private theorem mul_sub_mul_eq_star (p q : ℍ[ℝ]) :
    p * q - q * p = star p * star q - star q * star p := by
  ext <;> simp <;> ring

private theorem re_star_mul_mul_self (x z : ℍ[ℝ]) : (star x * z * x).re = normSq x * z.re := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.normSq_def']
  ring

/-- The real part of `p (q r - r q)` for the quaternions `p`, `q`, `r` obtained from `u₀`, `u₁`,
`u₂` on multiplying on the left by the conjugate of `x`: minus twice the square of the norm of `x`
times the determinant of `x`, `u₀`, `u₁`, `u₂`. -/
theorem re_star_mul_mul_commutator (x : ℍ[ℝ]) (u : Fin 3 → ℍ[ℝ]) :
    ((star x * u 0) * ((star x * u 1) * (star x * u 2) - (star x * u 2) * (star x * u 1))).re =
      -2 * normSq x * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (linearIsometryEquivTuple x) fun j => linearIsometryEquivTuple (u j)) := by
  have h : star x * u 0 * (star x * u 1 * (star x * u 2) - star x * u 2 * (star x * u 1)) =
      star x * (u 0 * (star (u 1) * x * star (u 2) - star (u 2) * x * star (u 1))) * x := by
    rw [mul_sub_mul_eq_star, star_mul, star_mul, star_star]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [h, re_star_mul_mul_self, mul_comm (-2) (normSq x), mul_assoc (normSq x),
    det_linearIsometryEquivTuple]
  refine congrArg (normSq x * ·) ?_
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub]
  ring

end Quaternion
