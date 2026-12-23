/-
The image of a small circle under a differentiable map of the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Determinant

/-!
# Images of small circles in the plane

A map `h` of the plane with invertible derivative at `y` carries a small circle about `y` to a loop
that is joined by segments off `h y` to the circle about `h y` through the image of its first point;
the sign of the determinant of the derivative gives the direction of this circle.

## Main statements

* `FurtherTheory.GraphHQFT.eventually_lineMap_ne`: the segments do not meet `h y`.
* `FurtherTheory.GraphHQFT.eventually_lineMap_mem`: the segments are close to `h y`.
-/

open Set Filter Topology ComplexConjugate
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The rotation of the plane by the angle `θ`. -/
def rot (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1]

@[simp]
theorem rot_zero_left (w : EuclideanSpace ℝ (Fin 2)) : rot 0 w = w := by
  ext i
  fin_cases i <;> simp [rot]

@[simp]
theorem rot_two_pi (w : EuclideanSpace ℝ (Fin 2)) : rot (2 * Real.pi) w = w := by
  ext i
  fin_cases i <;> simp [rot]

@[simp]
theorem rot_neg_two_pi (w : EuclideanSpace ℝ (Fin 2)) : rot (-(2 * Real.pi)) w = w := by
  ext i
  fin_cases i <;> simp [rot]

theorem continuous_rot : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => rot p.1 p.2 := by
  unfold rot
  fun_prop

/-- The plane as the complex numbers. -/
def toComplex : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ where
  toFun w := ⟨w 0, w 1⟩
  map_add' _ _ := rfl
  map_smul' r w := Complex.ext (by simp) (by simp)

@[simp]
theorem re_toComplex (w : EuclideanSpace ℝ (Fin 2)) : (toComplex w).re = w 0 :=
  rfl

@[simp]
theorem im_toComplex (w : EuclideanSpace ℝ (Fin 2)) : (toComplex w).im = w 1 :=
  rfl

theorem norm_toComplex (w : EuclideanSpace ℝ (Fin 2)) : ‖toComplex w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

theorem toComplex_rot (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    toComplex (rot θ w) = Complex.exp (θ * Complex.I) * toComplex w := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [rot, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

theorem rot_add (θ : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) : rot θ (v + w) = rot θ v + rot θ w := by
  ext i
  fin_cases i <;> simp [rot] <;> ring

theorem norm_rot (θ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ‖rot θ w‖ = ‖w‖ := by
  rw [← norm_toComplex, toComplex_rot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_toComplex]

/-- The angle about the point `a` of a surface, in the chart at `a`. -/
def chartAngle {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (a m : M) : Real.Angle :=
  (toComplex (extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a)).arg

/-- A linear map of the plane is `z ↦ a z + b z̄` with `|a|² - |b|² = det`. -/
theorem exists_toComplex_map (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ∃ a b : ℂ, ‖a‖ ^ 2 - ‖b‖ ^ 2 = D.det ∧
    ∀ w, toComplex (D w) = a * toComplex w + b * conj (toComplex w) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨⟨(D (e 0) 0 + D (e 1) 1) / 2, (D (e 0) 1 - D (e 1) 0) / 2⟩,
    ⟨(D (e 0) 0 - D (e 1) 1) / 2, (D (e 0) 1 + D (e 1) 0) / 2⟩, ?_, fun w => ?_⟩
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe, e,
      EuclideanSpace.basisFun_repr]
    ring
  · have h : w = w 0 • e 0 + w 1 • e 1 := by
      have := e.sum_repr w
      rw [Fin.sum_univ_two] at this
      exact this.symm
    have h' : D w = w 0 • D (e 0) + w 1 • D (e 1) := by
      conv_lhs => rw [h]
      rw [map_add, map_smul, map_smul]
    rw [h']
    apply Complex.ext <;> simp <;> ring

/-- A linear map of the plane carries a circle about `0` to a curve that the segments from its
points to those of a circle join off `0`; the sign of the determinant gives the direction of this
circle. -/
theorem exists_le_norm_lineMap (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hD : D.det ≠ 0) : ∃ κ > 0, ∀ (w : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
    ∀ t ∈ Icc (0 : ℝ) 1, κ * ‖w‖ ≤
      ‖(1 - t) • D (rot θ w) + t • rot (SignType.sign D.det * θ) (D w)‖ := by
  obtain ⟨a, b, h, h'⟩ := exists_toComplex_map D
  have hc (θ : ℝ) : conj (Complex.exp (θ * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  have hE (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖((1 - t : ℝ) : ℂ) *
      Complex.exp ((-θ : ℝ) * Complex.I) + (t : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
    linarith
  have key {a b u v z z' : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hz : ‖z'‖ = ‖z‖) :
      (‖a‖ - ‖b‖) * ‖z‖ ≤ ‖u * (a * z) + v * (b * z')‖ := by
    have h₁ := norm_sub_le_norm_add (u * (a * z)) (v * (b * z'))
    rw [norm_mul, hu, one_mul, norm_mul, norm_mul, norm_mul, hz] at h₁
    nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg z)]
  rcases hD.lt_or_gt with hs | hs
  · refine ⟨‖b‖ - ‖a‖, sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)),
      fun w θ t ht => ?_⟩
    have := key (a := b) (b := a) (Complex.norm_exp_ofReal_mul_I (-θ)) (hE (-θ) ht)
      (Complex.norm_conj (toComplex w)).symm
    rw [Complex.norm_conj, norm_toComplex] at this
    refine this.trans_eq ?_
    rw [← norm_toComplex (_ + _), map_add, map_smul, map_smul, h', toComplex_rot, toComplex_rot, h',
      map_mul, hc, sign_neg hs]
    congr 1
    simp only [Complex.real_smul, neg_neg, SignType.coe_neg_one, neg_one_mul]
    push_cast
    ring
  · refine ⟨‖a‖ - ‖b‖, sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)),
      fun w θ t ht => ?_⟩
    have := key (a := a) (b := b) (Complex.norm_exp_ofReal_mul_I θ) (hE θ ht)
      (Complex.norm_conj (toComplex w))
    rw [norm_toComplex] at this
    refine this.trans_eq ?_
    rw [← norm_toComplex (_ + _), map_add, map_smul, map_smul, h', toComplex_rot, toComplex_rot, h',
      map_mul, hc, sign_pos hs]
    congr 1
    simp only [Complex.real_smul, SignType.coe_one, one_mul]
    push_cast
    ring

variable {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {y : EuclideanSpace ℝ (Fin 2)}

/-- The segments from the points of the image of a small circle to those of a circle do not meet the
image of the centre. -/
theorem eventually_lineMap_ne (hh : HasFDerivAt h D y) (hD : D.det ≠ 0) :
    ∀ᶠ w in 𝓝[≠] y, ∀ θ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (h (y + rot θ (w - y)))
      (h y + rot (SignType.sign D.det * θ) (h w - h y)) t ≠ h y := by
  obtain ⟨κ, hκ, H⟩ := exists_le_norm_lineMap D hD
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO.1 hh).def (half_pos hκ))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y hr), self_mem_nhdsWithin]
    with w hw hne θ t ht he
  have hu : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h₁ := hb (y := y + rot θ (w - y)) (by
    rwa [dist_eq_norm, add_sub_cancel_left, norm_rot, ← dist_eq_norm])
  have h₂ := hb hw
  rw [add_sub_cancel_left, norm_rot] at h₁
  set R := rot (SignType.sign D.det * θ)
  have h₃ : (1 - t) • D (rot θ (w - y)) + t • R (D (w - y)) =
      -((1 - t) • (h (y + rot θ (w - y)) - h y - D (rot θ (w - y))) +
        t • R (h w - h y - D (w - y))) := by
    have h₄ : R (h w - h y) = R (h w - h y - D (w - y)) + R (D (w - y)) := by
      rw [← rot_add, sub_add_cancel]
    rw [AffineMap.lineMap_apply_module, h₄] at he
    linear_combination (norm := module) he
  have h₅ := H (w - y) θ t ht
  rw [h₃, norm_neg] at h₅
  have h₆ := h₅.trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, norm_rot, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h₆
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1]

/-- These segments are close to the image of the centre. -/
theorem eventually_lineMap_mem (hh : ContinuousAt h y) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : U ∈ 𝓝 (h y)) :
    ∀ᶠ w in 𝓝 y, ∀ θ θ' : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (h (y + rot θ (w - y)))
      (h y + rot θ' (h w - h y)) t ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.1 hh ε hε
  filter_upwards [Metric.ball_mem_nhds y hr] with w hw θ θ' t ht
  refine hb ((convex_ball (h y) ε).lineMap_mem (hc ?_) ?_ ht)
  · rwa [dist_eq_norm, add_sub_cancel_left, norm_rot, ← dist_eq_norm]
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_rot, ← dist_eq_norm]
    exact hc hw

end FurtherTheory.GraphHQFT
