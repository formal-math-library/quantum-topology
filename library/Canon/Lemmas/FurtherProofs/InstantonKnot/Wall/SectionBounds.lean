/-
Bounds of sections by their derivatives near the wall.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Unique
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AngleBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallBound

/-!
# Bounds of sections near the wall

The derivative for the reducible connection bounds the imaginary sections whose part along the
imaginary unit has mean zero.

## Main results

* `FurtherProofs.InstantonKnot.IsWallBound.integral_norm_sq_le`: the inequality of Poincaré.
* `FurtherProofs.InstantonKnot.IsWallBound.eLpNorm_four_le`: the inequality of Sobolev.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {r : ℝ} {K : ℝ≥0}

/-- The covariant derivative for the reducible connection. -/
private theorem covForm_zero_apply
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ])
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    (wallLine r).toQuaternionBundle.covForm 0 φ x i =
      (wallLine r).toQuaternionBundle.deriv i φ x := by
  rw [QuaternionBundle.covForm_apply, add_eq_left]
  simp [Ring.lie_def]

/-- The inequality of Poincaré for functions. -/
private theorem integral_sq_le (h : IsWallBound r K)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℝ}
    (hf : (MetricBundle.trivial (wallMetric r) ℝ).IsSmooth f)
    (h0 : ∫ x, f x ∂(wallMetric r).volume = 0) : ∫ x, ‖f x‖ ^ 2 ∂(wallMetric r).volume ≤
      K * ∫ x, ‖(MetricBundle.trivial (wallMetric r) ℝ).gradient f x‖ ^ 2
        ∂(wallMetric r).volume := by
  have h1 := hf.exists_isJet (.of_compactSpace _)
  obtain ⟨J, hJ⟩ := h1
  exact ((PropertyP.norm_sq_eq_integral hJ.fst_ae_eq).symm.trans_le
    (h.norm_sq_le J ((integral_congr_ae hJ.fst_ae_eq).trans h0))).trans_eq
      (congrArg ((K : ℝ) * ·) (PropertyP.norm_sq_eq_integral hJ.snd_ae_eq))

/-- The derivatives of the two parts of a section. -/
private theorem norm_sq_covForm {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hφ : (wallLine r).toQuaternionBundle.IsTest φ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖(wallLine r).toQuaternionBundle.covForm 0 φ x‖ ^ 2 =
      ‖(MetricBundle.trivial (wallMetric r) ℝ).gradient (fun x => (φ x).imI) x‖ ^ 2 +
        ‖(wallLine r).toMetricBundle.gradient (fun x => partJ (φ x)) x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := hφ.isSmooth.isDiffAt x
  have h1 := norm_sq_partOne_add ((wallLine r).toQuaternionBundle.deriv i φ x)
  have h2 := QuaternionBundle.re_deriv_eq_zero (i := i) hx hφ.re_eq_zero
  have h3 : ‖partOne ((wallLine r).toQuaternionBundle.deriv i φ x)‖ ^ 2 =
      ‖((wallLine r).toQuaternionBundle.deriv i φ x).imI‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    simp [partOne, h2, sq]
  rw [covForm_zero_apply, ← h1, h3, MetricBundle.gradient_apply, MetricBundle.gradient_apply,
    (wallLine r).isParallel_partJ.deriv hx]
  exact congrArg (‖·‖ ^ 2 + _) ((wallLine r).isParallel_imI.deriv hx i).symm

/-- **The inequality of Poincaré** for sections whose part along the imaginary unit has mean
zero. -/
theorem IsWallBound.integral_norm_sq_le (h : IsWallBound r K)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hφ : (wallLine r).toQuaternionBundle.IsTest φ)
    (h0 : ∫ x, (φ x).imI ∂(wallMetric r).volume = 0) :
    ∫ x, ‖φ x‖ ^ 2 ∂(wallMetric r).volume ≤ (K + 1) *
      ∫ x, ‖(wallLine r).toQuaternionBundle.covForm 0 φ x‖ ^ 2 ∂(wallMetric r).volume := by
  have hf : (MetricBundle.trivial (wallMetric r) ℝ).IsSmooth fun x => (φ x).imI :=
    (wallLine r).isParallel_imI.isSmooth hφ.isSmooth
  have hg := (wallLine r).isParallel_partJ.isSmooth hφ.isSmooth
  have h1 := integral_sq_le h hf h0
  have h2 := (hasConstantCurvature_wallLine r).integral_le_gradient
    (isSurfaceTimesPlane_wallMetric r) hg (.of_compactSpace _)
  have i1 := (hf.memLp 2 (.of_compactSpace _)).integrable_norm_pow two_ne_zero
  have i2 := (hg.memLp 2 (.of_compactSpace _)).integrable_norm_pow two_ne_zero
  have i3 := (hf.memLp_gradient (.of_compactSpace _) 2).integrable_norm_pow two_ne_zero
  have i4 := (hg.memLp_gradient (.of_compactSpace _) 2).integrable_norm_pow two_ne_zero
  have h3 (x) : ‖φ x‖ ^ 2 = ‖(φ x).imI‖ ^ 2 + ‖partJ (φ x)‖ ^ 2 := by
    rw [← norm_sq_partOne_add, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    simp [partOne, hφ.re_eq_zero, sq]
  simp_rw [norm_sq_covForm hφ, h3]
  rw [integral_add i1 i2, integral_add i3 i4]
  have h4 : 0 ≤ ∫ x, ‖(MetricBundle.trivial (wallMetric r) ℝ).gradient (fun x => (φ x).imI) x‖ ^ 2
      ∂(wallMetric r).volume := integral_nonneg fun x => sq_nonneg _
  have h5 : 0 ≤ ∫ x, ‖partJ (φ x)‖ ^ 2 ∂(wallMetric r).volume :=
    integral_nonneg fun x => sq_nonneg _
  nlinarith [K.coe_nonneg]

/-- The bound in `L²`. -/
theorem IsWallBound.eLpNorm_two_le (h : IsWallBound r K)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hφ : (wallLine r).toQuaternionBundle.IsTest φ)
    (h0 : ∫ x, (φ x).imI ∂(wallMetric r).volume = 0) :
    (eLpNorm φ 2 (wallMetric r).volume).toReal ≤ (K + 1) *
      (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 φ) 2 (wallMetric r).volume).toReal := by
  have h1 := h.integral_norm_sq_le hφ h0
  have h2 := hφ.memLp (T := wallMetric r) 2
  have h3 := hφ.memLp_covForm (A := 0) (fun _ _ => .zero) 2
  rw [PropertyP.integral_sq_norm_eq h2, PropertyP.integral_sq_norm_eq h3] at h1
  refine (abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity)).2
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [K.coe_nonneg]

/-- The norm in `L²_1`. -/
private theorem norm_jet_le {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hφ : (wallLine r).toQuaternionBundle.IsTest φ)
    {J : (wallLine r).toQuaternionBundle.toMetricBundle.jets}
    (hJ : (wallLine r).toQuaternionBundle.toMetricBundle.IsJet J.1 φ)
    (h : (eLpNorm φ 2 (wallMetric r).volume).toReal ≤ (K + 1) *
      (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 φ) 2 (wallMetric r).volume).toReal) :
    ‖J‖ ≤ (K + 2) *
      (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 φ) 2 (wallMetric r).volume).toReal := by
  have h1 : ‖J‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂(wallMetric r).volume +
      ∫ x, ‖(wallLine r).toQuaternionBundle.covForm 0 φ x‖ ^ 2 ∂(wallMetric r).volume := by
    refine (WithLp.prod_norm_sq_eq_of_L2 J.1).trans (congrArg₂ (· + ·)
      (PropertyP.norm_sq_eq_integral hJ.fst_ae_eq)
      ((PropertyP.norm_sq_eq_integral hJ.snd_ae_eq).trans ?_))
    refine integral_congr_ae (.of_forall fun x => congrArg (‖·‖ ^ 2) (PiLp.ext fun i => ?_))
    exact (covForm_zero_apply φ x i).symm
  rw [PropertyP.integral_sq_norm_eq (hφ.memLp 2),
    PropertyP.integral_sq_norm_eq (hφ.memLp_covForm (A := 0) (fun _ _ => .zero) 2)] at h1
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [h1]
  nlinarith [K.coe_nonneg, ENNReal.toReal_nonneg (a := eLpNorm φ 2 (wallMetric r).volume),
    ENNReal.toReal_nonneg (a := eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 φ) 2
      (wallMetric r).volume)]

/-- **The inequality of Sobolev** for sections whose part along the imaginary unit has mean
zero. -/
theorem IsWallBound.eLpNorm_four_le (h : IsWallBound r K)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hφ : (wallLine r).toQuaternionBundle.IsTest φ)
    (h0 : ∫ x, (φ x).imI ∂(wallMetric r).volume = 0) :
    (eLpNorm φ 4 (wallMetric r).volume).toReal ≤ (K + 2) ^ 2 *
      (eLpNorm ((wallLine r).toQuaternionBundle.covForm 0 φ) 2 (wallMetric r).volume).toReal := by
  have h1 := h.eLpNorm_two_le hφ h0
  have h2 := hφ.isSmooth.exists_isJet (.of_compactSpace _)
  obtain ⟨J, hJ⟩ := h2
  have h3 := norm_jet_le hφ hJ h1
  have h4 := (eLpNorm_congr_ae hJ.fst_ae_eq).symm.trans_le
    (MetricBundle.isEmbedded _ h.isSobolevPiece J)
  have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) h4
  rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.coe_toReal] at h5
  refine h5.trans ?_
  push_cast
  nlinarith [K.coe_nonneg, norm_nonneg J, ENNReal.toReal_nonneg (a := eLpNorm
    ((wallLine r).toQuaternionBundle.covForm 0 φ) 2 (wallMetric r).volume)]

end FurtherProofs.InstantonKnot
