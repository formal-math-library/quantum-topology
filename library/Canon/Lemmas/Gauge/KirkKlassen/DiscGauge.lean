/-
A map of the plane to `SU(2)` which is the `k`-th power of the torus away from the origin.
-/
import Canon.Lemmas.Gauge.KirkKlassen.TubeForms
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.Gauge.Holonomy.Section
import Canon.Lemmas.Gauge.Holonomy.FromPrimitives
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The extension of a loop in the torus over the disc

* `Gauge.discGauge k`: a smooth map of the plane to `SU(2)`.
* `Gauge.star_discGauge_mul_fderiv`: for `‖w‖ ≥ 1 / 2` its logarithmic derivative is `k` times
  the angle form times `-2πi diag (1, -1)`, and its values commute with this matrix.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set Filter

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

namespace Gauge

noncomputable section

/-- The vector whose frame gives `Gauge.discGauge 1`. -/
def discVector (w : ℂ) : Fin 2 → ℂ :=
  ![starRingEnd ℂ w,
    ((1 - Real.smoothTransition ((Complex.normSq w - 1 / 100) / (15 / 100)) : ℝ) : ℂ)]

theorem discVector_ne_zero (w : ℂ) : discVector w ≠ 0 := by
  intro h
  have h0 : w = 0 := by simpa [discVector] using congrFun h 0
  have h1 := congrFun h 1
  simp only [discVector, h0, map_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num)] at h1
  simp at h1

theorem contDiff_discVector : ContDiff ℝ ∞ discVector := by
  refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨Complex.conjCLE.contDiff, ?_⟩)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((Knot.contDiff_normSq.sub contDiff_const).div_const _)))

/-- The `k`-th power of the frame of the vector `(w̄, c (‖w‖²))`, `c` a bump at the origin. -/
def discGauge (k : ℤ) (w : ℂ) : specialUnitaryGroup (Fin 2) ℂ :=
  unitFrame (discVector w) ^ k

theorem contDiff_coe_discGauge (k : ℤ) :
    ContDiff ℝ ∞ fun w => (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : ContDiff ℝ ∞ fun w => (unitFrame (discVector w) : Matrix (Fin 2) (Fin 2) ℂ) :=
    contDiff_iff_contDiffAt.2 fun w =>
      (contDiffAt_unitFrame (discVector_ne_zero w)).comp w contDiff_discVector.contDiffAt
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [discGauge, zpow_natCast, SubmonoidClass.coe_pow]
    exact h1.pow n
  · simp only [discGauge, zpow_neg, zpow_natCast, coe_inv_specialUnitaryGroup,
      SubmonoidClass.coe_pow]
    exact (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp
      (h1.pow n)

/-- For `‖w‖ > 2 / 5` the gauge is the `k`-th power of `w̄ / ‖w‖` in the torus. -/
theorem coe_discGauge_of_le (k : ℤ) {w : ℂ} (hw : 2 / 5 < ‖w‖) :
    (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(starRingEnd ℂ w / (‖w‖ : ℂ)) ^ k,
        ((starRingEnd ℂ w / (‖w‖ : ℂ)) ^ k)⁻¹] := by
  have hn : 0 < ‖w‖ := lt_trans (by norm_num) hw
  have hz : starRingEnd ℂ w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, hn.ne']
  set z : Circle := ⟨_, hz⟩
  have hv : discVector w = ![starRingEnd ℂ w, 0] := by
    rw [discVector, Real.smoothTransition.one_of_one_le]
    · simp
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 15 / 100), Complex.normSq_eq_norm_sq]
      nlinarith
  have h1 : unitFrame (discVector w) = torusSU2 z := by
    refine Subtype.ext ?_
    rw [coe_unitFrame (discVector_ne_zero w), hv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [columnMatrix, columnNormSq, torusSU2, z, Complex.normSq_eq_norm_sq, Real.sqrt_sq hn.le,
        Complex.real_smul, div_eq_inv_mul]
    have := Complex.mul_conj' w
    have hne : (‖w‖ : ℂ) ≠ 0 := by simpa using hn.ne'
    have hwc : starRingEnd ℂ w ≠ 0 := by simpa using norm_pos_iff.1 hn
    field_simp
    linear_combination this
  rw [discGauge, h1, ← map_zpow]
  ext i j
  have hzk : ((z ^ k : Circle) : ℂ) = (z : ℂ) ^ k := Circle.coe_zpow z k
  fin_cases i <;> fin_cases j <;> simp [torusSU2] <;> exact hzk

/-- The logarithmic derivative of `w̄ / ‖w‖` along a line. -/
theorem hasDerivAt_conj_div_norm {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => starRingEnd ℂ (w + t * v) / (‖w + t * v‖ : ℂ))
      (starRingEnd ℂ w / (‖w‖ : ℂ) *
        (-(((starRingEnd ℂ w * v).im / Complex.normSq w : ℝ) : ℂ) * Complex.I)) 0 := by
  have hn : (0 : ℝ) < Complex.normSq w := Complex.normSq_pos.2 hw
  have h1 : HasDerivAt (fun t : ℝ => w + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).comp_ofReal.const_add w
  have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (w + t * v)) (starRingEnd ℂ v) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1
  have hre : HasDerivAt (fun t : ℝ => (w + t * v).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1
  have him : HasDerivAt (fun t : ℝ => (w + t * v).im) v.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
  have hsq : HasDerivAt (fun t : ℝ => Complex.normSq (w + t * v))
      (2 * (starRingEnd ℂ w * v).re) 0 := by
    simp only [Complex.normSq_apply]
    exact ((hre.mul hre).add (him.mul him)).congr_deriv (by simp; ring)
  have hnorm : HasDerivAt (fun t : ℝ => ((‖w + t * v‖ : ℝ) : ℂ))
      (((2 * (starRingEnd ℂ w * v).re) / (2 * ‖w‖) : ℝ) : ℂ) 0 := by
    refine HasDerivAt.ofReal_comp ?_
    have h := hsq.sqrt (by simpa using hn.ne')
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [← Complex.norm_def] at h
    exact h
  refine (hc.div hnorm (by simpa using hw)).congr_deriv ?_
  have hne : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  field_simp
  apply Complex.ext
  all_goals
    have := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at this
    simp [← Complex.ofReal_pow]
  · linear_combination (-v.re) * this
  · linear_combination (v.im) * this

/-- **The logarithmic derivative off the origin.**  For `‖w‖ ≥ 1 / 2` it is `k` times the angle
form times `-2πi diag (1, -1)`. -/
theorem star_discGauge_mul_fderiv (k : ℤ) {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) (v : ℂ) :
    star (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) *
        fderiv ℝ (fun z => (discGauge k z : Matrix (Fin 2) (Fin 2) ℂ)) w v =
      ((k : ℝ) * (turnWeight (Complex.normSq w) / (2 * Real.pi) * (starRingEnd ℂ w * v).im)) •
        turnGenerator ∧
    Commute (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) turnGenerator := by
  have hn : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 hn
  have hw' : 2 / 5 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw
  set φ : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
  have hφn : ‖φ ^ k‖ = 1 := by simp [φ, hn.ne']
  have hφ : φ ≠ 0 := by simp [φ, hw0]
  have hcomm : Commute (discGauge k w : Matrix (Fin 2) (Fin 2) ℂ) turnGenerator := by
    rw [coe_discGauge_of_le k hw', turnGenerator]
    exact Commute.smul_right
      (by simp [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, mul_comm]) _
  refine ⟨?_, hcomm⟩
  set d : ℂ := (k : ℂ) * (-(((starRingEnd ℂ w * v).im / Complex.normSq w : ℝ) : ℂ) * Complex.I)
  have hl : HasDerivAt (fun t : ℝ => w + t * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).comp_ofReal.const_add w
  have hev : ∀ᶠ t : ℝ in 𝓝 0, 2 / 5 < ‖w + t * v‖ :=
    hl.continuousAt.norm.tendsto.eventually (eventually_gt_nhds (by simpa using hw'))
  have h0 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ (w + t * v) / (‖w + t * v‖ : ℂ)) ^ k)
      (φ ^ k * d) 0 := by
    have hb := hasDerivAt_conj_div_norm hw0 v
    refine ((hasDerivAt_zpow k _ (Or.inl (by simpa using hφ))).comp_of_eq 0 hb
      (by simp [φ])).congr_deriv ?_
    rw [zpow_sub_one₀ hφ]
    simp only [d]
    field_simp
    ring
  have hG : HasDerivAt (fun t : ℝ => (discGauge k (w + t * v) : Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.diagonal ![φ ^ k * d, -((φ ^ k)⁻¹ * d)]) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ![(starRingEnd ℂ (w + t * v) / (‖w + t * v‖ : ℂ)) ^ k,
        ((starRingEnd ℂ (w + t * v) / (‖w + t * v‖ : ℂ)) ^ k)⁻¹])
        ![φ ^ k * d, -((φ ^ k)⁻¹ * d)] 0 := by
      refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h0, (h0.inv ?_).congr_deriv ?_⟩)
      · simpa using zpow_ne_zero k hφ
      · have := zpow_ne_zero k hφ
        simp only [Complex.ofReal_zero, zero_mul, add_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        show -(φ ^ k * d) / (φ ^ k) ^ 2 = _
        field_simp
    refine ((LinearMap.toContinuousLinearMap
      (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt 0 h1
        ).congr_of_eventuallyEq
      ?_
    filter_upwards [hev] with t ht
    exact coe_discGauge_of_le k ht
  have hf := ((contDiff_coe_discGauge k).differentiable (by simp) w).hasFDerivAt
  have hG' := hf.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [hG'.unique hG, coe_discGauge_of_le k hw', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, turnGenerator,
    turnWeight, Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16 / 100), Complex.normSq_eq_norm_sq]; nlinarith)]
  have hc : starRingEnd ℂ (φ ^ k) = (φ ^ k)⁻¹ := (Complex.inv_eq_conj hφn).symm
  have hp := zpow_ne_zero k hφ
  have hN : (Complex.normSq w : ℂ) ≠ 0 := by simpa using hw0
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  generalize φ ^ k = e at hc hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hc, d, Complex.real_smul, Matrix.diagonal] <;> field_simp

end

end Gauge
