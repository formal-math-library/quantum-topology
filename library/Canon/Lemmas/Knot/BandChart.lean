/-
The chart of the band position of a Seifert surface.
-/
import Canon.Lemmas.Knot.BandPosition
import Canon.Lemmas.Knot.SeifertMatrixTransport
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Manifold3.ProjectiveChart
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The chart of the band position

The map `Knot.bandChart : (x, y, z) ↦ (x + y, (y - x) / smoothAbs (x + y), z)` is a
diffeomorphism of `ℝ³` with Jacobian determinant `2 / smoothAbs (x + y)`, hence an oriented
coordinate ball.  It carries the corner regions of the standard smoothing onto the half-planes
`z = 0`, `|y| ≥ 1`, the smoothing arcs onto the lines `z = 0`, `y = ± 1`, and the standard ball
into the cube of half-side `6`.  So a link with a surface in band position meets the image of the
standard ball in the image of the standard smoothing, and the surface meets it in the image of
the corner regions.

## Main results

* `Knot.bandChartDiffeo`: the chart as a diffeomorphism, with inverse `Knot.bandChartInv`.
* `Knot.det_fderiv_bandChart`, `Knot.isOrientedBall_bandChart`: the Jacobian determinant, and
  the chart as an oriented coordinate ball.
* `Knot.bandChart_image_cornerRegion`, `Knot.bandChart_image_smoothingArcs`,
  `Knot.bandChart_image_standardBall_subset`: the images of the standard pictures.
* `Knot.bandChart_overArc`, `Knot.bandChart_underArc`: the images of the strands of the crossing.
* `Knot.IsBandPosition.inter_image_standardBall`,
  `Knot.IsBandPosition.carrier_inter_image_standardBall`: a surface in band position and its
  link inside the image of the standard ball.
* `Knot.bandChartInv_upper`, `Knot.bandChartInv_lower`: the inverse chart on the two lines.
* `Knot.det_fderiv_bandChartDiffeo_symm_pos`: the inverse chart preserves the orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Skein

/-- The first coordinate of the chart of the band position. -/
@[simp]
theorem bandChart_zero (p : EuclideanSpace ℝ (Fin 3)) : bandChart p 0 = p 0 + p 1 := rfl

/-- The second coordinate of the chart of the band position. -/
@[simp]
theorem bandChart_one (p : EuclideanSpace ℝ (Fin 3)) :
    bandChart p 1 = (p 1 - p 0) / smoothAbs (p 0 + p 1) := rfl

/-- The third coordinate of the chart of the band position. -/
@[simp]
theorem bandChart_two (p : EuclideanSpace ℝ (Fin 3)) : bandChart p 2 = p 2 := rfl

/-- The inverse of the chart of the band position:
`(s, d, z) ↦ ((s - d smoothAbs s) / 2, (s + d smoothAbs s) / 2, z)`. -/
def bandChartInv (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(q 0 - q 1 * smoothAbs (q 0)) / 2, (q 0 + q 1 * smoothAbs (q 0)) / 2, q 2]

/-- The first coordinate of the inverse of the chart of the band position. -/
@[simp]
theorem bandChartInv_zero (q : EuclideanSpace ℝ (Fin 3)) :
    bandChartInv q 0 = (q 0 - q 1 * smoothAbs (q 0)) / 2 := rfl

/-- The second coordinate of the inverse of the chart of the band position. -/
@[simp]
theorem bandChartInv_one (q : EuclideanSpace ℝ (Fin 3)) :
    bandChartInv q 1 = (q 0 + q 1 * smoothAbs (q 0)) / 2 := rfl

/-- The inverse of the chart of the band position is a left inverse. -/
theorem bandChartInv_bandChart (p : EuclideanSpace ℝ (Fin 3)) : bandChartInv (bandChart p) = p := by
  have hk : smoothAbs (p 0 + p 1) ≠ 0 := (smoothAbs_pos _).ne'
  ext i
  fin_cases i
  · change (bandChart p 0 - bandChart p 1 * smoothAbs (bandChart p 0)) / 2 = p 0
    rw [bandChart_zero, bandChart_one, div_mul_cancel₀ _ hk]
    ring
  · change (bandChart p 0 + bandChart p 1 * smoothAbs (bandChart p 0)) / 2 = p 1
    rw [bandChart_zero, bandChart_one, div_mul_cancel₀ _ hk]
    ring
  · rfl

/-- The inverse of the chart of the band position is a right inverse. -/
theorem bandChart_bandChartInv (q : EuclideanSpace ℝ (Fin 3)) : bandChart (bandChartInv q) = q := by
  have hk : smoothAbs (q 0) ≠ 0 := (smoothAbs_pos _).ne'
  have h0 : bandChartInv q 0 + bandChartInv q 1 = q 0 := by
    rw [bandChartInv_zero, bandChartInv_one]
    ring
  ext i
  fin_cases i
  · exact h0
  · change (bandChartInv q 1 - bandChartInv q 0) / smoothAbs (bandChartInv q 0 + bandChartInv q 1) =
      q 1
    rw [h0, bandChartInv_zero, bandChartInv_one]
    field_simp
    ring
  · rfl

/-- The chart of the band position is injective. -/
theorem bandChart_injective : Function.Injective bandChart :=
  Function.LeftInverse.injective bandChartInv_bandChart

/-- The chart of the band position is smooth. -/
theorem contDiff_bandChart : ContDiff ℝ ∞ bandChart := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  fin_cases i
  · exact (hp 0).add (hp 1)
  · exact ((hp 1).sub (hp 0)).div (contDiff_smoothAbs.comp ((hp 0).add (hp 1)))
      fun v => (smoothAbs_pos _).ne'
  · exact hp 2

/-- The inverse of the chart of the band position is smooth. -/
theorem contDiff_bandChartInv : ContDiff ℝ ∞ bandChartInv := by
  rw [contDiff_euclidean]
  intro i
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  fin_cases i
  · exact ((hp 0).sub ((hp 1).mul (contDiff_smoothAbs.comp (hp 0)))).div_const 2
  · exact ((hp 0).add ((hp 1).mul (contDiff_smoothAbs.comp (hp 0)))).div_const 2
  · exact hp 2

/-- The chart of the band position, as a diffeomorphism of `ℝ³`. -/
def bandChartDiffeo : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := bandChart
  invFun := bandChartInv
  left_inv := bandChartInv_bandChart
  right_inv := bandChart_bandChartInv
  contMDiff_toFun := contDiff_bandChart.contMDiff
  contMDiff_invFun := contDiff_bandChartInv.contMDiff

/-- The inverse of the diffeomorphism of the band position. -/
@[simp]
theorem coe_bandChartDiffeo_symm : ⇑bandChartDiffeo.symm = bandChartInv := rfl

/-- The partial derivatives of the chart of the band position: with `w = y - x`,
`K = smoothAbs (x + y)` and `K'` the derivative of `smoothAbs` at `x + y`, they are
`(1, (-K - w K') / K², 0)`, `(1, (K - w K') / K², 0)` and `(0, 0, 1)`. -/
theorem fderiv_bandChart_single (p : EuclideanSpace ℝ (Fin 3)) :
    (fun j : Fin 3 => fderiv ℝ bandChart p (EuclideanSpace.single j (1 : ℝ))) =
      ![!₂[1, (-smoothAbs (p 0 + p 1) - (p 1 - p 0) * deriv smoothAbs (p 0 + p 1)) /
            smoothAbs (p 0 + p 1) ^ 2, 0],
        !₂[1, (smoothAbs (p 0 + p 1) - (p 1 - p 0) * deriv smoothAbs (p 0 + p 1)) /
            smoothAbs (p 0 + p 1) ^ 2, 0],
        !₂[0, 0, 1]] := by
  have hdiff : DifferentiableAt ℝ bandChart p :=
    (contDiff_bandChart.differentiable (by simp)).differentiableAt
  have hk : smoothAbs (p 0 + p 1) ≠ 0 := (smoothAbs_pos _).ne'
  have hK : HasDerivAt smoothAbs (deriv smoothAbs (p 0 + p 1)) (p 0 + p 1) :=
    ((contDiff_smoothAbs.differentiable (by simp)) _).hasDerivAt
  have hc0 : ∀ r : ℝ, HasDerivAt (fun _ : ℝ => r) 0 0 := fun r => hasDerivAt_const 0 r
  have hid : ∀ r : ℝ, HasDerivAt (fun t : ℝ => r + t) 1 0 := fun r => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add r
  -- the arguments of `smoothAbs` along the first two axes
  have hs0 : HasDerivAt (fun t : ℝ => p 0 + t + p 1) 1 0 := (hid (p 0)).add_const (p 1)
  have hs1 : HasDerivAt (fun t : ℝ => p 0 + (p 1 + t)) 1 0 := by
    simpa using (hid (p 1)).const_add (p 0)
  have hK0 : HasDerivAt (fun t : ℝ => smoothAbs (p 0 + t + p 1))
      (deriv smoothAbs (p 0 + p 1)) 0 := by
    have h : HasDerivAt smoothAbs (deriv smoothAbs (p 0 + p 1)) (p 0 + 0 + p 1) := by
      rw [add_zero]
      exact hK
    simpa [Function.comp_def] using h.comp 0 hs0
  have hK1 : HasDerivAt (fun t : ℝ => smoothAbs (p 0 + (p 1 + t)))
      (deriv smoothAbs (p 0 + p 1)) 0 := by
    have h : HasDerivAt smoothAbs (deriv smoothAbs (p 0 + p 1)) (p 0 + (p 1 + 0)) := by
      rw [add_zero]
      exact hK
    simpa [Function.comp_def] using h.comp 0 hs1
  have hn0 : HasDerivAt (fun t : ℝ => p 1 - (p 0 + t)) (-1) 0 := by
    simpa using (hid (p 0)).const_sub (p 1)
  have hn1 : HasDerivAt (fun t : ℝ => p 1 + t - p 0) 1 0 := (hid (p 1)).sub_const (p 0)
  have hq0 : HasDerivAt (fun t : ℝ => (p 1 - (p 0 + t)) / smoothAbs (p 0 + t + p 1))
      ((-smoothAbs (p 0 + p 1) - (p 1 - p 0) * deriv smoothAbs (p 0 + p 1)) /
        smoothAbs (p 0 + p 1) ^ 2) 0 := by
    have h := hn0.fun_div hK0 (by simpa using hk)
    simpa using h
  have hq1 : HasDerivAt (fun t : ℝ => (p 1 + t - p 0) / smoothAbs (p 0 + (p 1 + t)))
      ((smoothAbs (p 0 + p 1) - (p 1 - p 0) * deriv smoothAbs (p 0 + p 1)) /
        smoothAbs (p 0 + p 1) ^ 2) 0 := by
    have h := hn1.fun_div hK1 (by simpa using hk)
    simpa using h
  funext j
  fin_cases j
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 0 ?_
      simpa using hs0
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 1 ?_
      simpa using hq0
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 2 ?_
      simpa using hc0 (p 2)
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 0 ?_
      simpa using hs1
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 1 ?_
      simpa using hq1
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 2 ?_
      simpa using hc0 (p 2)
  · ext i
    fin_cases i
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 0 ?_
      simpa using hc0 (p 0 + p 1)
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 1 ?_
      simpa using hc0 ((p 1 - p 0) / smoothAbs (p 0 + p 1))
    · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 2 ?_
      simpa using hid (p 2)

/-- The Jacobian determinant of the chart of the band position at `(x, y, z)` is
`2 / smoothAbs (x + y)`. -/
theorem det_fderiv_bandChart (p : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ bandChart p).det = 2 / smoothAbs (p 0 + p 1) := by
  have hk : smoothAbs (p 0 + p 1) ≠ 0 := (smoothAbs_pos _).ne'
  rw [ContinuousLinearMap.det, ← Manifold.Orientation.basisFun_det_apply_single]
  simp only [ContinuousLinearMap.coe_coe]
  rw [fderiv_bandChart_single, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  field_simp
  ring

/-- The Jacobian determinant of the chart of the band position is positive. -/
theorem det_fderiv_bandChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ bandChart p).det := by
  rw [det_fderiv_bandChart]
  exact div_pos two_pos (smoothAbs_pos _)

/-- The chart of the band position is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_bandChart :
    IsOrientedBall (Manifold.Orientation.euclidean 3) bandChart := by
  refine ⟨contDiff_bandChart.contMDiff, fun p => ?_, bandChart_injective.injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have h := det_fderiv_bandChart_pos p
  rw [ContinuousLinearMap.det, ← Manifold.Orientation.basisFun_det_apply_single] at h
  exact h

/-- The image of a set under the chart of the band position is its preimage under the
inverse. -/
theorem bandChart_image_eq_preimage (s : Set (EuclideanSpace ℝ (Fin 3))) :
    bandChart '' s = bandChartInv ⁻¹' s :=
  congrFun (Set.image_eq_preimage_of_inverse bandChartInv_bandChart bandChart_bandChartInv) s

/-- A point lies in the corner regions exactly when the chart of the band position carries it
into the half-planes `z = 0`, `|y| ≥ 1`. -/
theorem mem_cornerRegion_iff_bandChart {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cornerRegion ↔ bandChart p 2 = 0 ∧ 1 ≤ |bandChart p 1| := by
  rw [bandChart_two, bandChart_one, abs_div, abs_of_pos (smoothAbs_pos _),
    le_div_iff₀ (smoothAbs_pos _), one_mul]
  rfl

/-- A point lies on the smoothing arcs exactly when the chart of the band position carries it
to the lines `z = 0`, `|y| = 1`. -/
theorem mem_smoothingArcs_iff_bandChart {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ smoothingArcs ↔ bandChart p 2 = 0 ∧ |bandChart p 1| = 1 := by
  rw [bandChart_two, bandChart_one, abs_div, abs_of_pos (smoothAbs_pos _),
    div_eq_one_iff_eq (smoothAbs_pos _).ne']
  rfl

/-- The chart of the band position carries the corner regions onto the two half-planes `z = 0`,
`|y| ≥ 1`. -/
theorem bandChart_image_cornerRegion :
    bandChart '' cornerRegion = {p | p 2 = 0 ∧ 1 ≤ |p 1|} := by
  rw [bandChart_image_eq_preimage]
  ext q
  rw [Set.mem_preimage, mem_cornerRegion_iff_bandChart, bandChart_bandChartInv]
  rfl

/-- The chart of the band position carries the smoothing arcs onto the two lines `z = 0`,
`|y| = 1`. -/
theorem bandChart_image_smoothingArcs :
    bandChart '' smoothingArcs = {p | p 2 = 0 ∧ |p 1| = 1} := by
  rw [bandChart_image_eq_preimage]
  ext q
  rw [Set.mem_preimage, mem_smoothingArcs_iff_bandChart, bandChart_bandChartInv]
  rfl

/-- The chart of the band position carries the standard ball into the cube of half-side `6`. -/
theorem bandChart_image_standardBall_subset :
    bandChart '' standardBall ⊆ {p | ∀ k, |p k| ≤ 6} := by
  rintro - ⟨p, hp, rfl⟩ k
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  fin_cases k
  · change |p 0 + p 1| ≤ 6
    rw [abs_le]
    constructor <;> linarith
  · change |(p 1 - p 0) / smoothAbs (p 0 + p 1)| ≤ 6
    rw [abs_div, abs_of_pos (smoothAbs_pos _), div_le_iff₀ (smoothAbs_pos _)]
    have hw : |p 1 - p 0| ≤ 6 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [one_le_smoothAbs (p 0 + p 1), abs_nonneg (p 1 - p 0)]
  · change |p 2| ≤ 6
    rw [abs_le]
    constructor <;> linarith

/-- The chart of the band position commutes with the reflection in the plane `z = 0`. -/
theorem bandChart_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    bandChart (mirrorMap p) = mirrorMap (bandChart p) := by
  ext i
  fin_cases i <;> rfl

/-- The image of the upper strand of the standard crossing under the chart of the band
position. -/
theorem bandChart_overArc (t : ℝ) :
    bandChart (overArc t) = !₂[t, -t / smoothAbs t, hill t] := by
  ext i
  fin_cases i
  · change t + 0 = t
    rw [add_zero]
  · change (0 - t) / smoothAbs (t + 0) = -t / smoothAbs t
    rw [add_zero, zero_sub]
  · rfl

/-- The image of the lower strand of the standard crossing under the chart of the band
position. -/
theorem bandChart_underArc (t : ℝ) :
    bandChart (underArc t) = !₂[t, t / smoothAbs t, -hill t] := by
  ext i
  fin_cases i
  · change 0 + t = t
    rw [zero_add]
  · change (t - 0) / smoothAbs (0 + t) = t / smoothAbs t
    rw [zero_add, sub_zero]
  · rfl

/-- Away from the origin the rounded absolute value is the absolute value and the hill
vanishes. -/
theorem smoothAbs_eq_and_hill_eq_zero {t : ℝ} (h : 2 ≤ t * t) : smoothAbs t = |t| ∧ hill t = 0 := by
  refine ⟨smoothAbs_eq_abs h, hill_of_one_le ?_⟩
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg t]

/-- The rounded absolute value is `1` at the origin. -/
theorem _root_.Skein.smoothAbs_zero : smoothAbs 0 = 1 := by
  unfold smoothAbs
  rw [mul_zero, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num), zero_add,
    Real.sqrt_one]

/-- The derivative of the rounded absolute value vanishes at the origin: the function is
even. -/
theorem _root_.Skein.deriv_smoothAbs_zero : deriv smoothAbs 0 = 0 := by
  have h : HasDerivAt smoothAbs (deriv smoothAbs 0) 0 :=
    ((contDiff_smoothAbs.differentiable (by simp)) 0).hasDerivAt
  have h' : HasDerivAt (fun u : ℝ => smoothAbs (-u)) (-deriv smoothAbs 0) 0 := by
    have h0 : HasDerivAt smoothAbs (deriv smoothAbs 0) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact h
    simpa [Function.comp_def] using h0.comp 0 (hasDerivAt_neg (0 : ℝ))
  have e : (fun u : ℝ => smoothAbs (-u)) = smoothAbs := funext smoothAbs_neg
  rw [e] at h'
  have := h.unique h'
  linarith

/-- The inverse of a diffeomorphism of `ℝ³` with positive Jacobian determinant has positive
Jacobian determinant. -/
theorem det_fderiv_symm_pos
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (h : ∀ x, 0 < (fderiv ℝ Φ x).det) (q : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ Φ.symm q).det := by
  have hcomp : (fderiv ℝ Φ (Φ.symm q) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (fderiv ℝ Φ.symm q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      LinearMap.id :=
    LinearMap.ext fun x => fderiv_diffeo_comp_symm Φ q x
  have hdet : (fderiv ℝ Φ (Φ.symm q)).det * (fderiv ℝ Φ.symm q).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp, hcomp,
      LinearMap.det_id]
  have h1 := h (Φ.symm q)
  by_contra hneg
  nlinarith [not_lt.1 hneg]

/-- The Jacobian determinant of the diffeomorphism of the band position is positive. -/
theorem det_fderiv_bandChartDiffeo_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ bandChartDiffeo p).det :=
  det_fderiv_bandChart_pos p

/-- The Jacobian determinant of the inverse of the diffeomorphism of the band position is
positive. -/
theorem det_fderiv_bandChartDiffeo_symm_pos (q : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ bandChartDiffeo.symm q).det :=
  det_fderiv_symm_pos bandChartDiffeo det_fderiv_bandChartDiffeo_pos q

/-- The chart of the band position carries the standard ball into the cube of half-side `6`,
coordinate by coordinate. -/
theorem abs_bandChart_le {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) (k : Fin 3) :
    |bandChart p k| ≤ 6 :=
  bandChart_image_standardBall_subset ⟨p, hp, rfl⟩ k

/-- The inverse chart on the line `y = 1`, `z = 0`: the arc of the standard smoothing from the
negative `x`-axis to the positive `y`-axis. -/
theorem bandChartInv_upper (t : ℝ) :
    bandChartInv !₂[t, 1, 0] = !₂[(t - smoothAbs t) / 2, (t + smoothAbs t) / 2, 0] := by
  ext k
  fin_cases k
  · change (t - 1 * smoothAbs t) / 2 = (t - smoothAbs t) / 2
    rw [one_mul]
  · change (t + 1 * smoothAbs t) / 2 = (t + smoothAbs t) / 2
    rw [one_mul]
  · rfl

/-- The inverse chart on the line `y = -1`, `z = 0`: the arc of the standard smoothing from the
negative `y`-axis to the positive `x`-axis. -/
theorem bandChartInv_lower (t : ℝ) :
    bandChartInv !₂[t, -1, 0] = !₂[(t + smoothAbs t) / 2, (t - smoothAbs t) / 2, 0] := by
  ext k
  fin_cases k
  · change (t - -1 * smoothAbs t) / 2 = (t + smoothAbs t) / 2
    ring
  · change (t + -1 * smoothAbs t) / 2 = (t - smoothAbs t) / 2
    ring
  · rfl

/-- The derivative of the chart of the band position does not change the third coordinate. -/
theorem fderiv_bandChart_apply_two (p w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ bandChart p w 2 = w 2 := by
  have hd : DifferentiableAt ℝ bandChart p :=
    (contDiff_bandChart.differentiable (by simp)).differentiableAt
  have h := ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := bandChart p)).comp p hd.hasFDerivAt
  have e : (⇑(EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) ∘ bandChart =
      ⇑(EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
  rw [e] at h
  have h2 := h.unique (EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A w) h2

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n}

/-- A surface in band position meets the image of the standard ball under the chart of the band
position in the image of the corner regions. -/
theorem IsBandPosition.inter_image_standardBall (h : IsBandPosition L F i j) :
    F ∩ bandChart '' standardBall = bandChart '' (cornerRegion ∩ standardBall) := by
  rw [Set.image_inter bandChart_injective, bandChart_image_cornerRegion]
  ext x
  constructor
  · rintro ⟨hxF, hxB⟩
    have hx7 : x ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 7} := fun k =>
      (bandChart_image_standardBall_subset hxB k).trans (by norm_num)
    have hx : x ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hxF, hx7⟩
    rw [h.surface] at hx
    exact ⟨⟨hx.1, hx.2.1⟩, hxB⟩
  · rintro ⟨⟨hx2, hx1⟩, hxB⟩
    have hx7 : ∀ k, |x k| ≤ 7 := fun k =>
      (bandChart_image_standardBall_subset hxB k).trans (by norm_num)
    have hx : x ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := by
      rw [h.surface]
      exact ⟨hx2, hx1, hx7⟩
    exact ⟨hx.1, hxB⟩

/-- A link with a surface in band position meets the image of the standard ball under the chart
of the band position in the image of the smoothing arcs. -/
theorem IsBandPosition.carrier_inter_image_standardBall (h : IsBandPosition L F i j) :
    L.carrier ∩ bandChart '' standardBall = bandChart '' (smoothingArcs ∩ standardBall) := by
  rw [Set.image_inter bandChart_injective, bandChart_image_smoothingArcs]
  ext x
  constructor
  · rintro ⟨hxL, hxB⟩
    have hx7 : x ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 7} := fun k =>
      (bandChart_image_standardBall_subset hxB k).trans (by norm_num)
    have hx : x ∈ L.carrier ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hxL, hx7⟩
    rw [h.carrier] at hx
    exact ⟨⟨hx.1, hx.2.1⟩, hxB⟩
  · rintro ⟨⟨hx2, hx1⟩, hxB⟩
    have hx7 : ∀ k, |x k| ≤ 7 := fun k =>
      (bandChart_image_standardBall_subset hxB k).trans (by norm_num)
    have hx : x ∈ L.carrier ∩ {p | ∀ k, |p k| ≤ 7} := by
      rw [h.carrier]
      exact ⟨hx2, hx1, hx7⟩
    exact ⟨hx.1, hxB⟩

end Knot
