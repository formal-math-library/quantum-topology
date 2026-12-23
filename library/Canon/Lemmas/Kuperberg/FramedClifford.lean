/-
A framed Heegaard diagram of genus one of the 3-sphere, with one crossing.
-/
import Canon.Lemmas.Kuperberg.CliffordFrame
import Canon.Lemmas.Kuperberg.CliffordLowerAngles
import Canon.Lemmas.Kuperberg.CliffordUpperAngles
import Canon.Lemmas.Kuperberg.CliffordWindingLower
import Canon.Lemmas.Kuperberg.CliffordWindingUpper
import Canon.Lemmas.Kuperberg.CliffordWindingTwo
import Canon.Lemmas.Kuperberg.CliffordZeros
import Canon.Lemmas.Kuperberg.CliffordTurnedChart
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.FramedZeroChart
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Knot.StandardCurves

/-!
# A framed Heegaard diagram of genus one of the 3-sphere

The standard Heegaard diagram of genus one of the 3-sphere, on the Clifford torus, with the lower
circle `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2`, is framed by the turned
quaternion frame `Kuperberg.cliffordFrame`. Its code: the lower circle has the integer `1`, the
upper circle the integer `0`, and the crossing has `n = -1` and `t = 0`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-- Multiplying a plane vector by a positive number keeps its angles. -/
theorem isAngle_pos_mul {x y a r : ℝ} (h : IsAngle x y a) (hr : 0 < r) :
    IsAngle (r * x) (r * y) a := by
  refine ⟨?_, ?_⟩
  · linear_combination r * h.1
  · have h2 := mul_pos hr h.2
    linarith

/-! ### The two circles -/

section Circles

variable {c : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The point of the lower circle at the angle `s`. -/
theorem coe_cliffordLower_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) (s : ℝ) :
    (c (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos s / √2, Real.sin s / √2, -1 / √2, 0 / √2] := by
  rw [hc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_div]

/-- The point of the upper circle at the angle `s`. -/
theorem coe_cliffordUpper_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (s : ℝ) :
    (c (Circle.exp s) : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0 / √2, Real.cos s / √2, Real.sin s / √2] := by
  rw [hc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_div]

/-- A curve in the 3-sphere is smooth when it is smooth as a curve in `ℝ⁴`. -/
theorem contMDiff_sphere_curve {f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContDiff ℝ ∞ fun s => (f s : EuclideanSpace ℝ (Fin 4))) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3) (contMDiff_iff_contDiff.2 hf) fun s => (f s).2

/-- The lower circle is a smooth curve. -/
theorem contMDiff_cliffordLower_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) := by
  refine contMDiff_sphere_curve ?_
  simp only [coe_cliffordLower_exp hc]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos.div_const _
  · exact Real.contDiff_sin.div_const _
  · exact contDiff_const
  · exact contDiff_const

/-- The upper circle is a smooth curve. -/
theorem contMDiff_cliffordUpper_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) := by
  refine contMDiff_sphere_curve ?_
  simp only [coe_cliffordUpper_exp hc]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact Real.contDiff_cos.div_const _
  · exact Real.contDiff_sin.div_const _

/-- The velocity of the lower circle, in `ℝ⁴`. -/
theorem mvfderiv_coe_cliffordLower_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) (τ : ℝ) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) =
      (1 : ℝ) • (!₂[-Real.sin τ / √2, Real.cos τ / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
        (0 : ℝ) • (!₂[0, 0, -0 / √2, -1 / √2] : EuclideanSpace ℝ (Fin 4)) := by
  rw [← Manifold.fderiv_coe_sphere_comp_apply 3
    ((contMDiff_cliffordLower_exp hc).mdifferentiableAt (by simp)) (1 : ℝ)]
  simp only [coe_cliffordLower_exp hc, one_smul, zero_smul, add_zero]
  have hd : HasDerivAt (fun y : ℝ => (!₂[Real.cos y / √2, Real.sin y / √2, -1 / √2, 0 / √2] :
      EuclideanSpace ℝ (Fin 4))) !₂[-Real.sin τ / √2, Real.cos τ / √2, 0, 0] τ := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using (Real.hasDerivAt_cos τ).div_const (√2)
    · simpa using (Real.hasDerivAt_sin τ).div_const (√2)
    · simpa using hasDerivAt_const τ (-1 / √2)
    · simpa using hasDerivAt_const τ (0 / √2 : ℝ)
  exact hd.deriv

/-- The velocity of the upper circle, in `ℝ⁴`. -/
theorem mvfderiv_coe_cliffordUpper_exp
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (τ : ℝ) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) =
      (0 : ℝ) • (!₂[-0 / √2, -1 / √2, 0, 0] : EuclideanSpace ℝ (Fin 4)) +
        (1 : ℝ) • (!₂[0, 0, -Real.sin τ / √2, Real.cos τ / √2] : EuclideanSpace ℝ (Fin 4)) := by
  rw [← Manifold.fderiv_coe_sphere_comp_apply 3
    ((contMDiff_cliffordUpper_exp hc).mdifferentiableAt (by simp)) (1 : ℝ)]
  simp only [coe_cliffordUpper_exp hc, one_smul, zero_smul, zero_add]
  have hd : HasDerivAt (fun y : ℝ => (!₂[-1 / √2, 0 / √2, Real.cos y / √2, Real.sin y / √2] :
      EuclideanSpace ℝ (Fin 4))) !₂[0, 0, -Real.sin τ / √2, Real.cos τ / √2] τ := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const τ (-1 / √2)
    · simpa using hasDerivAt_const τ (0 / √2 : ℝ)
    · simpa using (Real.hasDerivAt_cos τ).div_const (√2)
    · simpa using (Real.hasDerivAt_sin τ).div_const (√2)
  exact hd.deriv

/-- The lower circle lies on the Clifford torus. -/
theorem cliffordHeight_cliffordLower
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) (u : Circle) :
    cliffordHeight (c u) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  have h4 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h5 := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h5
    linarith
  rw [cliffordHeight, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linarith

/-- The upper circle lies on the Clifford torus. -/
theorem cliffordHeight_cliffordUpper
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) (u : Circle) :
    cliffordHeight (c u) = 0 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  have h4 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h5 := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h5
    linarith
  rw [cliffordHeight, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linarith

/-- The rotation and the twist of the turned frame along the lower circle: the total rotation of
the circle is `1/2`. -/
theorem isCircleRotation_cliffordLower
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    {ϑ ψ : ℝ → ℝ} (hϑ : Continuous ϑ) (hψ : Continuous ψ)
    (hang : ∀ τ ∈ Ioo 0 (2 * π),
      IsAngle (cliffXA (Real.cos τ) (Real.sin τ) (-1) 0)
          (-cliffXB (Real.cos τ) (Real.sin τ) (-1) 0) (ϑ τ) ∧
        IsAngle (cliffN1 (Real.cos τ) (Real.sin τ) (-1) 0)
          (cliffN2 (Real.cos τ) (Real.sin τ) (-1) 0) (ψ τ))
    (h0 : ϑ 0 = 0) (h2 : ϑ (2 * π) = 1 / 2) (hψ0 : ψ 0 = -1 / 8) (hψ2 : ψ (2 * π) = -5 / 8) :
    IsCircleRotation (I := 𝓡 3) cliffordFrame cliffordHeight c (-1) ϑ ψ (1 / 2) (-1 / 8) := by
  have hB : (-1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have hs4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp1 : (c 1 : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0 / √2, -1 / √2, 0 / √2] := by
    rw [hc, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
  obtain ⟨b0, b1, b2⟩ := frameGradient_cliffordFrame_torus (cA := 1) (sA := 0) (cB := -1)
    (sB := 0) (by norm_num) hB hp1
  refine ⟨contMDiff_cliffordLower_exp hc, hϑ.continuousOn, hψ.continuousOn,
    fun τ hτ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn : 0 < 1 + cliffRe (Real.cos τ) (Real.sin τ) (-1) 0 ^ 2 +
        cliffIm (Real.cos τ) (Real.sin τ) (-1) 0 ^ 2 := by positivity
    obtain ⟨-, g1, g2⟩ := frameGradient_cliffordFrame_torus (Real.cos_sq_add_sin_sq τ) hB
      (coe_cliffordLower_exp hc τ)
    obtain ⟨v0, v12⟩ := cliffordFrame_symm_torus (Real.cos_sq_add_sin_sq τ) hB
      (coe_cliffordLower_exp hc τ) (mvfderiv_coe_cliffordLower_exp hc τ)
    rw [sum_frameGradient_cliffordFrame_sq _ (cliffordHeight_cliffordLower hc _), hs4]
    unfold frameVelocity
    rw [v0, v12, g1, g2]
    obtain ⟨a1, a2⟩ := hang τ hτ
    constructor
    · convert isAngle_pos_mul a1 (one_div_pos.2 hn) using 1 <;> field_simp <;> ring
    · convert isAngle_pos_mul a2 (div_pos two_pos hn) using 1 <;> field_simp
  · have h := (hϑ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at h
  · have h := (hϑ.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
    rwa [h2] at h
  · have h := (hψ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hψ0] at h
  · have h := (hψ.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
    rw [hψ2] at h
    convert h using 2
    norm_num
  · intro z hz
    have h8 : (8 * z : ℤ) = -1 := by
      have h9 : (8 : ℝ) * z = -1 := by linarith
      exact_mod_cast h9
    omega
  · rw [b1]
    norm_num [cliffN1, cliffRe, cliffIm]
  · rw [b2]
    norm_num [cliffN2, cliffRe, cliffIm]
  · rw [b0]
    norm_num [cliffRe, cliffIm]

/-- The rotation and the twist of the turned frame along the upper circle: the total rotation of
the circle is `1/2`. -/
theorem isCircleRotation_cliffordUpper
    (hc : ∀ u, (c u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {ϑ ψ : ℝ → ℝ} (hϑ : Continuous ϑ) (hψ : Continuous ψ)
    (hang : ∀ τ ∈ Ioo 0 (2 * π),
      IsAngle (cliffXB (-1) 0 (Real.cos τ) (Real.sin τ))
          (cliffXA (-1) 0 (Real.cos τ) (Real.sin τ)) (ϑ τ) ∧
        IsAngle (cliffN1 (-1) 0 (Real.cos τ) (Real.sin τ))
          (cliffN2 (-1) 0 (Real.cos τ) (Real.sin τ)) (ψ τ))
    (h0 : ϑ 0 = 0) (h2 : ϑ (2 * π) = 1 / 2) (hψ0 : ψ 0 = 3 / 8) (hψ2 : ψ (2 * π) = 7 / 8) :
    IsCircleRotation (I := 𝓡 3) cliffordFrame cliffordHeight c 1 ϑ ψ (1 / 2) (3 / 8) := by
  have hA : (-1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have hs4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp1 : (c 1 : EuclideanSpace ℝ (Fin 4)) = !₂[-1 / √2, 0 / √2, 1 / √2, 0 / √2] := by
    rw [hc, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
  obtain ⟨b0, b1, b2⟩ := frameGradient_cliffordFrame_torus (cA := -1) (sA := 0) (cB := 1)
    (sB := 0) hA (by norm_num) hp1
  refine ⟨contMDiff_cliffordUpper_exp hc, hϑ.continuousOn, hψ.continuousOn,
    fun τ hτ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hn : 0 < 1 + cliffRe (-1) 0 (Real.cos τ) (Real.sin τ) ^ 2 +
        cliffIm (-1) 0 (Real.cos τ) (Real.sin τ) ^ 2 := by positivity
    obtain ⟨-, g1, g2⟩ := frameGradient_cliffordFrame_torus hA (Real.cos_sq_add_sin_sq τ)
      (coe_cliffordUpper_exp hc τ)
    obtain ⟨v0, v12⟩ := cliffordFrame_symm_torus hA (Real.cos_sq_add_sin_sq τ)
      (coe_cliffordUpper_exp hc τ) (mvfderiv_coe_cliffordUpper_exp hc τ)
    rw [sum_frameGradient_cliffordFrame_sq _ (cliffordHeight_cliffordUpper hc _), hs4]
    unfold frameVelocity
    rw [v0, v12, g1, g2]
    obtain ⟨a1, a2⟩ := hang τ hτ
    constructor
    · convert isAngle_pos_mul a1 (one_div_pos.2 hn) using 1 <;> field_simp <;> ring
    · convert isAngle_pos_mul a2 (div_pos two_pos hn) using 1 <;> field_simp
  · have h := (hϑ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at h
  · have h := (hϑ.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
    rwa [h2] at h
  · have h := (hψ.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hψ0] at h
  · have h := (hψ.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
    rw [hψ2] at h
    convert h using 2
    norm_num
  · intro z hz
    have h8 : (8 * z : ℤ) = 3 := by
      have h9 : (8 : ℝ) * z = 3 := by linarith
      exact_mod_cast h9
    omega
  · rw [b1]
    norm_num [cliffN1, cliffRe, cliffIm]
  · rw [b2]
    norm_num [cliffN2, cliffRe, cliffIm]
  · rw [b0]
    norm_num [cliffRe, cliffIm]

end Circles

/-! ### Points and charts of the torus -/

section Charts

/-- A point of the Clifford torus has angle coordinates. -/
theorem exists_cliffordTorus_coords (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hp : cliffordHeight p = 0) :
    ∃ cA sA cB sB : ℝ, cA ^ 2 + sA ^ 2 = 1 ∧ cB ^ 2 + sB ^ 2 = 1 ∧
      (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2] := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  have hsq := Manifold.sum_sq_of_mem_sphere_fin_four p
  rw [cliffordHeight] at hp
  refine ⟨√2 * (p : EuclideanSpace ℝ (Fin 4)) 0, √2 * (p : EuclideanSpace ℝ (Fin 4)) 1,
    √2 * (p : EuclideanSpace ℝ (Fin 4)) 2, √2 * (p : EuclideanSpace ℝ (Fin 4)) 3, ?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, h2]
    linarith
  · rw [mul_pow, mul_pow, h2]
    linarith
  · ext i
    fin_cases i <;> simp [h3]

variable {cA sA cB sB : ℝ} {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- At a point of the torus the first vector of the turned frame is normal to the torus exactly
when the two polynomials `Kuperberg.cliffN1` and `Kuperberg.cliffN2` vanish. -/
theorem isCombingZero_cliffordFrame_torus_iff (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1)
    (hp : (p : EuclideanSpace ℝ (Fin 4)) = !₂[cA / √2, sA / √2, cB / √2, sB / √2]) :
    IsCombingZero (I := 𝓡 3) cliffordFrame cliffordHeight p ↔
      cliffN1 cA sA cB sB = 0 ∧ cliffN2 cA sA cB sB = 0 := by
  obtain ⟨-, g1, g2⟩ := frameGradient_cliffordFrame_torus hA hB hp
  have hn : 0 < 1 + cliffRe cA sA cB sB ^ 2 + cliffIm cA sA cB sB ^ 2 := by positivity
  unfold IsCombingZero
  rw [g1, g2, div_eq_zero_iff, div_eq_zero_iff]
  simp [hn.ne']

/-- The point of a chart over a point of the plane of the first two coordinates. -/
theorem coe_turnedCliffordChart_of_apply_two_eq_zero (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    (turnedCliffordChart hA hB κ v : EuclideanSpace ℝ (Fin 4)) =
      !₂[cliffCos cA sA κ (v 0) / √2, cliffSin cA sA κ (v 0) / √2,
        cliffCos cB sB κ (v 1) / √2, cliffSin cB sB κ (v 1) / √2] :=
  turnedCliffordMap_of_apply_two_eq_zero cA sA cB sB κ hv

/-- The centre of a chart. -/
theorem coe_turnedCliffordChart_zero (hA : cA ^ 2 + sA ^ 2 = 1) (hB : cB ^ 2 + sB ^ 2 = 1)
    (κ : ℝ) :
    (turnedCliffordChart hA hB κ 0 : EuclideanSpace ℝ (Fin 4)) =
      !₂[cA / √2, sA / √2, cB / √2, sB / √2] := by
  rw [coe_turnedCliffordChart_of_apply_two_eq_zero hA hB κ (by simp)]
  simp [cliffCos, cliffSin]

/-- The first coordinates in the turned frame of the two coordinate directions of a chart, at a
point of the plane of the first two coordinates. -/
theorem cliffordFrame_symm_mfderiv_turnedCliffordChart (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) (κ : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    (cliffordFrame (turnedCliffordChart hA hB κ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v
          (EuclideanSpace.single 0 (1 : ℝ))) 0 =
      κ / (1 + cliffRe (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2 +
          cliffIm (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2) *
        (cliffXA (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) / (1 + κ ^ 2 * v 0 ^ 2)) ∧
    (cliffordFrame (turnedCliffordChart hA hB κ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB κ) v
          (EuclideanSpace.single 1 (1 : ℝ))) 0 =
      κ / (1 + cliffRe (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2 +
          cliffIm (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2) *
        (cliffXB (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
            (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) / (1 + κ ^ 2 * v 1 ^ 2)) := by
  have hA' := cliffCos_sq_add_cliffSin_sq hA κ (v 0)
  have hB' := cliffCos_sq_add_cliffSin_sq hB κ (v 1)
  have hp := coe_turnedCliffordChart_of_apply_two_eq_zero hA hB κ hv
  have hn : 0 < 1 + cliffRe (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
      (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2 +
      cliffIm (cliffCos cA sA κ (v 0)) (cliffSin cA sA κ (v 0))
      (cliffCos cB sB κ (v 1)) (cliffSin cB sB κ (v 1)) ^ 2 := by positivity
  have h0 : 0 < 1 + κ ^ 2 * v 0 ^ 2 := by positivity
  have h1 : 0 < 1 + κ ^ 2 * v 1 ^ 2 := by positivity
  constructor
  · rw [(cliffordFrame_symm_torus hA' hB' hp
      (mvfderiv_coe_mfderiv_turnedCliffordChart_single_zero hA hB κ hv)).1]
    field_simp
    ring
  · rw [(cliffordFrame_symm_torus hA' hB' hp
      (mvfderiv_coe_mfderiv_turnedCliffordChart_single_one hA hB κ hv)).1]
    field_simp
    ring

/-- The index of the combing around the unit circle of a chart, from a continuous angle of the
pair of polynomials. -/
theorem hasCombingIndex_turnedCliffordChart (hA : cA ^ 2 + sA ^ 2 = 1)
    (hB : cB ^ 2 + sB ^ 2 = 1) {κ : ℝ} (hκ : 0 < κ) {w : ℤ}
    (h : ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * π) = a s + (w : ℝ)) ∧
      ∀ s : ℝ,
        IsAngle
          (cliffXA (cliffCos cA sA κ (Real.cos s)) (cliffSin cA sA κ (Real.cos s))
              (cliffCos cB sB κ (Real.sin s)) (cliffSin cB sB κ (Real.sin s)) /
            (1 + κ ^ 2 * Real.cos s ^ 2))
          (cliffXB (cliffCos cA sA κ (Real.cos s)) (cliffSin cA sA κ (Real.cos s))
              (cliffCos cB sB κ (Real.sin s)) (cliffSin cB sB κ (Real.sin s)) /
            (1 + κ ^ 2 * Real.sin s ^ 2))
          (a s)) :
    HasCombingIndex (I := 𝓡 3) cliffordFrame (turnedCliffordChart hA hB κ) w := by
  obtain ⟨a, ha, hper, hang⟩ := h
  refine ⟨a, ha, hper, fun s => ?_⟩
  have hv : (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := rfl
  obtain ⟨e0, e1⟩ := cliffordFrame_symm_mfderiv_turnedCliffordChart hA hB κ hv
  rw [e0, e1]
  refine isAngle_pos_mul (hang s) (div_pos hκ ?_)
  positivity

/-- A point of the closed unit disc of the plane of the first two coordinates. -/
theorem sq_add_sq_le_one_of_mem_unitDisc {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ unitDisc) :
    v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
  obtain ⟨h2, h⟩ := hv
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h2] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  have h3 := (Real.sqrt_le_iff.1 h).2
  linarith

/-- The chart centred at the base point of the lower circle shows a zero of index `-1` of the
combing. -/
theorem isBaseChart_clifford_lower :
    IsBaseChart (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight
      (turnedCliffordChart (cA := 1) (sA := 0) (cB := -1) (sB := 0) (by norm_num) (by norm_num)
        (1 / 2)) := by
  refine ⟨isSurfaceChart_turnedCliffordChart _ _ (by norm_num), fun v hv hz => ?_,
    hasCombingIndex_turnedCliffordChart _ _ (by norm_num) exists_cliffordWinding_lower⟩
  rw [isCombingZero_cliffordFrame_torus_iff (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1)] at hz
  obtain ⟨h0, h1⟩ := cliff_zero_lower_chart (sq_add_sq_le_one_of_mem_unitDisc hv) hz.1 hz.2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using hv.1

/-- The chart centred at the base point of the upper circle shows a zero of index `-1` of the
combing. -/
theorem isBaseChart_clifford_upper :
    IsBaseChart (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight
      (turnedCliffordChart (cA := -1) (sA := 0) (cB := 1) (sB := 0) (by norm_num) (by norm_num)
        (1 / 2)) := by
  refine ⟨isSurfaceChart_turnedCliffordChart _ _ (by norm_num), fun v hv hz => ?_,
    hasCombingIndex_turnedCliffordChart _ _ (by norm_num) exists_cliffordWinding_upper⟩
  rw [isCombingZero_cliffordFrame_torus_iff (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (cliffCos_sq_add_cliffSin_sq (by norm_num) _ _)
    (coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1)] at hz
  obtain ⟨h0, h1⟩ := cliff_zero_upper_chart (sq_add_sq_le_one_of_mem_unitDisc hv) hz.1 hz.2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using hv.1

/-- The rational parametrisations of the two angles in the chart centred at
`(0, -1, 0, 1) / √2` with `κ = 2 / 3`. -/
theorem cliff_two_chart_coords (x : ℝ) :
    cliffCos 0 (-1) (2 / 3) x = 12 * x / (9 + 4 * x ^ 2) ∧
      cliffSin 0 (-1) (2 / 3) x = -(9 - 4 * x ^ 2) / (9 + 4 * x ^ 2) ∧
      cliffCos 0 1 (2 / 3) x = -(12 * x) / (9 + 4 * x ^ 2) ∧
      cliffSin 0 1 (2 / 3) x = (9 - 4 * x ^ 2) / (9 + 4 * x ^ 2) := by
  have h1 : (9 + 4 * x ^ 2) ≠ 0 := by positivity
  have h2 : (1 + (2 / 3 : ℝ) ^ 2 * x ^ 2) ≠ 0 := by positivity
  unfold cliffCos cliffSin
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

/-- In the plane of the chart centred at `(0, -1, 0, 1) / √2` the first frame coordinates of the
two coordinate directions are positive multiples of two polynomials: with `P = 9 + 4x²`,
`Q = 9 + 4y²`, `R = (x + y) (99 + 4xy)`, `J = 30 (x² - y²)` and `N = P²Q² - R² - J²`, of
`(N + 2JPQ) Q` and `(-N + 2JPQ) P`. -/
theorem exists_pos_cliffordFrame_symm_two_chart (x y : ℝ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v = !₂[x, y, 0]) (hA : (0 : ℝ) ^ 2 + (-1) ^ 2 = 1) (hB : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    ∃ k : ℝ, 0 < k ∧
      (cliffordFrame (turnedCliffordChart hA hB (2 / 3) v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB (2 / 3)) v
          (EuclideanSpace.single 0 (1 : ℝ))) 0 =
        k * (((9 + 4 * x ^ 2) ^ 2 * (9 + 4 * y ^ 2) ^ 2 - ((x + y) * (99 + 4 * x * y)) ^ 2 -
          (30 * (x ^ 2 - y ^ 2)) ^ 2 +
          60 * (x ^ 2 - y ^ 2) * ((9 + 4 * x ^ 2) * (9 + 4 * y ^ 2))) * (9 + 4 * y ^ 2)) ∧
      (cliffordFrame (turnedCliffordChart hA hB (2 / 3) v)).symm
        (mfderiv (𝓡 3) (𝓡 3) (turnedCliffordChart hA hB (2 / 3)) v
          (EuclideanSpace.single 1 (1 : ℝ))) 0 =
        k * ((-((9 + 4 * x ^ 2) ^ 2 * (9 + 4 * y ^ 2) ^ 2 - ((x + y) * (99 + 4 * x * y)) ^ 2 -
          (30 * (x ^ 2 - y ^ 2)) ^ 2) +
          60 * (x ^ 2 - y ^ 2) * ((9 + 4 * x ^ 2) * (9 + 4 * y ^ 2))) * (9 + 4 * x ^ 2)) := by
  subst hv
  obtain ⟨e0, e1⟩ := cliffordFrame_symm_mfderiv_turnedCliffordChart hA hB (2 / 3)
    (v := !₂[x, y, 0]) rfl
  rw [e0, e1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨cA, sA, -, -⟩ := cliff_two_chart_coords x
  obtain ⟨-, -, cB, sB⟩ := cliff_two_chart_coords y
  rw [cA, sA, cB, sB]
  set n := 1 + cliffRe (12 * x / (9 + 4 * x ^ 2)) (-(9 - 4 * x ^ 2) / (9 + 4 * x ^ 2))
      (-(12 * y) / (9 + 4 * y ^ 2)) ((9 - 4 * y ^ 2) / (9 + 4 * y ^ 2)) ^ 2 +
    cliffIm (12 * x / (9 + 4 * x ^ 2)) (-(9 - 4 * x ^ 2) / (9 + 4 * x ^ 2))
      (-(12 * y) / (9 + 4 * y ^ 2)) ((9 - 4 * y ^ 2) / (9 + 4 * y ^ 2)) ^ 2 with hn
  have hn0 : 0 < n := by positivity
  have hP : (0 : ℝ) < 9 + 4 * x ^ 2 := by positivity
  have hQ : (0 : ℝ) < 9 + 4 * y ^ 2 := by positivity
  refine ⟨2 / 3 / n * (9 / ((9 + 4 * x ^ 2) ^ 3 * (9 + 4 * y ^ 2) ^ 3)), by positivity, ?_, ?_⟩
  · have h : (1 + (2 / 3 : ℝ) ^ 2 * x ^ 2) ≠ 0 := by positivity
    rw [mul_assoc]
    congr 1
    unfold cliffXA cliffRe cliffIm
    field_simp
    ring
  · have h : (1 + (2 / 3 : ℝ) ^ 2 * y ^ 2) ≠ 0 := by positivity
    rw [mul_assoc]
    congr 1
    unfold cliffXB cliffRe cliffIm
    field_simp
    ring

/-- In the closed unit disc of the chart centred at `(0, -1, 0, 1) / √2` the zeros of the combing
are the points `± (1/2, 1/2, 0)`. -/
theorem isCombingZero_two_chart_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ unitDisc)
    (hA : (0 : ℝ) ^ 2 + (-1) ^ 2 = 1) (hB : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    IsCombingZero (I := 𝓡 3) cliffordFrame cliffordHeight (turnedCliffordChart hA hB (2 / 3) v) ↔
      v = !₂[1 / 2, 1 / 2, 0] ∨ v = !₂[-1 / 2, -1 / 2, 0] := by
  rw [isCombingZero_cliffordFrame_torus_iff (cliffCos_sq_add_cliffSin_sq hA _ _)
    (cliffCos_sq_add_cliffSin_sq hB _ _)
    (coe_turnedCliffordChart_of_apply_two_eq_zero hA hB _ hv.1)]
  constructor
  · intro hz
    have hsq := sq_add_sq_le_one_of_mem_unitDisc hv
    obtain ⟨cA, sA, -, -⟩ := cliff_two_chart_coords (v 0)
    obtain ⟨-, -, cB, sB⟩ := cliff_two_chart_coords (v 1)
    have hP : (9 + 4 * v 0 ^ 2) ≠ 0 := by positivity
    have hQ : (9 + 4 * v 1 ^ 2) ≠ 0 := by positivity
    rcases cliff_zero_cases (cliffCos_sq_add_cliffSin_sq hA _ _)
      (cliffCos_sq_add_cliffSin_sq hB _ _) hz.1 hz.2 with
      ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [sA, div_eq_iff hP] at h2
      nlinarith [sq_nonneg (v 1)]
    · rw [sA, div_eq_iff hP] at h2
      nlinarith [sq_nonneg (v 1)]
    · rw [cA, div_eq_iff hP] at h1
      rw [sA, div_eq_iff hP] at h2
      rw [cB, div_eq_iff hQ] at h3
      rw [sB, div_eq_iff hQ] at h4
      left
      ext i
      fin_cases i <;> simp [hv.1] <;> linarith
    · rw [cA, div_eq_iff hP] at h1
      rw [sA, div_eq_iff hP] at h2
      rw [cB, div_eq_iff hQ] at h3
      rw [sB, div_eq_iff hQ] at h4
      right
      ext i
      fin_cases i <;> simp [hv.1] <;> linarith
  · rintro (rfl | rfl) <;>
      simp [cliffN1, cliffN2, cliffRe, cliffIm, cliffCos, cliffSin] <;> norm_num

/-- At the points `± (1/2, 1/2, 0)` of the chart centred at `(0, -1, 0, 1) / √2` the combing has
zeros of index `1`: the derivative of the projection there has positive determinant. -/
theorem exists_isZeroChart_clifford {e : ℝ} (he : e = 1 / 2 ∨ e = -1 / 2)
    (hA : (0 : ℝ) ^ 2 + (-1) ^ 2 = 1) (hB : (0 : ℝ) ^ 2 + 1 ^ 2 = 1) :
    ∃ χ, IsZeroChart (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight χ 1 ∧
      χ 0 = turnedCliffordChart hA hB (2 / 3) !₂[e, e, 0] := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ => e + p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    hasFDerivAt_fst.const_add e
  have hy : HasFDerivAt (fun p : ℝ × ℝ => e + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd.const_add e
  have hP := ((hx.pow 2).const_mul 4).const_add 9
  have hQ := ((hy.pow 2).const_mul 4).const_add 9
  have hR := (hx.fun_add hy).fun_mul (((hx.const_mul 4).fun_mul hy).const_add 99)
  have hJ := (hx.pow 2).fun_sub (hy.pow 2)
  have hN := (((hP.pow 2).fun_mul (hQ.pow 2)).fun_sub (hR.pow 2)).fun_sub
    ((hJ.const_mul 30).pow 2)
  have hT := (hJ.const_mul 60).fun_mul (hP.fun_mul hQ)
  refine exists_isZeroChart_one (isSurfaceChart_turnedCliffordChart hA hB (by norm_num))
    (c := !₂[e, e, 0]) rfl
    (G := fun p => ((((9 + 4 * (e + p.1) ^ 2) ^ 2 * (9 + 4 * (e + p.2) ^ 2) ^ 2 -
        (((e + p.1) + (e + p.2)) * (99 + 4 * (e + p.1) * (e + p.2))) ^ 2 -
        (30 * ((e + p.1) ^ 2 - (e + p.2) ^ 2)) ^ 2 +
        60 * ((e + p.1) ^ 2 - (e + p.2) ^ 2) *
          ((9 + 4 * (e + p.1) ^ 2) * (9 + 4 * (e + p.2) ^ 2))) * (9 + 4 * (e + p.2) ^ 2)),
      (-((9 + 4 * (e + p.1) ^ 2) ^ 2 * (9 + 4 * (e + p.2) ^ 2) ^ 2 -
        (((e + p.1) + (e + p.2)) * (99 + 4 * (e + p.1) * (e + p.2))) ^ 2 -
        (30 * ((e + p.1) ^ 2 - (e + p.2) ^ 2)) ^ 2) +
        60 * ((e + p.1) ^ 2 - (e + p.2) ^ 2) *
          ((9 + 4 * (e + p.1) ^ 2) * (9 + 4 * (e + p.2) ^ 2))) * (9 + 4 * (e + p.1) ^ 2)))
    (by fun_prop) ?_ (((hN.fun_add hT).fun_mul hQ).prodMk ((hN.neg.fun_add hT).fun_mul hP)) ?_
    (fun x y => ?_) ?_
  · rcases he with rfl | rfl <;> norm_num
  · rcases he with rfl | rfl <;> simp <;> norm_num
  · exact exists_pos_cliffordFrame_symm_two_chart (e + x) (e + y)
      (by ext i; fin_cases i <;> simp) hA hB
  · rw [Metric.eventually_nhds_iff]
    refine ⟨1 / 8, by norm_num, fun v hv hv2 hz => ?_⟩
    have h0 := (PiLp.norm_apply_le (v - !₂[e, e, 0]) 0).trans_lt (by rwa [← dist_eq_norm])
    have h1 := (PiLp.norm_apply_le (v - !₂[e, e, 0]) 1).trans_lt (by rwa [← dist_eq_norm])
    simp [abs_lt] at h0 h1
    have hv' : v ∈ unitDisc := by
      refine ⟨hv2, ?_⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hv2]
      refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      simp only [Real.norm_eq_abs, sq_abs]
      rcases he with rfl | rfl <;> nlinarith
    rcases (isCombingZero_two_chart_iff hv' hA hB).1 hz with rfl | rfl <;>
      rcases he with rfl | rfl <;> first | rfl | (norm_num at h0)

/-- The disc of the chart centred at `(0, -1, 0, 1) / √2` holds a pair of zeros of index `1` of
opposite types: at `(-1/2, -1/2, 0)` the first frame vector points to the side of the positive
height, at `(1/2, 1/2, 0)` to the other side. -/
theorem isOppositePair_clifford :
    IsOppositePair (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight
      (turnedCliffordChart (cA := 0) (sA := -1) (cB := 0) (sB := 1) (by norm_num) (by norm_num)
        (2 / 3)) := by
  have hA : (0 : ℝ) ^ 2 + (-1) ^ 2 = 1 := by norm_num
  have hB : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  obtain ⟨χu, hu, hu0⟩ := exists_isZeroChart_clifford (Or.inr rfl) hA hB
  obtain ⟨χl, hl, hl0⟩ := exists_isZeroChart_clifford (Or.inl rfl) hA hB
  have hpt : ∀ e : ℝ, e ^ 2 = 1 / 4 →
      (!₂[e, e, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := fun e he => by
    refine ⟨rfl, ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    simp [he]
    norm_num
  refine ⟨χu, χl, hu, hl, ?_, ?_, ?_⟩
  · rw [hu0, (frameGradient_cliffordFrame_torus (cliffCos_sq_add_cliffSin_sq hA _ _)
      (cliffCos_sq_add_cliffSin_sq hB _ _)
      (coe_turnedCliffordChart_of_apply_two_eq_zero hA hB _ rfl)).1]
    simp [cliffRe, cliffIm, cliffCos, cliffSin]
    norm_num
  · rw [hl0, (frameGradient_cliffordFrame_torus (cliffCos_sq_add_cliffSin_sq hA _ _)
      (cliffCos_sq_add_cliffSin_sq hB _ _)
      (coe_turnedCliffordChart_of_apply_two_eq_zero hA hB _ rfl)).1]
    simp [cliffRe, cliffIm, cliffCos, cliffSin]
    norm_num
  · rw [hu0, hl0]
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      rcases (isCombingZero_two_chart_iff hv hA hB).1 hz with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩,
          (isCombingZero_two_chart_iff (hpt _ (by norm_num)) hA hB).2 (Or.inr rfl)⟩
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩,
          (isCombingZero_two_chart_iff (hpt _ (by norm_num)) hA hB).2 (Or.inl rfl)⟩

/-- The chart centred at `(0, -1, 0, 1) / √2` shows the singularity of index `2` of the combing
of the diagram. -/
theorem isIndexTwoChart_clifford :
    IsIndexTwoChart (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight
      (turnedCliffordChart (cA := 0) (sA := -1) (cB := 0) (sB := 1) (by norm_num) (by norm_num)
        (2 / 3)) :=
  isIndexTwoChart_of_hasCombingIndex isFraming_cliffordFrame
    (isSurfaceChart_turnedCliffordChart _ _ (by norm_num))
    (hasCombingIndex_turnedCliffordChart _ _ (by norm_num) exists_cliffordWinding_two)
    isOppositePair_clifford

end Charts

/-! ### The framed diagram -/

/-- Scalar products of coordinate columns in the turned frame at one point, named twice. -/
theorem inner_cliffordFrame_symm_of_eq {p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hpq : p = q) (w : TangentSpace (𝓡 3) p) (w' : TangentSpace (𝓡 3) q) :
    inner ℝ ((cliffordFrame p).symm w) ((cliffordFrame q).symm w') =
      inner ℝ (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w)
        (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) q
          w') := by
  subst hpq
  exact inner_cliffordFrame_symm p w w'

/-- The standard Heegaard diagram of genus one of the 3-sphere, with the lower circle
`u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u) / √2` on the Clifford torus, framed by the
turned quaternion frame: the lower circle has the total rotation `1 / 2`, the upper circle has
the total rotation `1 / 2`, and the one crossing has `n = -1` and `t = 0`.
The combing has four zeros on the torus: the base points of the two circles, of index `-1`, and
two more in a disc off the circles, around which it has index `2`. -/
theorem isFramedHeegaardCode_clifford
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {X : Type*} [Unique X] :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (fun _ => (1 / 2, [(default : X)])) (fun _ => (1 / 2, [(default : X)])) (fun _ => -1)
      (fun _ => 0) := by
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2,
      (Circle.exp π : ℂ).re / √2, (Circle.exp π : ℂ).im / √2] := fun i u => by
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[(Circle.exp π : ℂ).re / √2,
      (Circle.exp π : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hπ := Real.pi_pos
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  obtain ⟨ϑl, ψl, hϑl, hψl, hangl, hl0, hlπ, hl2, hψl0, hψlπ, hψl2⟩ := exists_cliffordLowerAngles
  obtain ⟨ϑu, ψu, hϑu, hψu, hangu, hu0, huπ, hu2, hψu0, hψuπ, hψu2⟩ := exists_cliffordUpperAngles
  -- the crossing point
  have hcross : β 0 (Circle.exp π) = α 0 (Circle.exp π) := by
    apply Subtype.ext
    rw [hα, hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  refine ⟨isFraming_cliffordFrame,
    Manifold3.isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα' hβ',
    cliffordHeight, contMDiff_cliffordHeight, ?_, ?_, fun p hp => ?_,
    fun _ => ϑl, fun _ => ψl, fun _ => ϑu, fun _ => ψu, fun _ => -1 / 8, fun _ => 3 / 8,
    fun i => ⟨isCircleRotation_cliffordLower (hα i) hϑl hψl hangl hl0 hl2 hψl0 hψl2,
      ⟨0, by norm_num⟩, _, isBaseChart_clifford_lower, ?_⟩,
    fun j => ⟨isCircleRotation_cliffordUpper (hβ j) hϑu hψu hangu hu0 hu2 hψu0 hψu2,
      ⟨0, by norm_num⟩, _, isBaseChart_clifford_upper, ?_⟩,
    ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => π, fun _ => π, fun _ => ⟨?_, ?_, ?_, ?_⟩,
      fun _ _ _ => Subsingleton.elim _ _, fun i₀ j₀ u v huv => ⟨default, ?_⟩,
      fun i₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩,
      fun j₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩⟩,
    _, isIndexTwoChart_clifford, fun v hv i z => ⟨fun he => ?_, fun he => ?_⟩,
    fun p hp hz => ?_⟩
  · -- the lower handlebody
    ext p
    simp only [mem_ofPred_eq, cliffordHeight]
    constructor <;> intro h <;> linarith
  · -- the upper handlebody
    ext p
    simp only [mem_ofPred_eq, cliffordHeight]
    constructor <;> intro h <;> linarith
  · -- regularity
    by_contra hcon
    have hcon' : ∀ i : Fin 3,
        frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p i = 0 :=
      fun i => by_contra fun hi => hcon ⟨i, hi⟩
    have hsum := sum_frameGradient_cliffordFrame_sq p hp
    simp [hcon'] at hsum
  · -- the base point of the lower circle
    apply Subtype.ext
    rw [coe_turnedCliffordChart_zero, hα, Circle.coe_one, Complex.one_re, Complex.one_im,
      zero_div]
  · -- the base point of the upper circle
    apply Subtype.ext
    rw [coe_turnedCliffordChart_zero, hβ, Circle.coe_one, Complex.one_re, Complex.one_im,
      zero_div]
  · -- the crossing is a point of both circles
    exact ⟨α 0 (Circle.exp π), ⟨⟨hπ, by linarith⟩, rfl⟩, ⟨hπ, by linarith⟩, hcross⟩
  · -- the circles cross
    exact Manifold3.isHeegaardCrossing_clifford_of_im_eq_zero _ _ Manifold3.circle_exp_pi_im
      Manifold3.circle_exp_pi_im (hα' 0) (hβ' 0)
  · -- perpendicular
    unfold frameVelocity
    rw [inner_cliffordFrame_symm_of_eq hcross.symm, mvfderiv_coe_cliffordLower_exp (hα 0),
      mvfderiv_coe_cliffordUpper_exp (hβ 0)]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
  · -- the integers of the crossing
    beta_reduce
    refine ⟨?_, fun z hz => ?_, ?_⟩
    · rw [hlπ, huπ]
      norm_num
    · rw [hψlπ] at hz
      have h8 : (2 * z : ℤ) = -1 := by
        have h9 : (2 : ℝ) * z = -1 := by linarith
        exact_mod_cast h9
      omega
    · rw [hψlπ, hψuπ]
      have e1 : ⌊-(-1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e2 : ⌊-(-1 / 8 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e3 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      have e4 : ⌊-(3 / 8 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      rw [e1, e2, e3, e4]
      norm_num
  · -- every common point is the crossing
    have huv' := (Manifold3.clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
      (hα' i₀) (hβ' j₀) u v).1 huv
    rw [huv'.1, Subsingleton.elim i₀ 0]
  · simp [Subsingleton.elim i₀ 0, Subsingleton.elim x default]
  · simp [Subsingleton.elim j₀ 0, Subsingleton.elim x default]
  · -- the disc is off the lower circle
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 2) he
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) he
    simp only [coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1, hα] at h1 h2
    have h1' : cliffCos 0 1 (2 / 3) (v 1) = -1 := by
      have := h1
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have h2' : cliffSin 0 1 (2 / 3) (v 1) = 0 := by
      have := h2
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have hv1 : v 1 ^ 2 ≤ 1 := by
      nlinarith [sq_add_sq_le_one_of_mem_unitDisc hv, sq_nonneg (v 0)]
    exact (cliff_two_chart_off_circles hv1).1 ⟨h1', h2'⟩
  · -- the disc is off the upper circle
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 0) he
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 1) he
    simp only [coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1, hβ] at h1 h2
    have h1' : cliffCos 0 (-1) (2 / 3) (v 0) = -1 := by
      have := h1
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have h2' : cliffSin 0 (-1) (2 / 3) (v 0) = 0 := by
      have := h2
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have hv0 : v 0 ^ 2 ≤ 1 := by
      nlinarith [sq_add_sq_le_one_of_mem_unitDisc hv, sq_nonneg (v 1)]
    exact (cliff_two_chart_off_circles hv0).2 ⟨h1', h2'⟩
  · -- the zeros of the combing
    obtain ⟨cA, sA, cB, sB, hA, hB, hpc⟩ := exists_cliffordTorus_coords p hp
    rw [isCombingZero_cliffordFrame_torus_iff hA hB hpc] at hz
    have hdisc : ∀ a : ℝ, a ^ 2 = 1 / 4 →
        (!₂[a, a, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := by
      intro a ha
      refine ⟨rfl, ?_⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      simp only [Matrix.cons_val]
      linarith
    obtain ⟨z1, z2⟩ := cliff_zero_two_chart
    rcases cliff_zero_cases hA hB hz.1 hz.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine Or.inl ⟨0, Subtype.ext ?_⟩
      rw [hpc, hα, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inl ⟨0, Subtype.ext ?_⟩)
      rw [hpc, hβ, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inr ⟨!₂[1 / 2, 1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z1.1, z1.2.1, z1.2.2.1, z1.2.2.2]
    · refine Or.inr (Or.inr ⟨!₂[-1 / 2, -1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z2.1, z2.2.1, z2.2.2.1, z2.2.2.2]

end Kuperberg
