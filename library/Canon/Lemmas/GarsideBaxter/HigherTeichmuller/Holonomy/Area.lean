/-
A hyperbolic surface of finite area fills both sides of every geodesic.
-/
import Canon.Lemmas.Teichmuller.KleinFace
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Lemmas.Teichmuller.Penner.MetricClass

/-!
# The two sides of a geodesic

On a hyperbolic surface of finite area the translates of a geodesic reach both of its sides.
Otherwise one side of the geodesic is moved off itself by all deck transformations but those along
the geodesic, so that a strip of infinite area is embedded in the surface.

## Main statement

* `GarsideBaxter.HigherTeichmuller.exists_mem_mul_pos`
-/

open Set Topology Teichmuller Matrix MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- The side of a geodesic, by the matrix that carries the geodesic to the imaginary axis. -/
theorem re_smul_nonpos_iff (g : SL(2, ℝ)) (z : ℍ) : (g • z).re ≤ 0 ↔
    g 0 0 * g 1 0 * Complex.normSq (z : ℂ) + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * (z : ℂ).re +
      g 0 1 * g 1 1 ≤ 0 := by
  have hpos := Complex.normSq_pos.2 (sl2_denom_ne_zero g z)
  rw [sl2_denom_normSq] at hpos
  rw [← sl2_smul_re_mul]
  exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h hpos.le,
    fun h => nonpos_of_mul_nonpos_left h hpos⟩

/-- A Möbius map that carries both ends of the imaginary axis to the left and turns the axis around
carries the right side to the left. -/
theorem re_smul_nonpos {g : SL(2, ℝ)} (h1 : g 0 0 * g 1 0 ≤ 0) (h2 : g 0 1 * g 1 1 ≤ 0)
    (h : g 0 0 * g 1 1 + g 0 1 * g 1 0 ≤ 0) {z : ℍ} (hz : 0 < z.re) : (g • z).re ≤ 0 := by
  have := mul_nonpos_of_nonpos_of_nonneg h1 (Complex.normSq_nonneg (z : ℂ))
  have := mul_nonpos_of_nonpos_of_nonneg h hz.le
  exact (re_smul_nonpos_iff g z).2 (by
    simp only [UpperHalfPlane.coe_re]
    linarith)

/-- The elements of a group that carries no end of a geodesic to the right are diagonal in the frame
of the geodesic or turn the geodesic around. -/
theorem diagonal_or_nonpos {Δ : Subgroup SL(2, ℝ)} {P : SL(2, ℝ)}
    (h : ∀ g ∈ Δ, (P⁻¹ * g * P) 0 0 * (P⁻¹ * g * P) 1 0 ≤ 0 ∧
      (P⁻¹ * g * P) 0 1 * (P⁻¹ * g * P) 1 1 ≤ 0) {g : SL(2, ℝ)} (hg : g ∈ Δ) :
    ((P⁻¹ * g * P) 0 1 = 0 ∧ (P⁻¹ * g * P) 1 0 = 0) ∨
      (P⁻¹ * g * P) 0 0 * (P⁻¹ * g * P) 1 1 + (P⁻¹ * g * P) 0 1 * (P⁻¹ * g * P) 1 0 ≤ 0 := by
  obtain ⟨h1, h2⟩ := h g hg
  have h' := h _ (inv_mem hg)
  rw [show P⁻¹ * g⁻¹ * P = (P⁻¹ * g * P)⁻¹ by group] at h'
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one] at h'
  generalize P⁻¹ * g * P = g at *
  have hdet := sl2_det g
  refine or_iff_not_imp_right.2 fun h => ?_
  have h5 : 0 < g 0 0 * g 1 1 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2, not_le.1 h]
  refine ⟨?_, ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 h'.2) h2
    have h6 : g 0 1 ^ 2 * (g 0 0 * g 1 1) ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_left h6 h5) (sq_nonneg _))
  · have := mul_nonpos_of_nonpos_of_nonneg h1 (neg_nonneg.2 h'.1)
    have h6 : g 1 0 ^ 2 * (g 0 0 * g 1 1) ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_left h6 h5) (sq_nonneg _))

/-- **A surface of finite area fills both sides of a geodesic.**  In every frame some deck
transformation carries an end of the imaginary axis to a point on the right. -/
theorem exists_mem_mul_pos {X : Type*} [TopologicalSpace X] {p : ℍ → X} {Δ : Subgroup SL(2, ℝ)}
    (hu : IsUniformization Δ p) (hp : IsFiniteAreaUniformization p) (P : SL(2, ℝ)) :
    ∃ g ∈ Δ, 0 < (P⁻¹ * g * P) 0 0 * (P⁻¹ * g * P) 1 0 ∨
      0 < (P⁻¹ * g * P) 0 1 * (P⁻¹ * g * P) 1 1 := by
  by_contra! hno
  obtain ⟨U, hU, hPU, hinj⟩ := hu.2.2.1.isLocallyInjective (P • UpperHalfPlane.I)
  have hc : Continuous fun s => P • dil s • UpperHalfPlane.I :=
    (continuous_const_smul P).comp (continuous_dil.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa [dil_zero] using hPU)
  obtain ⟨D, hD, hDp, hDfin⟩ := hp.exists_measurableSet
  have hA := (measurableSet_rectangle 1 (Real.exp ε) 1).preimage
    (measurable_const_smul (α := ℍ) P⁻¹)
  refine (hu.volume_le hD hDp hA fun z hz w hw e => ?_).not_gt ?_
  · obtain ⟨g, hg, rfl⟩ := (hu.2.2.2 z w).1 e
    set M := P⁻¹ * g * P
    have hM : ∀ u : ℍ, P • M • u = g • P • u := fun u => by
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp only [M]
      group
    obtain ⟨u, rfl⟩ : ∃ u, P • u = z := ⟨P⁻¹ • z, smul_inv_smul P z⟩
    simp only [mem_preimage, ← hM, inv_smul_smul] at hz hw
    have hu0 : 0 < u.re := zero_lt_one.trans hz.1.1
    obtain ⟨h01, h10⟩ := (diagonal_or_nonpos hno hg).resolve_right fun h =>
      (re_smul_nonpos (hno g hg).1 (hno g hg).2 h hu0).not_gt (zero_lt_one.trans hw.1.1)
    have hre : (M • u).re = M 0 0 ^ 2 * u.re := by
      have h := congrArg Complex.re (smul_coe_of_lower_left_eq_zero h10 u)
      rwa [h01, mul_zero, Complex.ofReal_zero, add_zero, Complex.re_ofReal_mul] at h
    have hw1 : M 0 0 ^ 2 * u.re ∈ Ioo 1 (Real.exp ε) := hre ▸ hw.1
    have hμ : 0 < M 0 0 ^ 2 := pos_of_mul_pos_left (zero_lt_one.trans hw1.1) hu0.le
    set s := Real.log (M 0 0 ^ 2) / 2
    have hs : Real.exp (2 * s) = M 0 0 ^ 2 := by
      rw [show 2 * s = Real.log (M 0 0 ^ 2) by simp only [s]; ring, Real.exp_log hμ]
    have hdil : ∀ v : ℍ, M • v = dil s • v := fun v => UpperHalfPlane.ext <| by
      rw [smul_coe_of_lower_left_eq_zero h10, dil_smul_coe, hs, h01, mul_zero, Complex.ofReal_zero,
        add_zero]
    have hsε : |2 * s| < ε := by
      rw [← hs] at hw1
      refine abs_lt.2 ⟨?_, ?_⟩
      · have h1 := hw1.1.trans (mul_lt_mul_of_pos_left hz.1.2 (Real.exp_pos (2 * s)))
        rw [← Real.exp_add, Real.one_lt_exp_iff] at h1
        linarith
      · refine Real.exp_lt_exp.1 (lt_of_le_of_lt ?_ hw1.2)
        exact le_mul_of_one_le_right (Real.exp_pos _).le hz.1.1.le
    have hsU : P • dil s • UpperHalfPlane.I ∈ U := hball <| by
      rw [abs_mul, abs_two] at hsε
      rw [Metric.mem_ball, Real.dist_0_eq_abs]
      linarith [abs_nonneg s]
    have h1 : P • dil s • UpperHalfPlane.I = P • UpperHalfPlane.I :=
      hinj hsU hPU (by rw [← hdil, hM, hu.apply_smul hg])
    have h2 := congrArg UpperHalfPlane.im (smul_left_cancel P h1)
    rw [dil_smul_im, UpperHalfPlane.I_im, mul_one, Real.exp_eq_one_iff] at h2
    rw [← hM, hdil, show s = 0 by linarith, dil_zero, one_smul]
  · rw [measure_preimage_smul, volume_rectangle_eq_top (Real.one_lt_exp_iff.2 hε) one_pos]
    exact hDfin

end GarsideBaxter.HigherTeichmuller
