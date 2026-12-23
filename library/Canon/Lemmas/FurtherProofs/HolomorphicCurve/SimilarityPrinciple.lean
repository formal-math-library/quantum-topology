/-
The similarity principle for vector valued maps and a variable complex structure.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Prolongation
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.IsolatedZeros

/-!
# The similarity principle

A map `h` of an open subset of the plane into a finite dimensional space with complex structures
`J z` that satisfies `‖∂h/∂x + J ∂h/∂y‖ ≤ C ‖h‖` vanishes near a point or has no zeros near it
except possibly the point itself.

## Main results

* `HolomorphicCurve.eventually_eq_zero_or_ne`: the principle.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The similarity principle.** -/
theorem eventually_eq_zero_or_ne {J : ℂ → E →L[ℝ] E} {h : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 1 J U) (hJ2 : ∀ z ∈ U, ∀ v, J z (J z v) = -v) (hh : ContDiffOn ℝ 1 h U)
    {C : ℝ} (hle : ∀ z ∈ U, ‖fderiv ℝ h z 1 + J z (fderiv ℝ h z Complex.I)‖ ≤ C * ‖h z‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    (∀ᶠ z in 𝓝 z₀, h z = 0) ∨ ∀ᶠ z in 𝓝[≠] z₀, h z ≠ 0 := by
  refine or_iff_not_imp_right.2 fun hz => ?_
  rw [← Filter.Frequently] at hz
  obtain ⟨m, L, hL⟩ := FloerAnalysis.GLUA.exists_complexFrame (J z₀) (hJ2 z₀ hz₀)
  set P : ℂ → E →L[ℝ] E := fun z => (2⁻¹ : ℝ) • (1 - (J z₀).comp (J z)) with hPdef
  have hP : ContDiffOn ℝ 1 P U :=
    (contDiffOn_const.sub (contDiffOn_const.clm_comp hJ)).const_smul _
  have hP0 : P z₀ = 1 := by
    ext x
    simp [hPdef, hJ2 z₀ hz₀]
    module
  have hPJ : ∀ z ∈ U, ∀ y, P z (J z y) = J z₀ (P z y) := fun z hz y => by
    simp [hPdef, hJ2 z₀ hz₀, hJ2 z hz, map_sub, map_smul]
    module
  have hUz := hU.mem_nhds hz₀
  have hPc : ContinuousAt P z₀ := hP.continuousOn.continuousAt hUz
  have hP'c : ContinuousAt (fderiv ℝ P) z₀ :=
    (hP.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUz
  set k : ℂ → Fin m → ℂ := fun z => L (P z (h z)) with hk
  have hk1 : ∀ᶠ z in 𝓝 z₀, ‖h z‖ ≤ 2 * ‖(L.symm : (Fin m → ℂ) →L[ℝ] E)‖ * ‖k z‖ := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖P z - 1‖ < 1 / 2 := by
      have : ContinuousAt (fun z => ‖P z - 1‖) z₀ := (hPc.sub continuousAt_const).norm
      exact this.eventually_lt continuousAt_const (by simp [hP0])
    filter_upwards [h1] with z hz1
    have h2 : ‖h z‖ ≤ ‖P z (h z)‖ + ‖(P z - 1) (h z)‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      simp
    have h3 : ‖(P z - 1) (h z)‖ ≤ 1 / 2 * ‖h z‖ := ContinuousLinearMap.le_of_opNorm_le _ hz1.le _
    have h4 : ‖P z (h z)‖ ≤ ‖(L.symm : (Fin m → ℂ) →L[ℝ] E)‖ * ‖k z‖ := by
      have := (L.symm : (Fin m → ℂ) →L[ℝ] E).le_opNorm (k z)
      simpa [hk] using this
    linarith
  have hkd : ∀ z ∈ U, dbar k z = L (fderiv ℝ P z 1 (h z)) + Complex.I • L (fderiv ℝ P z Complex.I
      (h z)) + L (P z (fderiv ℝ h z 1 + J z (fderiv ℝ h z Complex.I))) := fun z hz => by
    have h1 := (hP.differentiableOn one_ne_zero).hasFDerivAt (hU.mem_nhds hz)
    have h2 := (hh.differentiableOn one_ne_zero).hasFDerivAt (hU.mem_nhds hz)
    have h3 : HasFDerivAt k _ z := L.hasFDerivAt.comp z (h1.clm_apply h2)
    rw [dbar, h3.fderiv, map_add (P z), hPJ z hz, map_add L, hL]
    simp
    abel
  have hkC : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 1 k z := by
    filter_upwards [hUz] with z hz
    exact L.contDiff.contDiffAt.comp z
      ((hP.contDiffAt (hU.mem_nhds hz)).clm_apply (hh.contDiffAt (hU.mem_nhds hz)))
  set ℓ := ‖(L : E →L[ℝ] Fin m → ℂ)‖ with hℓ
  have hLn : ∀ y, ‖L y‖ ≤ ℓ * ‖y‖ := (L : E →L[ℝ] Fin m → ℂ).le_opNorm
  set D := ‖fderiv ℝ P z₀‖ + 1 with hD
  have hkb : ∀ᶠ z in 𝓝 z₀, ‖dbar k z‖ ≤ ℓ * (2 * D + 2 * |C|) * ‖h z‖ := by
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ P z‖ < D :=
      ((continuous_norm (E := ℂ →L[ℝ] E →L[ℝ] E)).continuousAt.comp hP'c).eventually_lt
        continuousAt_const (lt_add_one _)
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖P z‖ < 2 :=
      hPc.norm.eventually_lt continuousAt_const (by
        rw [hP0]
        exact ContinuousLinearMap.norm_id_le.trans_lt one_lt_two)
    filter_upwards [hUz, h1, h2] with z hz hz1 hz2
    have h3 : ∀ v : ℂ, ‖v‖ = 1 → ‖L (fderiv ℝ P z v (h z))‖ ≤ ℓ * (D * ‖h z‖) := fun v hv => by
      refine (hLn _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
      exact ((fderiv ℝ P z).le_opNorm v).trans (by rw [hv, mul_one]; exact hz1.le)
    have h4 : ‖L (P z (fderiv ℝ h z 1 + J z (fderiv ℝ h z Complex.I)))‖ ≤
        ℓ * (2 * (|C| * ‖h z‖)) := by
      refine (hLn _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (ContinuousLinearMap.le_of_opNorm_le _ hz2.le _).trans ?_
      gcongr
      exact (hle z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [hkd z hz]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith [h3 1 norm_one, h3 _ Complex.norm_I]
  have hkz : ∀ᶠ z in 𝓝 z₀, k z = 0 := by
    refine eventually_eq_zero_of_frequently hkC
      (C := ℓ * (2 * D + 2 * |C|) * (2 * ‖(L.symm : (Fin m → ℂ) →L[ℝ] E)‖)) ?_ ?_
    · filter_upwards [hkb, hk1] with z hz1 hz2
      rw [mul_assoc (ℓ * (2 * D + 2 * |C|))]
      exact hz1.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))
    · exact hz.mono fun z hz1 => by simp [hk, hz1]
  filter_upwards [hkz, hk1] with z hz1 hz2
  simpa [hz1] using hz2

end HolomorphicCurve
