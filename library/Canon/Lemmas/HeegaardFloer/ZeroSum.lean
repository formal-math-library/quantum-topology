/-
The zeros of a function on the plane that turns once far out.
-/
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Zeros of functions that turn once

Let a function on the complex plane have an invertible derivative at each of its zeros, and let it
be nearly a multiple of the phase of the variable far out.  Then it has finitely many zeros, and if
each counts as the sign of the determinant of the derivative, they add up to one.

## Main result

* `HeegaardFloer.ModelDisk.finsum_sign_det_eq_one`
-/

open Set Filter Metric Complex Bornology
open scoped Topology

noncomputable section

namespace HeegaardFloer.ModelDisk

/-- A real linear map of the plane with an inverse expands. -/
private theorem exists_antilipschitzWith {L : ℂ →L[ℝ] ℂ} (h : L.det ≠ 0) :
    ∃ C, AntilipschitzWith C L := by
  refine ⟨_, L.antilipschitz_of_bound (K := Real.toNNReal |‖clmHol L‖ - ‖clmAnti L‖|⁻¹)
    fun v => ?_⟩
  rw [Real.coe_toNNReal _ (inv_nonneg.2 (abs_nonneg _)), le_inv_mul_iff₀ (clm_abs_pos h)]
  exact clm_norm_ge L v

/-- **The zeros of a function that turns once far out** add up to one. -/
theorem finsum_sign_det_eq_one {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (h0 : ∀ z, f z = 0 → (fderiv ℝ f z).det ≠ 0) {w : ℂ} (hw : w ≠ 0)
    (h : Tendsto (fun z : ℂ => f z * (‖z‖ / z)) (cobounded ℂ) (𝓝 w)) :
    {z | f z = 0}.Finite ∧
      ∑ᶠ z ∈ {z | f z = 0}, (SignType.sign (fderiv ℝ f z).det : ℤ) = 1 := by
  obtain ⟨R, hR, h1⟩ : ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → 0 < (w⁻¹ * (f z * (‖z‖ / z))).re := by
    have h2 := ((continuous_re.tendsto _).comp (h.const_mul w⁻¹)).eventually_const_lt
      (u := (0 : ℝ)) (by simp [hw])
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 h2
    refine ⟨|R| + 1, by positivity, fun z hz => hR ?_⟩
    simpa using (le_abs_self R).trans_lt ((lt_add_one _).trans_le hz)
  have h2 (z : ℂ) (hz : f z = 0) : ‖z‖ < R := by
    by_contra! hc
    simpa [hz] using h1 z hc
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hfin : {z | f z = 0}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_eq hf.continuous
      continuous_const) fun z hz => by simpa using (h2 z hz).le).finite ?_
    refine isDiscrete_iff_nhdsNE.2 fun z hz => ?_
    rw [← disjoint_iff, disjoint_principal_right]
    exact (hf z).hasFDerivAt.eventually_ne (exists_antilipschitzWith (h0 z hz))
  refine ⟨hfin, ?_⟩
  have h3 : HasWinding (fun z => f (R * z)) (∑ z ∈ hfin.toFinset.image (· / (R : ℂ)),
      (SignType.sign (fderiv ℝ f (R * z)).det : ℤ)) := by
    refine hasWinding_sum_of_transverse (hf.continuous.comp (by fun_prop)).continuousOn
      (fun z _ => ?_) fun z hz => ?_
    · simp [div_eq_iff hR', mul_comm]
    · simp only [Finset.mem_image, Finite.mem_toFinset] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      have hz' := h0 z hz
      have h3 : HasFDerivAt (fun z : ℂ => (R : ℂ) * z) ((R : ℂ) • .id ℝ ℂ : ℂ →L[ℝ] ℂ) (z / R) :=
        ((R : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
      rw [mul_div_cancel₀ _ hR']
      refine ⟨?_, R • fderiv ℝ f z, ?_, ?_, ?_⟩
      · rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
        exact h2 z hz
      · refine (HasFDerivAt.comp (g := f) (g' := fderiv ℝ f z) _ ?_ h3).congr_fderiv ?_
        · rw [mul_div_cancel₀ _ hR']
          exact (hf z).hasFDerivAt
        · ext v
          simp [← map_smul]
      · rcases hz'.lt_or_gt with h4 | h4 <;> simp [h4]
      · have h4 : (R • fderiv ℝ f z).det = normSq R * (fderiv ℝ f z).det :=
          clm_det_smul (R : ℂ) (fderiv ℝ f z)
        rw [h4, mul_left_comm]
        refine mul_pos (normSq_pos.2 hR') ?_
        rcases hz'.lt_or_gt with h5 | h5 <;> simp [h5]
  have h4 : HasWinding (fun z => f (R * z)) 1 := by
    have hc : ContinuousOn (fun z : ℂ => w⁻¹ * (f (R * z) * (‖R * z‖ / (R * z)))) (sphere 0 1) := by
      have := hf.continuous
      refine continuousOn_const.mul ((this.comp (by fun_prop)).continuousOn.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => mul_ne_zero hR' ?_))
      exact ne_zero_of_mem_unit_sphere ⟨z, hz⟩
    have h4 := hasWinding_of_re_pos hc fun z hz => h1 _ (by simp [hz, abs_of_pos hR])
    refine (((hasWinding_sub_const (a := 0) (by simp)).mul
      ((hasWinding_const hw).mul h4)).congr fun z hz => ?_)
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    rw [norm_mul, hz, norm_real, Real.norm_of_nonneg hR.le]
    field_simp
    simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, h4.unique h3, Finset.sum_image]
  · simp [mul_div_cancel₀ _ hR']
  · exact fun x _ y _ h => by simpa [hR'] using h

end HeegaardFloer.ModelDisk
