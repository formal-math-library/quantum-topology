/-
One mode of the Laplacian of a cylinder seen through an exponential weight.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Modes

/-!
# One mode of the tilted Laplacian

Seen through the weight `exp (η t)` the equation `c'' = l² c + g` becomes
`c'' - 2 η c' + η² c = l² c + g`.  For `0 < |η| ≤ 1/2` it has a gap at every `l` that is `0` or at
least `1`, so the mode `l = 0` needs no separate treatment.

## Main results

* `GaugeAnalysis.TorusFraming.exists_tiltedSecondOrder`: the decaying solution with its bounds.
* `GaugeAnalysis.TorusFraming.eq_zero_of_tiltedSecondOrder`: a bounded solution without right-hand
  side is zero.
-/

open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.TorusFraming

variable {a m δ η l : ℝ}

/-- A bounded solution of `c' + a c = 0` is zero for `a ≠ 0`. -/
theorem eq_zero_of_linearEquation (ha : a ≠ 0) {c : ℝ → ℂ} {C : ℝ}
    (hc : ∀ t, HasDerivAt c (-((a : ℂ) * c t)) t) (hC : ∀ t, ‖c t‖ ≤ C) : c = 0 := by
  have e := eq_zero_of_firstOrder (a := a / |a|) (c := fun τ => c (τ / |a|)) (C := C)
    (by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 ha)])
    (fun τ => ((hc (τ / |a|)).scomp τ ((hasDerivAt_id τ).div_const |a|)).congr_deriv (by
      simp [Complex.real_smul]; ring)) fun τ => hC _
  funext t
  simpa [ha] using congrFun e (t * |a|)

/-- The decaying solution of `c' + a c = g` for `m ≤ |a|`, with the bounds of `g` times `4 / m`. -/
theorem exists_linearEquation (hm : 0 < m) (ha : m ≤ |a|) (hδ : 0 ≤ δ) (hδm : δ ≤ m / 2)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ K, ∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, deriv c t = g t - (a : ℂ) * c t) ∧
      ∀ k K, (∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖iteratedDeriv k c t‖ ≤ 4 / m * K * Real.exp (-δ * |t|) := by
  let h : ℝ → ℂ := fun τ => m⁻¹ • g (m⁻¹ * τ)
  have hs : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ (r : ℝ) k t,
      iteratedDeriv k (fun τ => f (r * τ)) t = r ^ k • iteratedDeriv k f (r * t) :=
    fun {f} hf r k t => by
      simpa using congrFun (iteratedDeriv_comp_const_smul (n := k)
        (hf.of_le (by exact_mod_cast le_top)) r) t
  have hh : ContDiff ℝ ∞ h := (hg.comp (contDiff_const.mul contDiff_id)).const_smul _
  have hhb : ∀ k K, (∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) →
      ∀ τ, ‖iteratedDeriv k h τ‖ ≤ m⁻¹ ^ (k + 1) * K * Real.exp (-(δ / m) * |τ|) := by
    intro k K hK τ
    rw [show h = fun τ => m⁻¹ • g (m⁻¹ * τ) from rfl, iteratedDeriv_fun_const_smul_field, hs hg,
      norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm),
      abs_of_pos (pow_pos (inv_pos.2 hm) k), ← mul_assoc, ← pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hK _).trans_eq ?_) (by positivity)
    rw [abs_mul, abs_of_pos (inv_pos.2 hm)]
    ring_nf
  obtain ⟨C, hC, hCe, hCb⟩ := exists_firstOrder (a := a / m) (δ := δ / m)
    (by rw [abs_div, abs_of_pos hm]; exact (one_le_div hm).2 ha) (by positivity)
    ((div_le_iff₀ hm).2 (by linarith)) hh fun k =>
      let ⟨K, hK⟩ := hb k
      ⟨_, hhb k K hK⟩
  refine ⟨fun t => C (m * t), hC.comp (contDiff_const.mul contDiff_id), fun t => ?_,
    fun k K hK t => ?_⟩
  · have h1 := hs hC m 1 t
    simp only [iteratedDeriv_one, pow_one] at h1
    rw [h1, hCe, Complex.real_smul]
    simp only [h, Complex.real_smul, inv_mul_cancel_left₀ hm.ne']
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    push_cast
    field_simp
  · rw [hs hC, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hm k)]
    refine (mul_le_mul_of_nonneg_left (hCb k _ (hhb k K hK) (m * t)) (by positivity)).trans_eq ?_
    rw [abs_mul, abs_of_pos hm, show -(δ / m) * (m * |t|) = -δ * |t| by field_simp, inv_pow]
    field_simp
    ring

/-- The two rates of a mode stay away from zero. -/
theorem abs_eta_le (hη : |η| ≤ 1 / 2) (hl : l = 0 ∨ 1 ≤ l) :
    |η| ≤ |l - η| ∧ |η| ≤ |-l - η| := by
  rcases hl with rfl | hl
  · simp
  · obtain ⟨h1, h2⟩ := abs_le.1 hη
    exact ⟨by rw [abs_of_nonneg (show (0 : ℝ) ≤ l - η by linarith)]; linarith,
      by rw [abs_of_nonpos (show -l - η ≤ 0 by linarith)]; linarith⟩

/-- The solution of `c'' - 2 η c' + η² c = l² c + g` whose derivatives decay like those of `g`. -/
theorem exists_tiltedSecondOrder (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hl : l = 0 ∨ 1 ≤ l)
    (hδ : 0 ≤ δ) (hδη : δ ≤ |η| / 2) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ k, ∃ K, ∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) :
    ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧ (∀ t, deriv (deriv c) t - 2 * (η : ℂ) * deriv c t +
        (η : ℂ) ^ 2 * c t = (l : ℂ) ^ 2 * c t + g t) ∧
      ∀ k K, (∀ t, ‖iteratedDeriv k g t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖iteratedDeriv k c t‖ ≤ (4 / |η|) ^ 2 * K * Real.exp (-δ * |t|) := by
  have hm : 0 < |η| := abs_pos.2 hη0
  obtain ⟨v, hv, hve, hvb⟩ :=
    exists_linearEquation hm (abs_eta_le hη hl).2 hδ hδη hg hb
  obtain ⟨c, hc, hce, hcb⟩ :=
    exists_linearEquation hm (abs_eta_le hη hl).1 hδ hδη hv fun k =>
      let ⟨K, hK⟩ := hb k
      ⟨_, hvb k K hK⟩
  refine ⟨c, hc, fun t => ?_, fun k K hK t => ?_⟩
  · have hdc := (hc.differentiable (by simp)) t
    rw [show deriv c = fun s => v s - ((l - η : ℝ) : ℂ) * c s from funext hce,
      deriv_fun_sub ((hv.differentiable (by simp)) t) (hdc.const_mul _),
      deriv_const_mul _ hdc, hve, hce]
    push_cast
    ring
  · exact (hcb k _ (hvb k K hK) t).trans_eq (by ring)

/-- A bounded solution of `c'' - 2 η c' + η² c = l² c` with bounded derivative is zero. -/
theorem eq_zero_of_tiltedSecondOrder (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hl : l = 0 ∨ 1 ≤ l)
    {c c' : ℝ → ℂ} {C : ℝ} (h : ∀ t, HasDerivAt c (c' t) t)
    (h' : ∀ t, HasDerivAt c' ((l : ℂ) ^ 2 * c t + 2 * (η : ℂ) * c' t - (η : ℂ) ^ 2 * c t) t)
    (hC : ∀ t, ‖c t‖ ≤ C ∧ ‖c' t‖ ≤ C) : c = 0 := by
  have h1 : l - η ≠ 0 := abs_pos.1 ((abs_pos.2 hη0).trans_le (abs_eta_le hη hl).1)
  have h2 : -l - η ≠ 0 := abs_pos.1 ((abs_pos.2 hη0).trans_le (abs_eta_le hη hl).2)
  have e := eq_zero_of_linearEquation h2 (c := fun t => c' t + ((l - η : ℝ) : ℂ) * c t)
    (C := C + |l - η| * C)
    (fun t => ((h' t).add ((h t).const_mul _)).congr_deriv (by push_cast; ring))
    fun t => (norm_add_le _ _).trans (add_le_add (hC t).2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC t).1 (abs_nonneg _)))
  refine eq_zero_of_linearEquation h1 (fun t => (h t).congr_deriv ?_) fun t => (hC t).1
  exact eq_neg_of_add_eq_zero_left (congrFun e t)

end GaugeAnalysis.TorusFraming

end
