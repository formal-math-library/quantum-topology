import Canon.Lemmas.Links.Proofs.SixJ.LogSineIntegral
import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Action
import Canon.Published.SixJ.TotalExponent

/-!
# The exponent of quantum `6j`-symbols

Let `2 π a` be the edge lengths of a spherical tetrahedron. For large `r`, the quantum `6j`-symbols
with the labels `r a` at `q = exp (π i / r)` behave like the real part of `exp (r c)`, up to factors
of polynomial growth, where `c` is the value of a phase function at its saddle point. This value is
the function `QuantumGroup.SixJAsymptotic.action` of `a`, and the relation
`Published.SixJ.IsExponent` between `a` and `c`. The first takes the value at `0` if there is no
saddle point, and the second has no solution then; for spherical tetrahedra they agree.

## Main results

* `Published.Links.Exponent.isPhaseSaddle_iff`: the two saddle points.
* `Published.Links.Exponent.totalPhase_eq`: the two phase functions.
* `Published.Links.Exponent.isExponent_iff`: the two values.
* `Published.Links.Exponent.not_isExponent_zero`: six labels for which only the first has a value.
-/

open Complex QuantumGroup.SixJAsymptotic Published.SixJ

open scoped Real

namespace Published.Links.Exponent

open LogSineIntegral

variable {a : Fin 6 → ℝ} {c w : ℂ}

/-- The upper bounds of the sum in Racah's formula. -/
theorem snoc_quadSum (a : Fin 6 → ℝ) : (Fin.snoc (quadSum a) 1 : Fin 4 → ℝ) = markKappa a := by
  funext i
  fin_cases i
  · exact show a 0 + a 3 + a 1 + a 4 = a 0 + a 1 + a 3 + a 4 by ring
  · exact show a 0 + a 3 + a 2 + a 5 = a 0 + a 2 + a 3 + a 5 by ring
  · exact show a 1 + a 4 + a 2 + a 5 = a 1 + a 2 + a 4 + a 5 by ring
  · rfl

/-- The two notions of a saddle point agree. -/
theorem isPhaseSaddle_iff (h : IsShape a) :
    IsPhaseSaddle (faceSum a) (Fin.snoc (quadSum a) 1) w ↔ IsSaddle a w := by
  have key (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
      deriv (phaseFunction (markTau a) (markKappa a)) w = shapeDeriv a w := by
    have h1 (i : Fin 4) : sinLog (w - markTau a i) = logSine (w - markTau a i) :=
      sinLog_eq_logSine (MarkConfig.offsets_mem hw hi i).1.1 (by simpa using hi.ne')
    have h2 (i : Fin 4) : sinLog (markKappa a i - w) = logSine (markKappa a i - w) :=
      sinLog_eq_logSine (MarkConfig.offsets_mem hw hi i).2.1 (by simpa using hi.ne')
    simp only [(hasDerivAt_phaseFunction hi.ne').deriv, shapeDeriv, h1, h2]
  rw [snoc_quadSum]
  constructor
  · rintro ⟨⟨i, j, hi, hj⟩, hw, hd⟩
    have := MarkConfig.mem_domain_of_between (C := h.marks) (y := w.im) ⟨i, hi.le⟩ ⟨j, hj.le⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hw, (key (by simpa [re_add_im] using this) hw).symm.trans hd⟩
  · intro hw
    obtain ⟨i, hi⟩ := hw.left
    obtain ⟨j, hj⟩ := hw.right
    exact ⟨⟨i, j, hi, hj⟩, hw.im_pos, (key (hw.mem_domain h) hw.im_pos).trans hw.deriv_eq⟩

/-- The contributions of the triangle coefficients agree. -/
theorem triangleRate_eq (h : IsShape a) : triangleRate a =
    triangleExponent (a 0) (a 1) (a 2) + triangleExponent (a 0) (a 4) (a 5) +
      triangleExponent (a 3) (a 1) (a 5) + triangleExponent (a 3) (a 4) (a 2) := by
  have hS {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : sinPotential (x : ℂ) = logSineIntegral x :=
    sinPotential_eq (by simpa using h0) (by simpa using h1)
  have hκ (b : Fin 3) (i : Fin 4) :
      sinPotential ((markKappa a b.castSucc - markTau a i : ℝ) : ℂ) =
        logSineIntegral (markKappa a b.castSucc - markTau a i : ℝ) :=
    hS (sub_pos.2 (h.marks.lt i b.castSucc))
      (sub_lt_iff_lt_add'.2 (h.marks.lt_add_one i b.castSucc))
  have hτ (i : Fin 4) : sinPotential (markTau a i : ℂ) = logSineIntegral (markTau a i) :=
    hS (h.markTau_pos i).1 (h.markTau_pos i).2
  simp only [triangleRate, hκ, hτ, triangleExponent, Fin.sum_univ_three, Fin.sum_univ_four]
  simp [markKappa, markTau]
  ring_nf

/-- The two phase functions agree. -/
theorem totalPhase_eq (h : IsShape a) (hw : w ∈ h.marks.domain) (hi : 0 < w.im) :
    totalPhase a w = h.marks.phase w - Real.log 2 + triangleRate a := by
  have h1 (i : Fin 4) : sinPotential (w - markTau a i) = logSineIntegral (w - markTau a i) :=
    sinPotential_eq_of_im_ne_zero (MarkConfig.offsets_mem hw hi i).1.1 (by simpa using hi.ne')
  have h2 (i : Fin 4) : sinPotential (markKappa a i - w) = logSineIntegral (markKappa a i - w) :=
    sinPotential_eq_of_im_ne_zero (MarkConfig.offsets_mem hw hi i).2.1 (by simpa using hi.ne')
  have h3 : logSineIntegral 1 = -Real.log 2 := by
    have := logSineIntegral_ofReal zero_le_one le_rfl
    rw [mul_one, integral_log_sin_zero_pi, ofReal_one] at this
    rw [this]
    push_cast
    field_simp
  rw [triangleRate_eq h, totalPhase, snoc_quadSum, h3, phaseFunction,
    show faceSum a = markTau a from rfl]
  simp only [MarkConfig.phase, IsShape.marks, h1, h2]
  ring

/-- **The exponent.** Let `2 π a` be the edge lengths of a spherical tetrahedron. Then
`QuantumGroup.SixJAsymptotic.action` is the only number that satisfies
`Published.SixJ.IsExponent`. -/
theorem isExponent_iff (h : IsShape a) : IsExponent a c ↔ c = action a := by
  rw [action]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hs := (isPhaseSaddle_iff h).1 hw
    rw [totalPhase_eq h (hs.mem_domain h) hs.im_pos, ← h.saddlePoint_eq hs]
    rfl
  · rintro rfl
    have hs := h.saddlePoint_spec
    exact ⟨_, (isPhaseSaddle_iff h).2 hs, totalPhase_eq h (hs.mem_domain h) hs.im_pos⟩

/-- A spherical tetrahedron is needed in `isExponent_iff`: if all six labels are zero, the
derivative of the phase function is `-2 π i` in the upper half plane, so that no number satisfies
`Published.SixJ.IsExponent`. -/
theorem not_isExponent_zero : ¬ IsExponent 0 c := by
  rintro ⟨w, ⟨-, hi, hd⟩, -⟩
  have h1 : logSine (-w) = logSine w - π * I := by
    simp only [logSine, neg_im, if_neg (not_le.2 (neg_lt_zero.2 hi)), if_pos hi.le]
    ring_nf
  have h2 : logSine (1 - w) = logSine w := by
    have he : exp (2 * π * -I * (1 - w)) = exp (2 * π * I * w) := by
      rw [show 2 * π * -I * (1 - w) = 2 * π * I * w - 2 * π * I by ring, exp_sub, exp_two_pi_mul_I,
        div_one]
    have hj : ¬ 0 ≤ (1 - w).im := by simpa using hi
    simp only [logSine, if_neg hj, if_pos hi.le, he]
    ring_nf
  rw [(hasDerivAt_phaseFunction hi.ne').deriv, snoc_quadSum] at hd
  simp only [Fin.sum_univ_four, faceSum, markKappa] at hd
  simp [h1, h2] at hd
  exact two_pi_I_ne_zero (by linear_combination -hd)

end Published.Links.Exponent
