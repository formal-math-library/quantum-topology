/-
The ideal tetrahedra of the largest volume.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.IdealCycleVolume

/-!
# The largest volume of an ideal tetrahedron

The constant `v₃` is the largest volume of an ideal tetrahedron of hyperbolic 3-space.  The regular
ideal tetrahedra, those with the dihedral angles `π/3`, have this volume, and no others do.

## Main results

* `Hyperbolic.IsIdealTetrahedron.volume_le_v3`
* `Hyperbolic.IsIdealTetrahedron.volume_eq_v3_iff`
-/

open MeasureTheory Checks.IdealTetrahedronVolume FiniteTypeFoundations Set
open scoped Real OnePoint Pointwise MatrixGroups

noncomputable section

namespace Hyperbolic

/-- Between `0` and `π/2` the Lobachevsky function takes its largest value at `π/6` alone. -/
theorem eq_pi_div_six_of_lobachevsky_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2)
    (h : lobachevsky θ = lobachevsky (π / 6)) : θ = π / 6 := by
  have h2 (a b : ℝ) : IntervalIntegrable (fun t => Real.log |2 * Real.sin t|) volume a b :=
    intervalIntegrable_log_abs_two_mul_sin a b
  rcases lt_trichotomy θ (π / 6) with h3 | h3 | h3
  · have h4 := intervalIntegral.intervalIntegral_pos_of_pos_on (h2 θ (π / 6)).neg
      (fun t ht => ?_) h3
    · rw [show (∫ t in θ..π / 6, (-fun t => Real.log |2 * Real.sin t|) t) =
        -∫ t in θ..π / 6, Real.log |2 * Real.sin t| from intervalIntegral.integral_neg,
        integral_log_abs_two_mul_sin_eq_sub, h] at h4
      simp at h4
    · have h5 := Real.sin_pos_of_pos_of_lt_pi (h0.trans ht.1) (by linarith [ht.2, Real.pi_pos])
      have h6 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := t) (y := π / 6)
        (by linarith [ht.1, Real.pi_pos]) (by linarith [Real.pi_pos]) ht.2
      rw [Real.sin_pi_div_six] at h6
      refine neg_pos.2 (Real.log_neg (by positivity) ?_)
      rw [abs_of_pos (by positivity)]
      linarith
  · exact h3
  · have h4 := intervalIntegral.intervalIntegral_pos_of_pos_on (h2 (π / 6) θ)
      (fun t ht => Real.log_pos ?_) h3
    · rw [integral_log_abs_two_mul_sin_eq_sub, h, sub_self] at h4
      exact absurd h4 (lt_irrefl 0)
    · have h6 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π / 6) (y := t)
        (by linarith [Real.pi_pos]) (by linarith [ht.2]) ht.1
      rw [Real.sin_pi_div_six] at h6
      rw [abs_of_pos (by linarith)]
      linarith

/-- If the sum of the values of the Lobachevsky function at the angles of a triangle is the largest
one, then the angles are `π/3`. -/
theorem eq_pi_div_three_of_lobachevsky_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π)
    (hv : lobachevsky α + lobachevsky β + lobachevsky γ = 3 * lobachevsky (π / 3)) : γ = π / 3 := by
  have h1 := lobachevsky_add_le_two_mul hα hβ (by linarith)
  have e : (α + β) / 2 = -(γ / 2 + π / 2) + π := by linarith
  rw [e, lobachevsky_add_pi, lobachevsky_neg] at h1
  have h2 := lobachevsky_two_mul (γ / 2)
  rw [show 2 * (γ / 2) = γ by ring] at h2
  have h3 := lobachevsky_le_lobachevsky_pi_div_six (θ := γ / 2) (by linarith)
    (by linarith [Real.pi_pos])
  have h4 := lobachevsky_pi_div_six
  linarith [eq_pi_div_six_of_lobachevsky_eq (θ := γ / 2) (by linarith) (by linarith)
    (by linarith)]

/-- Every ideal simplex with a volume is congruent to the one over a triangle. -/
private theorem volume_eq_zero_or_exists_smul_eq {a : Fin 4 → OnePoint ℂ}
    (ha : Function.Injective a) : volume (idealSimplex a) = 0 ∨
      ∃ (g : SL(2, ℂ)) (α β γ : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = π ∧
        g • idealSimplex a = idealTetrahedronOfAngles α β γ := by
  obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq a ha
  have hv := volume_idealSimplex a ha
  generalize PreBloch.shape a ha = z at hg hv
  rcases lt_trichotomy z.1.im 0 with him | him | him
  · have h1 : 0 < (z.1⁻¹).im := by
      rw [Complex.inv_im]
      exact div_pos (neg_pos.2 him) (Complex.normSq_pos.2 z.2.1)
    obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq h1
    obtain ⟨g', hg'⟩ := exists_smul_idealSimplex_similarity (inv_ne_zero z.2.1) 0 0 z.1 1
    simp only [mul_zero, add_zero, inv_mul_cancel₀ z.2.1, mul_one] at hg'
    exact .inr ⟨g' * g, α, β, γ, hα, hβ, hγ, h, by rw [mul_smul, hg, hg', ← hw]; rfl⟩
  · exact .inl (by simp [hv, blochWignerHom_symbol, wignerShape_eq_zero him])
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq him
    exact .inr ⟨g, α, β, γ, hα, hβ, hγ, h, by rw [hg, ← hw, idealSimplex_angleVertex]⟩

variable {T : Set UpperHalfSpace}

private theorem v3_eq : v3 = 3 * lobachevsky (π / 3) := by
  rw [v3, show UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron =
    ENNReal.ofReal (3 * lobachevsky (π / 3)) from TetrahedronAux.volume_tetrahedron,
    ENNReal.toReal_ofReal (by linarith [three_mul_lobachevsky_pi_div_three_bounds.1])]

/-- **The volume of an ideal tetrahedron** is at most `v₃`. -/
theorem IsIdealTetrahedron.volume_le_v3 (hT : IsIdealTetrahedron T) :
    volume T ≤ ENNReal.ofReal v3 := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain h | ⟨g, α, β, γ, hα, hβ, hγ, h, hg⟩ :=
    volume_eq_zero_or_exists_smul_eq (hv.injective.of_comp (f := idealPointMatrix))
  · exact h.trans_le zero_le
  · rw [(volume_of_smul_eq hg
      (measurableSet_idealTetrahedronOfAngles hα hβ hγ h).nullMeasurableSet).2,
      volume_idealTetrahedronOfAngles hα hβ hγ h, v3_eq]
    exact ENNReal.ofReal_le_ofReal (lobachevsky_add_add_le hα hβ hγ h)

/-- **An ideal tetrahedron has the volume `v₃`** exactly if it is regular. -/
theorem IsIdealTetrahedron.volume_eq_v3_iff (hT : IsIdealTetrahedron T) :
    volume T = ENNReal.ofReal v3 ↔
      ∃ g : SL(2, ℂ), g • T = idealTetrahedronOfAngles (π / 3) (π / 3) (π / 3) := by
  have h3 : 0 < π / 3 := by positivity
  have h0 : 0 < v3 := by linarith [v3_eq, three_mul_lobachevsky_pi_div_three_bounds.1]
  constructor
  · intro hV
    obtain ⟨v, hv, rfl⟩ := hT
    obtain h | ⟨g, α, β, γ, hα, hβ, hγ, h, hg⟩ :=
      volume_eq_zero_or_exists_smul_eq (hv.injective.of_comp (f := idealPointMatrix))
    · rw [h, eq_comm, ENNReal.ofReal_eq_zero] at hV
      exact absurd hV h0.not_ge
    · rw [(volume_of_smul_eq hg
        (measurableSet_idealTetrahedronOfAngles hα hβ hγ h).nullMeasurableSet).2,
        volume_idealTetrahedronOfAngles hα hβ hγ h, ENNReal.ofReal_eq_ofReal_iff
          (sum_lobachevsky_pos hα hβ hγ h).le h0.le, v3_eq] at hV
      have e1 := eq_pi_div_three_of_lobachevsky_eq hα hβ hγ h hV
      have e2 := eq_pi_div_three_of_lobachevsky_eq hβ hγ hα (by linarith) (by linarith)
      have e3 : β = π / 3 := by linarith
      exact ⟨g, by rw [hg, e1, e2, e3]⟩
  · rintro ⟨g, hg⟩
    rw [(volume_of_smul_eq hg (measurableSet_idealTetrahedronOfAngles h3 h3 h3
      (by ring)).nullMeasurableSet).2, volume_idealTetrahedronOfAngles h3 h3 h3 (by ring), v3_eq]
    congr 1
    ring

end Hyperbolic
