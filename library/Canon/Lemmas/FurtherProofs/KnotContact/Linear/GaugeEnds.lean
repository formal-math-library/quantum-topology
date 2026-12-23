/-
The limits of the term of order zero of a gauged problem.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets

/-!
# The ends of gauged problems

In the frame of a gauged problem the term of order zero has limits at the punctures and at infinity.

## Main results

* `KnotContact.DiscProblem.IsGaugedBy.hasEnd`, `KnotContact.DiscProblem.IsGaugedBy.hasTop`
-/

open ScaledHalfPlane (HasEnd HasTop)

noncomputable section

namespace KnotContact

theorem arg_exp_of_mem_endStrip {w : ℂ} (hw : w ∈ endStrip) : (Complex.exp w).arg = w.im := by
  rw [← Complex.log_im, Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2]

namespace DiscProblem.IsGaugedBy

variable {P : DiscProblem} {Φ : ℂ → Vec →L[ℂ] Vec} {T : Option (Fin P.arity) → ℝ → Vec →L[ℝ] Vec}
  (h : P.IsGaugedBy Φ T)
include h

/-- At a finite puncture the term of order zero in the frame has a limit. -/
theorem hasEnd (i : Fin P.arity) :
    HasEnd (gaugePotential Φ P.potential) (P.puncture i) (T (some i)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := (h.term i).exists_norm_lt hε
  refine ⟨Real.exp (-N), Real.exp_pos _, fun z hz hza hzN => ?_⟩
  obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz hza
  rw [hn, Real.exp_le_exp] at hzN
  have h1 := hN w hw (by linarith)
  rw [hzw, add_sub_cancel_left, arg_exp_of_mem_endStrip hw]
  exact h1.le

/-- At infinity the term of order zero in the frame has a limit. -/
theorem hasTop : HasTop (gaugePotential Φ P.potential) (T none) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h.term_top.exists_norm_lt hε
  refine ⟨Real.exp N, fun z hz hzN => ?_⟩
  have hz0 : z ≠ (0 : ℝ) := by
    rintro rfl
    rw [Complex.ofReal_zero, norm_zero] at hzN
    exact (Real.exp_pos N).not_ge hzN
  obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hz hz0
  rw [Complex.ofReal_zero, zero_add] at hzw
  rw [Complex.ofReal_zero, sub_zero] at hn
  rw [hn, Real.exp_le_exp] at hzN
  rw [hzw, arg_exp_of_mem_endStrip hw]
  exact (hN w hw (by linarith)).le

end DiscProblem.IsGaugedBy

end KnotContact

end
