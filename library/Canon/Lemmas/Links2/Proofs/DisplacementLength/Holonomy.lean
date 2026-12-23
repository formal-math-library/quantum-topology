/-
The translation length of a holonomy and the displacement length.
-/
import Canon.Lemmas.Teichmuller.Penner.DisplacementInf
import Canon.Lemmas.Teichmuller.Penner.WPTwistField
import Canon.Published2.DisplacementLength

/-!
# The translation length of a holonomy

A proof about the twist fields on a Teichmüller space takes the translation length of a matrix `A`
from its trace, as `2 arcosh (|tr A| / 2)`. For matrices of determinant one this is the displacement
length of `A` on the upper half-plane unless `A` is a rotation.

## Main results

* `axisLength_eq_displacementLength`: the two lengths agree if `A` is hyperbolic or parabolic. The
  proof only takes the length of hyperbolic matrices.
* `axisLength_eq_displacementLength_iff`: they differ for all other matrices, except for those of
  trace zero.
-/

open Matrix Real
open scoped MatrixGroups

namespace Published2.Links.DisplacementLength

variable {G ι : Type*} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {g : G} {y : ι → ℝ}

/-- The translation length of the proof is the displacement length exactly for the matrices of
determinant one whose trace has absolute value at least `2` or is zero. -/
theorem axisLength_eq_displacementLength_iff (h : (ρ g y).det = 1) :
    Teichmuller.Penner.axisLength ρ g y = displacementLength ⟨ρ g y, h⟩ ↔
      2 ≤ |(ρ g y).trace| ∨ (ρ g y).trace = 0 := by
  have e : displacementLength ⟨ρ g y, h⟩ = 2 * arcosh (max 1 (|(ρ g y).trace| / 2)) := by
    rw [trace_fin_two]
    exact Teichmuller.sInf_range_dist_smul ⟨ρ g y, h⟩
  rw [e, Teichmuller.Penner.axisLength, ← trace_fin_two, mul_right_inj' two_ne_zero]
  rcases le_or_gt 2 |(ρ g y).trace| with h2 | h2
  · exact iff_of_true (by rw [max_eq_right (by linarith)]) (.inl h2)
  rw [max_eq_left (by linarith), arcosh_zero, or_iff_right h2.not_ge]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_contra hne
    have := strictMonoOn_arcosh (a := |(ρ g y).trace| / 2) (b := 1)
      (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 one_pos) (by linarith)
    exact this.ne (h0.trans arcosh_zero.symm)
  · rw [h0, abs_zero, zero_div, arcosh, sqrt_eq_zero_of_nonpos (by norm_num), add_zero, log_zero]

/-- The translation length of the proof is the displacement length, for every matrix of determinant
one that is hyperbolic or parabolic. -/
theorem axisLength_eq_displacementLength (h : (ρ g y).det = 1) (h2 : 2 ≤ |(ρ g y).trace|) :
    Teichmuller.Penner.axisLength ρ g y = displacementLength ⟨ρ g y, h⟩ :=
  (axisLength_eq_displacementLength_iff h).2 (.inl h2)

end Published2.Links.DisplacementLength
