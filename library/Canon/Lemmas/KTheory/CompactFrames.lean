/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Frames
import Canon.Lemmas.KTheory.OrthonormalSequence

/-!
# Frames with the topology of the compact operators

The frames `T ↦ w⁻¹ T w` of the algebra of compact operators of a Hilbert space `H` carry the
coarsest topology for which the evaluations at the compact operators are continuous in norm.
For an orthonormal sequence `e` in `H`, each frame is the limit of its translates by the
reflections in the vectors `e n`; the evaluation at the shift along `e`, which is not compact,
is therefore not continuous.
-/

noncomputable section

open Filter Topology

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Frame

/-- A frame is the limit of its translates by the reflections in the vectors of an orthonormal
sequence. -/
theorem tendsto_act_reflection (ψ : Frame H) {e : ℕ → H} (he : Orthonormal ℂ e) :
    Tendsto (fun n => ψ.act (reflection (e n) (he.norm_eq_one n))) atTop (𝓝 ψ) := by
  rw [nhds_induced, tendsto_comap_iff]
  refine tendsto_pi_nhds.2 fun K => ?_
  exact tendsto_conj_reflection (ψ.isCompactOperator K.2) he

/-- For an orthonormal sequence `e`, no continuous function `c` on the frames satisfies
`c (ψ u) = u⁻¹ S u` for the shift `S` along `e` and all unitary `u`. -/
theorem not_exists_continuous_conj_shift (ψ : Frame H) {e : ℕ → H}
    (he : Orthonormal ℂ e) :
    ¬ ∃ c : Frame H → H →L[ℂ] H, Continuous c ∧
      ∀ u : unitary (H →L[ℂ] H), c (ψ.act u) = star (u : H →L[ℂ] H) * shift he * u := by
  rintro ⟨c, hc, h⟩
  have h1 : c ψ = shift he := by
    have h2 := h 1
    rw [OneMemClass.coe_one, star_one, one_mul, mul_one] at h2
    rw [← h2]
    exact congrArg c (Frame.act_one ψ).symm
  have hlim := (hc.tendsto ψ).comp (tendsto_act_reflection ψ he)
  rw [h1] at hlim
  have hlim2 := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hge : (2 : ℝ) ≤ 0 := ge_of_tendsto' hlim2 fun n => by
    change 2 ≤ ‖c (ψ.act (reflection (e n) (he.norm_eq_one n))) - shift he‖
    rw [h]
    exact two_le_norm_conj_reflection_shift_sub he n
  norm_num at hge

end Frame

end KTheory

end
