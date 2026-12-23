/-
The push of a ball that is linear on the rays from its centre.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The push of a ball

## Main result

* `FurtherTheorems.MaximalMarkings.exists_homeomorph_push`
-/

namespace FurtherTheorems.MaximalMarkings

/-- The push of a ball, which moves its centre and is linear on the rays from there, is a
homeomorphism of the space. -/
theorem exists_homeomorph_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : E) {r : ℝ} {v : E} (hv : ‖v‖ < r) :
    ∃ H : E ≃ₜ E, ∀ z, H z = z + max 0 (1 - ‖z - a‖ / r) • v := by
  have hr : 0 < r := (norm_nonneg v).trans_lt hv
  have h : ApproximatesLinearOn (fun z => z + max 0 (1 - ‖z - a‖ / r) • v)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) Set.univ (‖v‖ / r).toNNReal := by
    intro x _ y _
    have h1 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
      refine max_le (by positivity) (div_le_div_of_nonneg_right ?_ hr.le)
      rw [norm_sub_rev x y, ← sub_sub_sub_cancel_right y x a]
      exact abs_norm_sub_norm_le _ _
    rw [show x + max 0 (1 - ‖x - a‖ / r) • v - (y + max 0 (1 - ‖y - a‖ / r) • v) -
        (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (x - y) =
        (max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)) • v by
      simp [sub_smul]; abel, norm_smul, Real.coe_toNNReal _ (by positivity), mul_comm,
      div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
  refine ⟨h.toHomeomorph _ ?_, fun _ => rfl⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Or.inl hE
  · have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
      NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E))
    rw [h1, inv_one, Real.toNNReal_lt_one]
    exact Or.inr ((div_lt_one hr).2 hv)

end FurtherTheorems.MaximalMarkings
