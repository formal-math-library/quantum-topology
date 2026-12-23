/-
The plane as an open disc around the closed unit disc.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The plane as an open disc

The plane embeds in every disc of radius more than one about the origin, by a map which fixes the
points of the closed unit disc.  So a disc with some room about it continues to an open plane.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_isOpenEmbedding_ball`: the embedding.
-/

open Metric Set Topology

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The plane is an open disc, by a map which fixes the points of the closed unit disc. -/
theorem exists_isOpenEmbedding_ball {r : ℝ} (hr : 1 < r) :
    ∃ σ : ℂ → ℂ, IsOpenEmbedding σ ∧ EqOn σ id (closedBall 0 1) ∧ range σ ⊆ ball 0 r := by
  let k : ℂ → ℝ := fun z => (r - (r - 1) / max 1 ‖z‖) / max 1 ‖z‖
  have hm : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => one_pos.trans_le (le_max_left _ _)
  have hle : ∀ z : ℂ, (r - 1) / max 1 ‖z‖ ≤ r - 1 := fun z =>
    div_le_self (by linarith) (le_max_left _ _)
  have hk : ∀ z, 0 < k z := fun z => div_pos (by linarith [hle z]) (hm z)
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 → k z = 1 := fun z hz => by simp [k, max_eq_left hz]
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → k z * ‖z‖ = r - (r - 1) / ‖z‖ := fun z hz => by
    simp only [k, max_eq_right hz]
    exact div_mul_cancel₀ _ (by linarith)
  have hσ : ∀ z, ‖(k z : ℂ) * z‖ = k z * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_of_nonneg (hk z).le]
  have hc : Continuous k := by
    have h : Continuous fun z : ℂ => max 1 ‖z‖ := by fun_prop
    exact (continuous_const.sub (continuous_const.div h fun z => (hm z).ne')).div h
      fun z => (hm z).ne'
  -- the norm of `z` from that of its image
  let g : ℝ → ℝ := fun s => if s ≤ 1 then s else (r - 1) / (r - s)
  have hinv : ∀ z : ℂ, g (k z * ‖z‖) = ‖z‖ := fun z => by
    rcases le_or_gt ‖z‖ 1 with h | h
    · simp only [g, hin z h, one_mul, if_pos h]
    · have h1 : (r - 1) / ‖z‖ < r - 1 := div_lt_self (by linarith) h
      simp only [g, hout z h.le, if_neg (show ¬ r - (r - 1) / ‖z‖ ≤ 1 by linarith), sub_sub_cancel]
      exact div_div_cancel₀ (by linarith)
  have hinj : Function.Injective fun z : ℂ => (k z : ℂ) * z := fun z w h => by
    have h' : k z * ‖z‖ = k w * ‖w‖ := by rw [← hσ, ← hσ]; exact congrArg norm h
    have e : ‖z‖ = ‖w‖ := by rw [← hinv z, h', hinv w]
    have e' : k z = k w := by simp only [k, e]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hk w).ne') (by simpa only [e'] using h)
  refine ⟨fun z => k z * z, .of_continuous_injective_isOpenMap (by fun_prop) hinj fun U hU => ?_,
    fun z hz => ?_, ?_⟩
  · exact Complex.isOpen_image_of_continuousOn_of_injOn hU (by fun_prop) hinj.injOn
  · simp [hin z (mem_closedBall_zero_iff.1 hz)]
  · rintro _ ⟨z, rfl⟩
    rw [mem_ball_zero_iff, hσ]
    rcases le_total ‖z‖ 1 with h | h
    · rw [hin z h]
      linarith
    · rw [hout z h]
      linarith [div_pos (sub_pos.2 hr) (one_pos.trans_le h)]

end FurtherTheorems.MaximalMarkings
