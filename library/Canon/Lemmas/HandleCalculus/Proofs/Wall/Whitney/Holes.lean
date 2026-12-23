/-
Windings about round holes in a disc.
-/
import Canon.Lemmas.Topology.CircleMapExtension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Windings about round holes

A circle-valued map on a disc with round holes winds around the boundary as often as around all
the holes: pushing each hole out to its rim gives a map with finitely many singular points.

## Main results

* `Circle.winding_eq_sum_holes`: the sum formula.
-/

open Set Metric
open Jordan (dir)

noncomputable section

namespace Circle

/-- **A map on a disc with disjoint round holes winds around the boundary as often as around the
holes.** -/
theorem winding_eq_sum_holes {g : ℂ → Circle} {q : ℂ} {R : ℝ} (P : Finset ℂ) {ρ : ℂ → ℝ}
    (hR : 0 ≤ R) (hρ : ∀ p ∈ P, 0 < ρ p) (hball : ∀ p ∈ P, closedBall p (ρ p) ⊆ ball q R)
    (hdisj : (P : Set ℂ).PairwiseDisjoint fun p => closedBall p (ρ p))
    (hg : ContinuousOn g (closedBall q R \ ⋃ p ∈ P, ball p (ρ p))) :
    winding g q R = ∑ p ∈ P, winding g p (ρ p) := by
  classical
  let d : ℂ → ℂ → ℂ := fun p z => ((max 0 (ρ p / ‖z - p‖ - 1) : ℝ) : ℂ) * (z - p)
  let push : ℂ → ℂ := fun z => z + ∑ p ∈ P, d p z
  have hd0 : ∀ p z, z ∉ ball p (ρ p) → d p z = 0 := fun p z hz => by
    rw [mem_ball, dist_eq_norm, not_lt] at hz
    have : ρ p / ‖z - p‖ - 1 ≤ 0 := sub_nonpos.2 (div_le_one_of_le₀ hz (norm_nonneg _))
    simp [d, max_eq_left this]
  have hout : ∀ z, (∀ p ∈ P, z ∉ ball p (ρ p)) → push z = z := fun z hz => by
    simp [push, Finset.sum_eq_zero fun p hp => hd0 p z (hz p hp)]
  have huniq : ∀ p ∈ P, ∀ p' ∈ P, ∀ z ∈ closedBall p (ρ p), z ∈ closedBall p' (ρ p') → p' = p :=
    fun p hp p' hp' z hz hz' => by
      by_contra h
      exact disjoint_left.1 (hdisj hp hp' (Ne.symm h)) hz hz'
  have hmem : ∀ p ∈ P, ∀ z ∈ ball p (ρ p), z ≠ p → push z ∈ sphere p (ρ p) := by
    intro p hp z hz hne
    have hn : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hsum : push z = z + d p z := by
      refine congrArg (z + ·) (Finset.sum_eq_single p (fun p' hp' hp'p => hd0 p' z fun h =>
        hp'p (huniq p hp p' hp' z (ball_subset_closedBall hz) (ball_subset_closedBall h)))
        fun h => absurd hp h)
    rw [mem_sphere_iff_norm, hsum]
    have hz' : ‖z - p‖ < ρ p := mem_ball_iff_norm.1 hz
    have hmax : max 0 (ρ p / ‖z - p‖ - 1) = ρ p / ‖z - p‖ - 1 :=
      max_eq_right (sub_nonneg.2 ((one_le_div hn).2 hz'.le))
    have he : z + d p z - p = ((ρ p / ‖z - p‖ : ℝ) : ℂ) * (z - p) := by
      simp only [d, hmax]
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (hρ p hp) hn).le,
      div_mul_cancel₀ _ hn.ne']
  have hmaps : MapsTo push (closedBall q R \ P) (closedBall q R \ ⋃ p ∈ P, ball p (ρ p)) := by
    rintro z ⟨hz, hzP⟩
    simp only [mem_sdiff, mem_iUnion, not_exists]
    by_cases h : ∃ p ∈ P, z ∈ ball p (ρ p)
    · obtain ⟨p, hp, hzp⟩ := h
      have hs := hmem p hp z hzp fun h => hzP (h ▸ hp)
      refine ⟨ball_subset_closedBall (hball p hp (sphere_subset_closedBall hs)),
        fun p' hp' h' => ?_⟩
      obtain rfl := huniq p hp p' hp' _ (sphere_subset_closedBall hs) (ball_subset_closedBall h')
      exact (mem_ball.1 h').ne (mem_sphere.1 hs)
    · push Not at h
      rw [hout z h]
      exact ⟨hz, h⟩
  have hc : ContinuousOn push (closedBall q R \ P) := by
    refine continuousOn_id.add (continuousOn_finsetSum _ fun p hp => ?_)
    refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sup
      ((continuousOn_const.div (continuousOn_id.sub continuousOn_const).norm
        fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 fun h : z = p => hz.2 (h ▸ hp))).sub
          continuousOn_const))).mul (continuousOn_id.sub continuousOn_const)
  have hsph : ∀ p ∈ P, EqOn (g ∘ push) g (sphere p (ρ p)) := fun p hp z hz => by
    show g (push z) = g z
    rw [hout z fun p' hp' h => ?_]
    obtain rfl := huniq p hp p' hp' z (sphere_subset_closedBall hz) (ball_subset_closedBall h)
    exact (mem_ball.1 h).ne (mem_sphere.1 hz)
  have hbig : EqOn (g ∘ push) g (sphere q R) := fun z hz => by
    show g (push z) = g z
    rw [hout z fun p hp h =>
      (mem_ball.1 (hball p hp (ball_subset_closedBall h))).ne (mem_sphere.1 hz)]
  rw [← winding_congr hR hbig, winding_eq_sum P hR (hg.comp hc hmaps) hρ hball
    fun p hp p' hp' h => huniq p hp p' hp' p' h (mem_closedBall_self (hρ p' hp').le)]
  exact Finset.sum_congr rfl fun p hp => winding_congr (hρ p hp).le (hsph p hp)

end Circle
