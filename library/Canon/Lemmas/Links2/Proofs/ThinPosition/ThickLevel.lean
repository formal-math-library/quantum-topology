import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Links2.Proofs.ThinPosition.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Turn
import Canon.Published2.ThinPosition.ThickLevel

/-!
# Thick levels of knots in space and in the three-sphere

In the proofs a run of a knot of `ℝ³` in general position is an interval between two consecutive
critical heights, the lower one of minima and the upper one of maxima. The levels in the runs are
the official thick levels of the image of the knot in the three-sphere.

## Main results

* `Published2.Links.ThinPosition.isThickLevel_iff`
-/

open scoped Manifold ContDiff
open Set Function Metric Real
open Published2.ThinPosition

noncomputable section

namespace Published2.Links.ThinPosition

variable {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Near two parameters of the same point the two heights differ by a change of the parameter. -/
theorem exists_reparametrization {s a : ℝ} (h : k.toSphere 0 (2 * π * s) = k.toSphere 0 a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g s = a ∧ Canon.ThinPosition.height k.toPeriodOneKnot =
      (fun t => sphereHeight (k.toSphere 0 t)) ∘ g := by
  obtain ⟨-, n, hn⟩ := k.toSphere.injective h
  refine ⟨fun t => 2 * π * t - n * (2 * π), by fun_prop, by linarith, ?_⟩
  rw [height_eq]
  exact funext fun t => congrArg sphereHeight ((k.toSphere.periodic 0).sub_int_mul_eq n).symm

/-- The critical heights of the proofs are the official ones. -/
theorem image_height_critical :
    Canon.ThinPosition.height k.toPeriodOneKnot ''
      Canon.ThinPosition.critical k.toPeriodOneKnot =
        sphereHeight '' criticalPoints k.toSphere sphereHeight := by
  rw [← image_critical, image_image, height_eq]

/-- Parameters of critical points at the same height are parameters of the same point. -/
theorem toSphere_eq_of_height_eq (hk : IsGeneric k.toSphere sphereHeight) {s a : ℝ}
    (hs : deriv (Canon.ThinPosition.height k.toPeriodOneKnot) s = 0)
    (ha : deriv (fun t => sphereHeight (k.toSphere 0 t)) a = 0)
    (h : Canon.ThinPosition.height k.toPeriodOneKnot s = sphereHeight (k.toSphere 0 a)) :
    k.toSphere 0 (2 * π * s) = k.toSphere 0 a := by
  rw [deriv_height] at hs
  rw [height_eq] at h
  exact hk.injOn ⟨_, rfl, (mul_eq_zero.1 hs).resolve_left two_pi_pos.ne'⟩ ⟨a, rfl, ha⟩ h

/-- **Thick levels** are the levels in the runs of the proofs. -/
theorem isThickLevel_iff (t : ℝ) :
    IsThickLevel k.toSphere sphereHeight t ↔
      ∃ a b, Canon.Sutured.IsRun k.toPeriodOneKnot a b ∧ t ∈ Ioo a b := by
  have hsm : ContDiff ℝ 2 (Canon.ThinPosition.height k.toPeriodOneKnot) :=
    contDiff_infty.1 (Canon.ThinPosition.contDiff_height _) 2
  constructor
  · rintro ⟨hg, a, b, ha, hb, ht, hno⟩
    have hk := (isGeneric_iff k).2 hg
    have hpole : ∀ s, sphereHeight (k.toSphere 0 s) ∈ Ioo (-1 : ℝ) 1 := fun s => by
      have he := Canon.ThinPosition.height_eq k.toPeriodOneKnot (s / (2 * π))
      rw [height_eq] at he
      simp only [mul_div_cancel₀ s two_pi_pos.ne'] at he
      have hu : 0 < ‖k.toPeriodOneKnot.curve (s / (2 * π))‖ ^ 2 :=
        pow_pos (norm_pos_iff.2 (hk.curve_ne_zero _)) 2
      rw [he, mem_Ioo]
      constructor
      · have : 2 / (‖k.toPeriodOneKnot.curve (s / (2 * π))‖ ^ 2 + 1) < 2 := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      · have : 0 < 2 / (‖k.toPeriodOneKnot.curve (s / (2 * π))‖ ^ 2 + 1) := by positivity
        linarith
    refine ⟨_, _, ⟨hk, ht.1.trans ht.2, (hpole a).1, (hpole b).2, ?_, ?_, ?_, ?_, ?_⟩, ht⟩
    · rw [image_height_critical]
      exact ⟨_, ⟨a, rfl, ha.deriv_eq_zero⟩, rfl⟩
    · rw [image_height_critical]
      exact ⟨_, ⟨b, rfl, hb.deriv_eq_zero⟩, rfl⟩
    · rw [image_height_critical]
      rintro _ ⟨x, hx, rfl⟩
      exact hno x hx
    · intro s hs he
      obtain ⟨g, hgc, rfl, hgh⟩ := exists_reparametrization
        (toSphere_eq_of_height_eq hg hs ha.deriv_eq_zero he)
      refine lt_of_le_of_ne (NondegenerateCritical.deriv_deriv_nonneg_of_isLocalMin hsm ?_)
        (hk.simple s hs).symm
      rw [hgh]
      exact ha.comp_continuous hgc.continuousAt
    · intro s hs he
      obtain ⟨g, hgc, rfl, hgh⟩ := exists_reparametrization
        (toSphere_eq_of_height_eq hg hs hb.deriv_eq_zero he)
      refine lt_of_le_of_ne (NondegenerateCritical.deriv_deriv_nonpos_of_isLocalMax hsm ?_)
        (hk.simple s hs)
      rw [hgh]
      exact hb.comp_continuous hgc.continuousAt
  · rintro ⟨a, b, h, ht⟩
    have hH : (fun s => sphereHeight (k.toSphere 0 s)) =
        Canon.ThinPosition.height k.toPeriodOneKnot ∘ fun s => s / (2 * π) := by
      rw [height_eq]
      exact funext fun s => by simp only [comp_apply, mul_div_cancel₀ s two_pi_pos.ne']
    have hc : Continuous fun s : ℝ => s / (2 * π) := by fun_prop
    have hv : ∀ s, sphereHeight (k.toSphere 0 (2 * π * s)) =
        Canon.ThinPosition.height k.toPeriodOneKnot s := fun s => by rw [height_eq]
    have he : ∀ s : ℝ, 2 * π * s / (2 * π) = s := fun s => mul_div_cancel_left₀ s two_pi_pos.ne'
    obtain ⟨s, hs, rfl⟩ := h.mem_left
    obtain ⟨u, hu, rfl⟩ := h.mem_right
    refine ⟨(isGeneric_iff k).1 h.generic, 2 * π * s, 2 * π * u, ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [hH]
      refine IsLocalMin.comp_continuous ?_ hc.continuousAt
      rw [he]
      exact isLocalMin_of_deriv_deriv_pos (h.second_left s hs.2 rfl) hs.2
        hsm.continuous.continuousAt
    · rw [hH]
      refine IsLocalMax.comp_continuous ?_ hc.continuousAt
      rw [he]
      exact isLocalMax_of_deriv_deriv_neg (h.second_right u hu.2 rfl) hu.2
        hsm.continuous.continuousAt
    · rwa [hv, hv]
    · rw [hv, hv]
      exact h.notMem _ (image_height_critical.superset (mem_image_of_mem _ hx))

end Published2.Links.ThinPosition

end
