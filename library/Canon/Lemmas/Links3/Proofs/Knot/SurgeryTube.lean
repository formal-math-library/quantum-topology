import Canon.Lemmas.FurtherProofs.SurgeryFrame.Basic
import Canon.Published3.Knot.OpenTube

/-!
# Open tubes in space of period one

A proof in the library parametrises the open tubes in space by a circle of length one and writes
space as `ℝ × ℂ` (`FurtherProofs.SurgeryFrame.IsTube`).  They are the official open tubes of class
`C¹`, up to the length of the circle and linear coordinates of space.

## Main results

* `Published3.Links.SurgeryTube.isTube_iff`: the agreement.
-/

open Function Real

namespace Published3.Links.SurgeryTube

/-- A map of period one is an open tube for the proof if and only if, with the circle of length `2π`
and in any linear coordinates of space, it is an official open tube of class `C¹`. -/
theorem isTube_iff (e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) (τ : ℝ × ℂ → ℝ × ℂ) :
    FurtherProofs.SurgeryFrame.IsTube τ ↔
      IsOpenTube 1 fun p => e (τ (p.1 / (2 * π), p.2)) := by
  have hπ : 2 * π ≠ 0 := two_pi_pos.ne'
  let s : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π)⁻¹ (inv_ne_zero hπ))).prodCongr
      (.refl ℝ ℂ)
  have hs : (fun p : ℝ × ℂ => e (τ (p.1 / (2 * π), p.2))) = e ∘ τ ∘ s := rfl
  have hd : ∀ p, Injective (fderiv ℝ (e ∘ τ ∘ s) p) ↔ Injective (fderiv ℝ τ (s p)) := fun p => by
    rw [e.comp_fderiv, s.comp_right_fderiv]
    exact (e.injective.of_comp_iff _).trans (Injective.of_comp_iff' _ s.bijective)
  refine ⟨fun h => ⟨?_, fun t w => ?_, fun p => ?_, fun p p' hp => ?_⟩,
    fun h => ⟨?_, fun t z => ?_, fun p => ?_, fun p q hp => ?_⟩⟩
  · rw [hs, e.comp_contDiff_iff, s.contDiff_comp_iff]
    exact h.contDiff
  · simp only [add_div, div_self hπ, h.periodic]
  · rw [hs, hd]
    exact h.injective_fderiv _
  · obtain ⟨h1, k, hk⟩ := h.eq_imp _ _ (e.injective hp)
    refine ⟨h1, -k, ?_⟩
    simp only at hk
    field_simp at hk
    push_cast
    linarith
  · have := h.contDiff
    rwa [hs, e.comp_contDiff_iff, s.contDiff_comp_iff] at this
  · have := e.injective (h.periodic (t * (2 * π)) z)
    simpa [add_div, hπ] using this
  · have := h.injective_fderiv (s.symm p)
    rwa [hs, hd, s.apply_symm_apply] at this
  · have := h.injective (p.1 * (2 * π), p.2) (q.1 * (2 * π), q.2) (by simp [hπ, hp])
    obtain ⟨h1, k, hk⟩ := this
    refine ⟨h1, -k, ?_⟩
    rw [← sub_mul] at hk
    have := mul_right_cancel₀ hπ hk
    push_cast
    linarith

end Published3.Links.SurgeryTube
