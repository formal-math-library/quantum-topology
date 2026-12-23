/-
The phases at the ends of the long axis of the ellipse.
-/
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.ChordGrading.ChordPlanes

/-!
# The phases at the ends of the long axis

The degree of the long axis of the ellipse is two, which is so large that the phases of the tangent
planes of the lift increase from its end to its start.

## Main result

* `KnotContact.liftPhase_longAxis_lt`
-/

open EmbeddedKahler

namespace KnotContact

/-- The phases of planes of index three increase. -/
theorem lt_of_hasMaslovDegree {Y : Set (EuclideanSpace ℂ (Fin 3))} {y : EuclideanSpace ℂ (Fin 3)}
    {Λ₀ Λ₁ : Submodule ℝ (EuclideanSpace ℂ (Fin 3))} {a₀ a₁ : ℝ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ 3) : a₀ < a₁ := by
  obtain ⟨d, e, α, he, -, hα, -, -, h6⟩ := h
  have h1 : d ≤ 3 := by simpa using he.linearIndependent.fintype_card_le_finrank
  have h2 : (d : ℝ) - 3 < ∑ j, α j := by
    rcases Nat.eq_zero_or_pos d with rfl | h2
    · simp
    · have : Nonempty (Fin d) := ⟨⟨0, h2⟩⟩
      exact (sub_nonpos.2 (by exact_mod_cast h1)).trans_lt
        (Finset.sum_pos (fun j _ => (hα j).1) Finset.univ_nonempty)
  push_cast at h6
  linarith

theorem liftPhase_longAxis_lt :
    liftPhase ellipse longAxis.finish < liftPhase ellipse longAxis.start := by
  obtain ⟨γ, θ, hθ, h, hk⟩ := ChordGrading.exists_path longAxis
    (hessian_det_ne_zero_ellipse.det_ne_zero _)
  rw [degree_longAxis] at hk
  have h1 := lt_of_hasMaslovDegree hk
  linarith [sub_liftPhase_eq hθ h]

end KnotContact
