/-
The height function of a gluing.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.FusionFieldTheory.Closed.SplittingHeight

/-!
# The height of a gluing

A gluing of two bordisms has a smooth function, regular at zero, whose sublevel and superlevel at
zero are the two pieces and which is the height on the bicollar near the seam.  So a closed
manifold which is a composite in the bordism category is one cut at a regular level.

## Main results

* `FusionFieldTheory.exists_height_of_isGluing`: the function.
-/

open scoped Manifold ContDiff
open Set Function BordismB Manifold

noncomputable section

namespace FusionFieldTheory

/-- **The height of a gluing.** -/
theorem exists_height_of_isGluing {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    ∃ f : X.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ) f x ≠ 0) ∧
      range j₁ = {x | f x ≤ 0} ∧ range j₂ = {x | 0 ≤ f x} ∧
      (∀ p : ℝ × N.carrier, |p.1| ≤ 1 → f (bicollar W₁ W₂ j₁ j₂ p) = p.1) ∧
      (∀ x, |f x| < 4) ∧
      ∀ x, |f x| < 1 → ∃ p : ℝ × N.carrier, |p.1| < 1 ∧ bicollar W₁ W₂ j₁ j₂ p = x := by
  refine exists_height_of_bicollar h.isLocalDiffeomorph_bicollar h.injective_bicollar
    (isCompact_range h.continuous_left).isClosed (isCompact_range h.continuous_right).isClosed
    h.range_union (fun p => ⟨fun hp => ?_, fun hp => ?_⟩) (fun p => ⟨fun hp => ?_, fun hp => ?_⟩) ?_
  · by_contra hlt
    obtain ⟨w, hw⟩ := hp
    rw [h.bicollar_of_nonneg (le_of_not_ge hlt)] at hw
    obtain ⟨y, -, h₂⟩ := (h.eq_iff _ _).1 hw
    have h3 := congrArg (fun q => halfLineCoord q.1) (W₂.injective_inCollar h₂)
    simp only [halfLineCoord_mk] at h3
    rw [max_eq_left (le_of_not_ge hlt), max_self] at h3
    exact hlt h3.le
  · rw [show p = (p.1, p.2) from rfl, IsGluing.bicollar_of_nonpos hp]
    exact mem_range_self _
  · by_contra hlt
    obtain ⟨w, hw⟩ := hp
    rw [IsGluing.bicollar_of_nonpos (le_of_not_ge hlt)] at hw
    obtain ⟨y, h₁, -⟩ := (h.eq_iff _ _).1 hw.symm
    have h3 := congrArg (fun q => halfLineCoord q.1) (W₁.injective_outCollar h₁)
    simp only [halfLineCoord_mk] at h3
    rw [max_eq_left (neg_nonneg.2 (le_of_not_ge hlt)), max_self] at h3
    exact hlt (neg_eq_zero.1 h3).ge
  · rw [show p = (p.1, p.2) from rfl, h.bicollar_of_nonneg hp]
    exact mem_range_self _
  · rintro x ⟨⟨w₁, rfl⟩, w₂, hw⟩
    obtain ⟨y, h₁, -⟩ := (h.eq_iff _ _).1 hw.symm
    exact ⟨(0, y), rfl, by rw [h.bicollar_zero y, h₁]⟩

end FusionFieldTheory
