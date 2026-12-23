/-
The generators of the middle filling are those of the other two.
-/
import Canon.Lemmas.FloerAnalysis.HS.Windows

/-!
# The generators of the surgery triangle

Every crossing of a lower circle with the middle family lies in the window of one coarse crossing,
on a core, on the meridian or on the longitude, and every window has one.  A middle generator
takes one crossing over each core and one over an axis, so it comes from a generator of the cores
with the meridian or from one of the third family, in the same windows, and the windows tell the
middle generators apart.
-/

open scoped Manifold
open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FloerAnalysis.HS (windowCount)

/-- An angle that is counted has a turn in the window. -/
theorem exists_turn_of_windowCount_ne_zero {θ₁ θ₂ x : ℝ} (h : θ₁ ≤ θ₂)
    (hx : windowCount θ₁ θ₂ x ≠ 0) : ∃ m : ℤ, x + m * (2 * Real.pi) ∈ Ico θ₁ θ₂ := by
  refine ⟨-toIcoDiv Real.two_pi_pos θ₁ x, ?_⟩
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos θ₁ x
  have e : x + ((-toIcoDiv Real.two_pi_pos θ₁ x : ℤ) : ℝ) * (2 * Real.pi) =
      toIcoMod Real.two_pi_pos θ₁ x := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  refine ⟨hmod.1, ?_⟩
  by_contra hge
  have h0 := HS.windowCount_eq_zero h ⟨le_of_not_gt hge, hmod.2⟩
  rw [← e, HS.windowCount_add_int_mul] at h0
  exact hx h0

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
