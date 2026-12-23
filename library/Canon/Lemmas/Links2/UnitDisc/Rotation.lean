import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic automorphisms of the unit disc that fix the centre

By the Schwarz lemma a holomorphic map of the open unit disc into itself that fixes the centre and
has a holomorphic inverse is a rotation.
-/

open Metric Set

namespace Published2.UnitDisc

/-- A holomorphic map of the open unit disc into itself that fixes `0` and has a holomorphic left
inverse on the disc is a rotation. -/
theorem exists_eqOn_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hfm : MapsTo f (ball 0 1) (ball 0 1))
    (hgm : MapsTo g (ball 0 1) (ball 0 1)) (hgf : LeftInvOn g f (ball 0 1)) (hf0 : f 0 = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => c * z) (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0 : g 0 = 0 := by simpa [hf0] using hgf h0
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ = ‖z‖ := fun z hz => by
    refine le_antisymm ?_ ?_
    · exact Complex.norm_le_norm_of_mapsTo_ball hf
        (hfm.mono_right ball_subset_closedBall) hf0 (by simpa using hz)
    · have := Complex.norm_le_norm_of_mapsTo_ball hg
        (hgm.mono_right ball_subset_closedBall) hg0 (by simpa using hfm hz)
      rwa [hgf hz] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  obtain ⟨c, hc, h⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hf
    (R₂ := 1) (by rw [hf0]; exact hfm.mono_right ball_subset_closedBall)
    ⟨1 / 2, hhalf, by
      rw [dslope_of_ne _ (by norm_num), slope_def_field, hf0, sub_zero, sub_zero, norm_div,
        hnorm _ hhalf]
      norm_num⟩
  exact ⟨c, by simpa using hc, fun z hz => by simpa [hf0, mul_comm] using h hz⟩

end Published2.UnitDisc
