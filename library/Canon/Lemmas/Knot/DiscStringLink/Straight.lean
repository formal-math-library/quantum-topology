import Canon.Knot.DiscStringLink

/-!
# Vertical strings

A string of a string link stays over its end points exactly when its image is the vertical segment
between them.

## Main results

* `DiscStringLink.isStraight_iff_image_curve`
-/

open Set

noncomputable section

namespace DiscStringLink

variable {n : ℕ} {p : Fin n ↪ openDisc} {γ : DiscStringLink p} {i : Fin n}

/-- **A string is straight** exactly when it is the vertical segment `{p i} × [0, 1]`. -/
theorem isStraight_iff_image_curve :
    γ.IsStraight i ↔ γ.curve i '' Icc 0 1 = {(p i : ℂ)} ×ˢ Icc 0 1 := by
  have h0 : γ.height i 0 = 0 := γ.height_of_nonpos i le_rfl
  have h1 : γ.height i 1 = 1 := γ.height_of_one_le i le_rfl
  refine ⟨fun h => subset_antisymm ?_ ?_, fun h s => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h s, hs.1.eq_or_lt.elim (fun e => e ▸ h0.ge) fun h' => (γ.height_pos i h').le,
      γ.height_le_one i hs.2⟩
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [← h0, ← h1] at ht
    obtain ⟨s, hs, e⟩ :=
      intermediate_value_Icc zero_le_one (γ.contDiff_height i).continuous.continuousOn ht
    exact ⟨s, hs, Prod.ext ((h s).trans hz.symm) e⟩
  · by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (h.subset ⟨s, hs, rfl⟩).1
    · rw [mem_Icc, not_and_or, not_le, not_le] at hs
      exact congrArg Subtype.val (hs.elim (fun h' => γ.strand_of_nonpos i h'.le) fun h' =>
        γ.strand_of_one_le i h'.le)

end DiscStringLink
