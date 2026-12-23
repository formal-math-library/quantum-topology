import Canon.HigherFusion.Ribbon.Proofs.OrdinaryFromTurn

/-!
# The twist of the ribbon category of twisted sections

The twisted sections of a ribbon category extend its double delooping to rotated pictures.  The
twist that the full turn induces on the truncation of this delooping is the given one.

## Main results

* `HigherFusion.exists_fullTurnTwistComparisons_sectionRibbon`
-/

open CategoryTheory MonoidalCategory HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
  {θ : 𝟭 E ≅ 𝟭 E}

/-- **The twist of the twisted sections is the given one**: a braided equivalence from the
truncation to the ribbon category carries the loop of the full turn to its twist. -/
theorem exists_fullTurnTwistComparisons_sectionRibbon (h : TensorCat.IsRibbon θ)
    {C : RotatedPictureExtension}
    (hC : C = sectionRibbon θ (isEquivalence_value_of_isRibbon h)) :
    ∃ (_ : MonoidalCategory (BraidedTruncation C.Y)) (_ : BraidedCategory (BraidedTruncation C.Y))
      (φ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)) (G : BraidedTruncation C.Y ⥤ E)
      (_ : G.Braided), Nonempty (C.FullTurnTwistComparisons φ) ∧ G.IsEquivalence ∧
        TensorCat.PreservesTwist G φ θ := by
  obtain ⟨m, b, -, φ, hG, F, -, hF, -, hφ, -, ⟨e⟩, ⟨B⟩⟩ := exists_ribbon_gridValue E θ h
  have := Functor.isEquivalence_of_iso e.symm
  have hE := Functor.isEquivalence_of_comp_left F (gridValue E)
  subst hC
  let : MonoidalCategory (BraidedTruncation
    (sectionRibbon θ (isEquivalence_value_of_isRibbon h)).Y) := m
  let : BraidedCategory (BraidedTruncation
    (sectionRibbon θ (isEquivalence_value_of_isRibbon h)).Y) := b
  exact ⟨_, _, φ, gridValue E, hG,
    ⟨B, endHom_comp_of_reading (exists_gridValue_map_endHom θ _) hφ⟩, hE, hφ⟩

end HigherFusion

end
