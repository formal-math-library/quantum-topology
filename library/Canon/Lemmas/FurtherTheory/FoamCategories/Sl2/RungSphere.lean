/-
Spheres in rungs labelled 2 of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.DigonDots

/-!
# Spheres in rungs labelled `2`

A rung labelled `2` runs from an upright labelled `2` to one labelled `0`. It opens into two rungs
labelled `1`, whose dots differ by a sign. A dot on the left upright between them is one on the half
of the sphere that counts `1`.

* `FurtherTheory.BarNatan.upperDot_add_lowerDot`: the dots on the two rungs add up to `0`.
* `FurtherTheory.BarNatan.dottedRungSphere`, `FurtherTheory.BarNatan.neck_lower`: the sphere in the
  rung with a dot on the lower rung is the sign of the step, and the neck is cut with these dots.
* `FurtherTheory.BarNatan.leftDot_rung`: the dot on the left upright, by that on the lower rung.
* `FurtherTheory.BarNatan.leftDottedRungSphere`, `FurtherTheory.BarNatan.neck_leftDot`: the sphere
  with this dot is `1`, and the neck is cut with these dots.
-/

open PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.BarNatan

variable {m : ℕ} {a : Step m} {ℓ : Labels m}

/-- The first of two rungs labelled `1` along a step from `2` to `0` leaves the labels `1`, `1`. -/
theorem exists_act_single (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    ∃ μ, wordAct Rung.act [Rung.single a] (some ℓ) = some μ ∧ μ a.source = 1 := by
  refine ⟨Function.update (Function.update ℓ a.source 1) a.target 1, ?_, by
    simp [a.source_ne_target]⟩
  simp [Rung.act, Rung.label, Rung.step, hs, ht]

/-- A dot on the source upright between two equal rungs is one on the upper rung. -/
theorem upperDot_eq (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [] (.rungDot a) [.single a] -
        foamCell (some ℓ) [.single a] (.dot a.source) [.single a] ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  obtain ⟨μ, hμ, hμs⟩ := exists_act_single hs ht
  have hu : foamCell (some μ) [] (.rungDot a) [] -
      foamCell (some μ) [.single a] (.dot a.source) [] ∈
      foamIdeal (some μ) [.single a] [.single a] :=
    mem_of_isotopy (.dot_source a μ rfl hμs ·)
      (sub_mem (foamCell_mem_of_eq rfl rfl)
        (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])))
  rw [← hμ] at hu
  have hu' := whisk_mem_ideal (R := relations) (a := some ℓ) [] [Rung.single a] hu
  rw [map_sub, whisk_foamCell, whisk_foamCell] at hu'
  simp only [List.append_nil, List.nil_append, List.singleton_append] at hu'
  exact hu'

/-- Between `2` and `0` the dots on two equal rungs add up to `0`. -/
theorem upperDot_add_lowerDot (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [] (.rungDot a) [.single a] + foamCell (some ℓ) [.single a] (.rungDot a) [] ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have hl : foamCell (some ℓ) [] (.rungDot a) [] +
      foamCell (some ℓ) [] (.dot a.source) [.single a] ∈
      foamIdeal (some ℓ) [.single a] [.single a] :=
    mem_foamIdeal (Or.inr (Or.inl (.dot_slide_source a ℓ rfl hs)))
      (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  have hl' := whisk_mem_ideal (R := relations) (a := some ℓ) [Rung.single a] [] hl
  rw [map_add] at hl'
  erw [whisk_foamCell, whisk_foamCell] at hl'
  simp only [List.append_nil, List.singleton_append] at hl'
  refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a]) ?_).mp
    (add_mem (upperDot_eq hs ht) hl')
  abel

/-- A dot on the target upright between two equal rungs is one on the lower rung. -/
theorem lowerDot_eq (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [.single a] (.rungDot a) [] -
        foamCell (some ℓ) [.single a] (.dot a.target) [.single a] ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have hl : foamCell (some ℓ) [] (.rungDot a) [] - foamCell (some ℓ) [] (.dot a.target) [.single a] ∈
      foamIdeal (some ℓ) [.single a] [.single a] :=
    mem_foamIdeal (Or.inl (.dot_target a ℓ rfl ht))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  have hl' := whisk_mem_ideal (R := relations) (a := some ℓ) [Rung.single a] [] hl
  rw [map_sub] at hl'
  erw [whisk_foamCell, whisk_foamCell] at hl'
  simp only [List.append_nil] at hl'
  exact hl'

/-- The dot on the left upright between two equal rungs is, up to the direction, one on the lower
rung. -/
theorem leftDot_rung (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [.single a] (.dot a.left) [.single a] -
        (a.1 : ℤ) • foamCell (some ℓ) [.single a] (.rungDot a) [] ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  rcases Int.units_eq_one_or a.1 with h | h
  · rw [h, Units.val_one, one_smul, ← neg_sub, show a.left = a.target by simp [Step.target, h]]
    exact neg_mem (lowerDot_eq ht)
  · have hl : a.left = a.source := by simp [Step.source, h, show (-1 : ℤˣ) ≠ 1 by decide]
    rw [h, hl, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
    refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a]) ?_).mp
      (sub_mem (upperDot_add_lowerDot hs ht) (upperDot_eq hs ht))
    abel

/-- Between two equal rungs the dots on the two uprights add up to `0`. -/
theorem leftDot_add_rightDot_rung (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [.single a] (.dot a.left) [.single a] +
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a] ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have h := sub_mem (sub_mem (upperDot_add_lowerDot hs ht) (upperDot_eq hs ht)) (lowerDot_eq ht)
  refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a]) ?_).mp h
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp only [Step.source, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide, if_true, if_false] <;> abel

/-- **A sphere in a rung labelled `2` with a dot on its lower rung is the sign of the step.** -/
theorem dottedRungSphere (a : Step m) (x : Option (Labels m)) :
    foamCell x [] (.split a) [] * foamCell x [.single a] (.rungDot a) [] *
        foamCell x [] (.merge a) [] - (a.1 : ℤ) • 1 ∈ foamIdeal x [.double a] [.double a] :=
  mem_foamIdeal (Or.inr (Or.inl (LocalRelation.split_dot_merge a)))
    (sub_mem (mul_mem_cells (y := [Rung.single a, Rung.single a])
      (mul_mem_cells (y := [Rung.single a, Rung.single a]) (foamCell_mem_of_eq rfl rfl)
        (foamCell_mem_of_eq rfl rfl)) (foamCell_mem_of_eq rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- **The neck between two rungs is cut with dots on its lower rung.** -/
theorem neck_lower (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] *
          foamCell (some ℓ) [.single a] (.rungDot a) [] +
        foamCell (some ℓ) [.single a] (.rungDot a) [] *
          foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] -
        (a.1 : ℤ) • 1 ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have hms : mergeSplit (some ℓ) [] a [] ∈
      foamCells (some ℓ) [.single a, .single a] [.single a, .single a] :=
    mul_mem_cells (y := [Rung.double a]) (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  have h₁ := mem_foamIdeal (Or.inr (Or.inl (LocalRelation.neck_rungs (x := some ℓ) a)))
    (sub_mem (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) hms)
      (mul_mem_cells hms (foamCell_mem_of_eq rfl rfl)))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  have h₂ := add_mem h₁ (mul_mem_ideal_of_mem_cells' hms (upperDot_add_lowerDot hs ht))
  simp only [mergeSplit] at h₂
  convert h₂ using 1
  noncomm_ring

/-- A sphere in a rung labelled `2` with a dot on its left upright is `1`. -/
theorem leftDottedRungSphere (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [] (.split a) [] * foamCell (some ℓ) [.single a] (.dot a.left) [.single a] *
        foamCell (some ℓ) [] (.merge a) [] - 1 ∈ foamIdeal (some ℓ) [.double a] [.double a] := by
  have hc : foamCell (some ℓ) [] (.split a) [] ∈
      foamCells (some ℓ) [.double a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some ℓ) [] (.merge a) [] ∈
      foamCells (some ℓ) [.single a, .single a] [.double a] := foamCell_mem_of_eq rfl rfl
  have h₁ : _ ∈ foamIdeal (some ℓ) [.double a] [.double a] :=
    mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hc (leftDot_rung hs ht)) hn
  have h := add_mem h₁ (Submodule.smul_mem _ (a.1 : ℤ) (dottedRungSphere a (some ℓ)))
  rcases Int.units_eq_one_or a.1 with h' | h' <;>
    simp only [h', Units.val_neg, Units.val_one, one_smul, neg_smul] at h ⊢ <;>
    convert h using 1 <;> noncomm_ring

/-- The neck between two rungs is cut with dots on its left upright. -/
theorem neck_leftDot (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] *
          foamCell (some ℓ) [.single a] (.dot a.left) [.single a] +
        foamCell (some ℓ) [.single a] (.dot a.left) [.single a] *
          foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] - 1 ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have hms : mergeSplit (some ℓ) [] a [] ∈
      foamCells (some ℓ) [.single a, .single a] [.single a, .single a] :=
    mul_mem_cells (y := [Rung.double a]) (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  have h₃ : _ ∈ foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] :=
    mul_mem_ideal_of_mem_cells' hms (leftDot_rung hs ht)
  have h := add_mem (Submodule.smul_mem _ (a.1 : ℤ) (neck_lower hs ht))
    (add_mem h₃ (mul_mem_ideal_of_mem_cells (leftDot_rung hs ht) hms))
  simp only [mergeSplit] at h
  rcases Int.units_eq_one_or a.1 with h' | h' <;>
    simp only [h', Units.val_neg, Units.val_one, one_smul, neg_smul] at h ⊢ <;>
    convert h using 1 <;> noncomm_ring

end FurtherTheory.BarNatan

end
