/-
Dots on the right upright of a digon.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweKLR

/-!
# Dots on the right upright of a digon

Over labels `0` at the source and `2` at the target of a step, the middle of the digon of the
step and its opposite has both uprights labelled `1`. A dot on either rung is, up to the
direction of the step, a dot on the right one of these uprights, so that with the dot there the
relations of the dotted bubble and of the neck have the value `1` in both directions.

* `FoamCat.Sl2.dottedDigon_right`: the dotted bubble is `1`.
* `FoamCat.Sl2.neck_right`: the neck is cut with the coefficient `1`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {a : Step m} {ℓ : Labels m}

/-- In the middle of the digon both uprights are labelled `1`. -/
theorem exists_act_reverse (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    ∃ μ, wordAct Rung.act [.single a.reverse] (some ℓ) = some μ ∧ μ a.source = 1 ∧
      μ a.target = 1 := by
  refine ⟨Function.update (Function.update ℓ a.target 1) a.source 1, ?_, by simp,
    by simp [a.source_ne_target.symm]⟩
  simp [Rung.act, Rung.label, Rung.step, Step.source_reverse, Step.target_reverse, hs, ht]

/-- A dot on the lower rung is, up to the direction, one on the right upright of the middle. -/
theorem rightDot_lower (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] -
        (a.1 : ℤ) • foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  have hL : foamCell (some μ) [] (.rungDot a) [] ∈ foamCells (some μ) [.single a] [.single a] :=
    foamCell_mem_of_eq rfl rfl
  have hd : ∀ j, foamCell (some μ) [.single a] (.dot j) [] ∈
      foamCells (some μ) [.single a] [.single a] :=
    fun j => foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
  have h : foamCell (some μ) [] (.rungDot a) [] -
      (a.1 : ℤ) • foamCell (some μ) [.single a] (.dot a.right) [] ∈
      foamIdeal (some μ) [.single a] [.single a] := by
    rcases Int.units_eq_one_or a.1 with h | h
    · have hr : a.right = a.source := by simp [Step.source, h]
      rw [hr, h, Units.val_one, one_smul]
      exact mem_of_isotopy (.dot_source a μ rfl hμs ·) (sub_mem hL (hd _))
    · have hr : a.right = a.target := by simp [Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]
      rw [hr, h, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
      exact mem_foamIdeal (Or.inr (Or.inl (.dot_slide_target a μ rfl hμt))) (add_mem hL (hd _))
  rw [← hμ] at h
  have h' := whisk_mem_ideal (R := relations) (a := some ℓ) [] [Rung.single a.reverse] h
  rw [map_sub, map_zsmul, whisk_foamCell, whisk_foamCell] at h'
  exact h'

/-- A dot on the upper rung is, up to the direction, one on the right upright of the middle. -/
theorem rightDot_upper (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.rungDot a.reverse) [] -
        (a.1 : ℤ) • foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have hL : foamCell (some ℓ) [] (.rungDot a.reverse) [] ∈
      foamCells (some ℓ) [.single a.reverse] [.single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hd : ∀ j, foamCell (some ℓ) [] (.dot j) [.single a.reverse] ∈
      foamCells (some ℓ) [.single a.reverse] [.single a.reverse] :=
    fun j => foamCell_mem_of_eq rfl rfl
  have h : foamCell (some ℓ) [] (.rungDot a.reverse) [] -
      (a.1 : ℤ) • foamCell (some ℓ) [] (.dot a.right) [.single a.reverse] ∈
      foamIdeal (some ℓ) [.single a.reverse] [.single a.reverse] := by
    rcases Int.units_eq_one_or a.1 with h | h
    · have hr : a.right = a.reverse.target := by simp [Step.target_reverse, Step.source, h]
      rw [hr, h, Units.val_one, one_smul]
      exact mem_foamIdeal (Or.inl (.dot_target a.reverse ℓ rfl (by rw [Step.target_reverse, hs])))
        (sub_mem hL (hd _))
    · have hr : a.right = a.reverse.source := by
        simp [Step.source_reverse, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]
      rw [hr, h, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add]
      exact mem_foamIdeal
        (Or.inr (Or.inl (.dot_slide_source a.reverse ℓ rfl (by rw [Step.source_reverse, ht]))))
        (add_mem hL (hd _))
  have h' := whisk_mem_ideal (R := relations) (a := some ℓ) [Rung.single a] [] h
  rw [map_sub, map_zsmul] at h'
  erw [whisk_foamCell, whisk_foamCell] at h'
  exact h'

/-- **A bubble with a dot on its right upright is `1`.** -/
theorem dottedDigon_right (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] *
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
        foamCell (some ℓ) [] (.annihilate a) [] - 1 ∈ foamIdeal (some ℓ) [] [] := by
  have hc : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hl : foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have h₁ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.bubble_two_dot (x := some ℓ) a ℓ rfl hs ht)))
    (sub_mem (mul_mem_cells (mul_mem_cells hc hl) hn) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  rw [digonSign_eq_sign hs ht] at h₁
  have h₂ := mul_mem_ideal_of_mem_cells
    (mul_mem_ideal_of_mem_cells' hc (rightDot_lower hs ht)) hn
  have h₃ := Submodule.smul_mem _ (a.1 : ℤ) (sub_mem h₁ h₂)
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp only [h, Units.val_neg, Units.val_one, one_smul, neg_smul] at h₃ ⊢ <;>
    convert h₃ using 1 <;> noncomm_ring

/-- **A neck is cut into the two caps with a dot on their right uprights.** -/
theorem neck_right (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.create a) [] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] +
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some ℓ) [] (.annihilate a) [] * foamCell (some ℓ) [] (.create a) [] - 1 ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have hc : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hu : foamCell (some ℓ) [.single a] (.rungDot a.reverse) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hl : foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have h₁ := mem_foamIdeal (Or.inr (Or.inl (LocalRelation.neck (x := some ℓ) a ℓ rfl hs ht)))
    (sub_mem (add_mem (mul_mem_cells (mul_mem_cells hn hc) hu)
      (mul_mem_cells (mul_mem_cells hl hn) hc)) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  rw [digonSign_eq_sign hs ht] at h₁
  have h₂ := mul_mem_ideal_of_mem_cells' (mul_mem_cells hn hc) (rightDot_upper hs ht)
  have h₃ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells (rightDot_lower hs ht) hn) hc
  have h₄ := Submodule.smul_mem _ (a.1 : ℤ) (sub_mem h₁ (add_mem h₂ h₃))
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp only [h, Units.val_neg, Units.val_one, one_smul, neg_smul] at h₄ ⊢ <;>
    convert h₄ using 1 <;> noncomm_ring

end FoamCat.Sl2
