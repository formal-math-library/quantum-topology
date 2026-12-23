/-
The values of dotted digons in a sheet labelled 2, the parameter being free.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.LeftDot
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.RungAdjunction
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses

/-!
# Dotted digons in a sheet labelled `2`

Over labels `0` at the source and `2` at the target of a step, the middle of the digon of the step
and its opposite has both uprights labelled `1`.

* `FurtherTheory.FreeFoam.rightDot_sq`: two dots on the right upright are the parameter.
* `FurtherTheory.FreeFoam.digon_leftDot_rightDot`: a dot on each upright gives `0`.
* `FurtherTheory.FreeFoam.digon_threeDots`: three dots on the right upright give the parameter.
* `FurtherTheory.FreeFoam.digon_handle`: the two saddles between the uprights are twice a dot.
-/

open PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory.BarNatan

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {a : Step m} {ℓ : Labels m}

/-- Two dots on the right upright of the digon are the parameter. -/
theorem rightDot_sq (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] -
      foamCell (some ℓ) [] .param [.single a, .single a.reverse] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  have hr : μ a.right = 1 := by
    rcases Int.units_eq_one_or a.1 with h | h
    · rwa [show a.right = a.source by simp [Step.source, h]]
    · rwa [show a.right = a.target by simp [Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]]
  have h₁ := whisk_mem_ideal (R := relations) (a := some ℓ) [.single a] [.single a.reverse]
    (dot_sq (y := wordAct Rung.act [Rung.single a.reverse] (some ℓ)) a.right hμ hr)
  have h₂ := whisk_mem_ideal (R := relations) (a := some ℓ) [] [.single a.reverse]
    (mem_of_isotopy (x := wordAct Rung.act [Rung.single a.reverse] (some ℓ))
      (.param_past (.single a) ·)
      (sub_mem (foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod]))
        (foamCell_mem_of_eq rfl rfl)))
  rw [map_sub, map_mul, whisk_foamCell, whisk_foamCell] at h₁
  rw [map_sub, whisk_foamCell, whisk_foamCell] at h₂
  refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a.reverse]
    [.single a, .single a.reverse]) ?_).mp (add_mem h₁ h₂)
  exact sub_add_sub_cancel _ _ _

/-- A bubble with two dots on its right upright vanishes. -/
theorem digon_twoDots (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse]) *
        foamCell (some ℓ) [] (.annihilate a) [] ∈ foamIdeal (some ℓ) [] [] := by
  have hact : wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = some ℓ :=
    wordAct_digon (by simp [ht]) (by simp [hs])
  have hC : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hP : foamCell (some ℓ) [] .param [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
    foamCell_mem_of_eq rfl rfl
  have h₁ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC (rightDot_sq hs ht)) hA
  have h₂ := mul_mem_ideal_of_mem_cells' hC (param_interchange hA)
  have h₃ := mul_mem_ideal_of_mem_cells (mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.bubble_two (x := some ℓ) a ℓ rfl hs ht))) (mul_mem_cells hC hA)) hP
  refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp (add_mem (add_mem h₁ h₂) h₃)
  noncomm_ring

/-- A bubble with a dot on each upright vanishes. -/
theorem digon_leftDot_rightDot (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse]) *
        foamCell (some ℓ) [] (.annihilate a) [] ∈ foamIdeal (some ℓ) [] [] := by
  have hC : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hR : foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have h := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC
    (mul_mem_ideal_of_mem_cells (leftDot_add_rightDot hs ht) hR)) hA
  refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp (sub_mem h (digon_twoDots hs ht))
  noncomm_ring

/-- A bubble with three dots on its right upright is the parameter. -/
theorem digon_threeDots (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse]) *
        foamCell (some ℓ) [] (.annihilate a) [] - foamCell (some ℓ) [] .param [] ∈
      foamIdeal (some ℓ) [] [] := by
  have hact : wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = some ℓ :=
    wordAct_digon (by simp [ht]) (by simp [hs])
  have hC : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hR : foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hP : foamCell (some ℓ) [] .param [] ∈ foamCells (some ℓ) ([] : List (Rung m)) [] :=
    foamCell_mem_of_eq rfl rfl
  have h₁ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC
    (mul_mem_ideal_of_mem_cells (rightDot_sq hs ht) hR)) hA
  have h₂ := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC
    (param_interchange hR)) hA
  have h₃ := mul_mem_ideal_of_mem_cells' (mul_mem_cells hC hR) (param_interchange hA)
  have h₄ := mul_mem_ideal_of_mem_cells (dottedDigon_right hs ht) hP
  refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp
    (add_mem (add_mem (add_mem h₁ h₂) h₃) h₄)
  noncomm_ring

/-- The two saddles between the uprights of the digon, which join them by a handle, are twice a
dot on the right one. -/
theorem digon_handle (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.create a) [.single a.reverse] *
        foamCell (some ℓ) [.single a] (.annihilate a) [.single a.reverse] -
      (2 : ℤ) • foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  have hd : ∀ j, foamCell (some μ) [] (.dot j) [] ∈ foamCells (some μ) [] [] :=
    fun j => foamCell_mem_cells [] (.dot j) []
  have h₁ := mem_foamIdeal (Or.inr (Or.inl
    (LocalRelation.saddle (x := some μ) a μ rfl hμs hμt)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (hd _) (hd _)))
  rw [← hμ] at h₁
  have w₁ := whisk_mem_ideal (R := relations) (a := some ℓ) [Rung.single a]
    [Rung.single a.reverse] h₁
  simp only [map_sub, map_mul, whisk_foamCell, List.nil_append, List.append_nil] at w₁
  refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a.reverse]
    [.single a, .single a.reverse]) ?_).mp (sub_mem w₁ (leftDot_add_rightDot hs ht))
  rw [two_smul]
  abel

/-- The digon with a second digon between its uprights. -/
theorem wordAct_digon_digon (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    wordAct Rung.act [.single a, .single a, .single a.reverse, .single a.reverse] (some ℓ) =
      some ℓ := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  have h : wordAct Rung.act [.single a, .single a.reverse] (some μ) = some μ :=
    wordAct_digon (by simp [hμt]) (by simp [hμs])
  exact (congrArg (wordAct Rung.act [.single a]) ((congrArg (wordAct Rung.act
    [.single a, .single a.reverse]) hμ).trans (h.trans hμ.symm))).trans
      (wordAct_digon (by simp [ht]) (by simp [hs]))

/-- The saddle that splits the digon has degree `1`. -/
theorem split_mem_cellsDeg (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.create a) [.single a.reverse] ∈ cellsDeg (some ℓ)
      [.single a, .single a.reverse]
      [.single a, .single a, .single a.reverse, .single a.reverse] 1 := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : μ = ν := Option.some.inj (hμ.symm.trans hν)
  simp [degree_create, hμs, hμt]

/-- The saddle that joins the two digons has degree `1`. -/
theorem join_mem_cellsDeg (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.annihilate a) [.single a.reverse] ∈ cellsDeg (some ℓ)
      [.single a, .single a, .single a.reverse, .single a.reverse]
      [.single a, .single a.reverse] 1 := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  refine foamCell_mem_cellsDeg rfl rfl fun ν hν => ?_
  obtain rfl : μ = ν := Option.some.inj (hμ.symm.trans hν)
  simp [degree_annihilate, hμs, hμt]

end FurtherTheory.FreeFoam
