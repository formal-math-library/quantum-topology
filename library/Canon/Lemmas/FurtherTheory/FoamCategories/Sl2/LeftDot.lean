/-
Dots on the left upright of a digon of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.DigonDots

/-!
# Dots on the left upright of a digon

Over labels `0` at the source and `2` at the target of a step, a dot on the left upright in the
middle of the digon is minus a dot on the right one, so the bubble with the dot on the left is
`-1`, in both directions.

* `FurtherTheory.BarNatan.leftDot_add_rightDot`: the two dots add up to `0`.
* `FurtherTheory.BarNatan.dottedDigon_left`: the dotted bubble is `-1`.
-/

open PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.BarNatan

variable {m : ℕ} {a : Step m} {ℓ : Labels m}

/-- In a digon on `2`, `0` the dots on the two uprights differ by a sign. -/
theorem leftDot_add_rightDot (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse] +
        foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ∈
      foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  obtain ⟨μ, hμ, hμs, hμt⟩ := exists_act_reverse hs ht
  have hL : foamCell (some μ) [] (.rungDot a) [] ∈ foamCells (some μ) [.single a] [.single a] :=
    foamCell_mem_of_eq rfl rfl
  have hd : ∀ j, foamCell (some μ) [.single a] (.dot j) [] ∈
      foamCells (some μ) [.single a] [.single a] :=
    fun j => foamCell_mem_of_eq (by simp [Piece.dom]) (by simp [Piece.cod])
  have hw : ∀ (u : List (Rung m)) {lo hi : List (Rung m)} (q : Piece m lo hi),
      whisk ℤ [] [.single a.reverse] (foamCell (some μ) u q []) =
        foamCell (some ℓ) u q [.single a.reverse] := fun u _ _ q => by
    rw [← hμ]
    simpa using whisk_foamCell (x := some ℓ) [] [Rung.single a.reverse] u q []
  have hr := rightDot_lower hs ht
  rcases Int.units_eq_one_or a.1 with e | e
  · have ht' : a.target = a.left := by simp [Step.target, e]
    have h₁ := mem_foamIdeal (Or.inr (Or.inl (LocalRelation.dot_slide_target a μ rfl hμt)))
      (add_mem hL (hd _))
    rw [ht', ← hμ] at h₁
    have h₂ := whisk_mem_ideal (R := relations) [] [Rung.single a.reverse] h₁
    rw [hμ, map_add, hw, hw] at h₂
    rw [e, Units.val_one, one_smul] at hr
    refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a.reverse]
      [.single a, .single a.reverse]) ?_).mp (sub_mem h₂ hr)
    abel
  · have hs' : a.source = a.left := by
      simp [Step.source, e, show (-1 : ℤˣ) ≠ 1 by decide]
    have h₁ := mem_of_isotopy (IsotopyRelation.dot_source a μ rfl hμs ·) (sub_mem hL (hd _))
    rw [hs', ← hμ] at h₁
    have h₂ := whisk_mem_ideal (R := relations) [] [Rung.single a.reverse] h₁
    rw [hμ, map_sub, hw, hw] at h₂
    rw [e, Units.val_neg, Units.val_one, neg_smul, one_smul] at hr
    refine (congrArg (· ∈ foamIdeal (some ℓ) [.single a, .single a.reverse]
      [.single a, .single a.reverse]) ?_).mp (sub_mem hr h₂)
    abel

/-- **A bubble with a dot on its left upright is `-1`.** -/
theorem dottedDigon_left (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell (some ℓ) [] (.create a) [] *
        foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse] *
        foamCell (some ℓ) [] (.annihilate a) [] + 1 ∈ foamIdeal (some ℓ) [] [] := by
  have h := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells'
    (foamCell_mem_of_eq (x := some ℓ) (u := []) (p := .create a) (v := [])
      (s := []) (t := [.single a, .single a.reverse]) rfl rfl)
    (leftDot_add_rightDot hs ht))
    (foamCell_mem_of_eq (x := some ℓ) (u := []) (p := .annihilate a) (v := [])
      (s := [.single a, .single a.reverse]) (t := []) rfl rfl)
  refine (congrArg (· ∈ foamIdeal (some ℓ) [] []) ?_).mp (sub_mem h (dottedDigon_right hs ht))
  noncomm_ring

end FurtherTheory.BarNatan

end
