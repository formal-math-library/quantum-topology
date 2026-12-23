/-
Cutting two spaces at a height and pasting their parts crosswise.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.Real

/-!
# Pasting crosswise

Two spaces are cut at the height zero, and their lower and upper parts are pasted crosswise to two
other spaces.  All four spaces have heights, and their parts below `1` and above `-1` are shared.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLowerPart`: two spaces share the part below `1`.
* `FurtherProofs.InstantonKnot.IsPasting`: four spaces which consist of the same parts.

## Main result

* `FurtherProofs.InstantonKnot.IsPasting.apply_eq`: both ways from the first to the second space
  agree on the neck.
-/

open Set

namespace FurtherProofs.InstantonKnot

variable {N₁ N₂ N₃ N₄ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂] [TopologicalSpace N₃]
  [TopologicalSpace N₄]

/-- The map `j` identifies the parts of two spaces where the height is less than one. -/
structure IsLowerPart (j : OpenPartialHomeomorph N₁ N₃) (h₁ : N₁ → ℝ) (h₃ : N₃ → ℝ) : Prop where
  source_eq : j.source = {x | h₁ x < 1}
  target_eq : j.target = {y | h₃ y < 1}
  apply_eq (x : N₁) : h₁ x < 1 → h₃ (j x) = h₁ x

namespace IsLowerPart

variable {j : OpenPartialHomeomorph N₁ N₃} {h₁ : N₁ → ℝ} {h₃ : N₃ → ℝ} (h : IsLowerPart j h₁ h₃)
include h

theorem symm : IsLowerPart j.symm h₃ h₁ where
  source_eq := h.target_eq
  target_eq := h.source_eq
  apply_eq y hy := by
    have hy' : y ∈ j.target := by rwa [h.target_eq]
    have h1 : h₁ (j.symm y) < 1 := by
      have := j.map_target hy'
      rwa [h.source_eq] at this
    rw [← h.apply_eq _ h1, j.right_inv hy']

end IsLowerPart

/-- The lower part of the first space is that of the third one, and its upper part is that of the
fourth one.  The lower part of the second space is that of the fourth one, and its upper part is
that of the third one. -/
structure IsPasting (h₁ : N₁ → ℝ) (h₂ : N₂ → ℝ) (h₃ : N₃ → ℝ) (h₄ : N₄ → ℝ)
    (lower₁₃ : OpenPartialHomeomorph N₁ N₃) (lower₂₄ : OpenPartialHomeomorph N₂ N₄)
    (upper₁₄ : OpenPartialHomeomorph N₁ N₄) (upper₂₃ : OpenPartialHomeomorph N₂ N₃) : Prop where
  isLowerPart₁₃ : IsLowerPart lower₁₃ h₁ h₃
  isLowerPart₂₄ : IsLowerPart lower₂₄ h₂ h₄
  isLowerPart₁₄ : IsLowerPart upper₁₄ (fun x => -h₁ x) fun x => -h₄ x
  isLowerPart₂₃ : IsLowerPart upper₂₃ (fun x => -h₂ x) fun x => -h₃ x
  eq_iff (x : N₁) (y : N₂) : |h₁ x| < 1 → |h₂ y| < 1 →
    (lower₁₃ x = upper₂₃ y ↔ upper₁₄ x = lower₂₄ y)

namespace IsPasting

variable {h₁ : N₁ → ℝ} {h₂ : N₂ → ℝ} {h₃ : N₃ → ℝ} {h₄ : N₄ → ℝ}
  {lower₁₃ : OpenPartialHomeomorph N₁ N₃} {lower₂₄ : OpenPartialHomeomorph N₂ N₄}
  {upper₁₄ : OpenPartialHomeomorph N₁ N₄} {upper₂₃ : OpenPartialHomeomorph N₂ N₃}
  (h : IsPasting h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)
include h

/-- The two spaces in the other order. -/
theorem swap : IsPasting h₂ h₁ h₄ h₃ lower₂₄ lower₁₃ upper₂₃ upper₁₄ where
  isLowerPart₁₃ := h.isLowerPart₂₄
  isLowerPart₂₄ := h.isLowerPart₁₃
  isLowerPart₁₄ := h.isLowerPart₂₃
  isLowerPart₂₃ := h.isLowerPart₁₄
  eq_iff y x hy hx := by rw [eq_comm, ← h.eq_iff x y hx hy, eq_comm]

/-- The pasted spaces consist of the parts of the two given ones in the same way. -/
theorem turn : IsPasting h₃ h₄ h₁ h₂ lower₁₃.symm lower₂₄.symm upper₂₃.symm upper₁₄.symm where
  isLowerPart₁₃ := h.isLowerPart₁₃.symm
  isLowerPart₂₄ := h.isLowerPart₂₄.symm
  isLowerPart₁₄ := h.isLowerPart₂₃.symm
  isLowerPart₂₃ := h.isLowerPart₁₄.symm
  eq_iff x y hx hy := by
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have e1 : lower₁₃ (lower₁₃.symm x) = x :=
      lower₁₃.right_inv (by rw [h.isLowerPart₁₃.target_eq]; exact hx2)
    have e2 : upper₁₄ (upper₁₄.symm y) = y :=
      upper₁₄.right_inv (by rw [h.isLowerPart₁₄.target_eq]; exact neg_lt.1 hy1)
    have e3 : upper₂₃ (upper₂₃.symm x) = x :=
      upper₂₃.right_inv (by rw [h.isLowerPart₂₃.target_eq]; exact neg_lt.1 hx1)
    have e4 : lower₂₄ (lower₂₄.symm y) = y :=
      lower₂₄.right_inv (by rw [h.isLowerPart₂₄.target_eq]; exact hy2)
    have d1 : h₁ (lower₁₃.symm x) = h₃ x := h.isLowerPart₁₃.symm.apply_eq x hx2
    have d2 : h₁ (upper₁₄.symm y) = h₄ y :=
      neg_injective (h.isLowerPart₁₄.symm.apply_eq y (neg_lt.1 hy1))
    have d3 : h₂ (upper₂₃.symm x) = h₃ x :=
      neg_injective (h.isLowerPart₂₃.symm.apply_eq x (neg_lt.1 hx1))
    have d4 : h₂ (lower₂₄.symm y) = h₄ y := h.isLowerPart₂₄.symm.apply_eq y hy2
    constructor
    · intro he
      have h1 := (h.eq_iff (lower₁₃.symm x) (upper₂₃.symm x) (by rwa [d1]) (by rwa [d3])).1
        (by rw [e1, e3])
      rw [he, e2] at h1
      rw [h1, lower₂₄.left_inv]
      rw [h.isLowerPart₂₄.source_eq]
      exact d3.trans_lt hx2
    · intro he
      have h1 := (h.eq_iff (upper₁₄.symm y) (lower₂₄.symm y) (by rwa [d2]) (by rwa [d4])).2
        (by rw [e2, e4])
      rw [← he, e3] at h1
      rw [← h1, lower₁₃.left_inv]
      rw [h.isLowerPart₁₃.source_eq]
      exact d2.trans_lt hy2

/-- **Both ways over the neck agree.** -/
theorem apply_eq {y : N₂} (hy : |h₂ y| < 1) :
    lower₁₃.symm (upper₂₃ y) = upper₁₄.symm (lower₂₄ y) := by
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have d1 : h₃ (upper₂₃ y) = h₂ y := neg_injective (h.isLowerPart₂₃.apply_eq y (neg_lt.1 hy1))
  have d2 : h₄ (lower₂₄ y) = h₂ y := h.isLowerPart₂₄.apply_eq y hy2
  refine (h.turn.eq_iff (upper₂₃ y) (lower₂₄ y) (by rwa [d1]) (by rwa [d2])).2 ?_
  rw [upper₂₃.left_inv, lower₂₄.left_inv]
  · rwa [h.isLowerPart₂₄.source_eq]
  · rw [h.isLowerPart₂₃.source_eq]
    exact neg_lt.1 hy1

end IsPasting

end FurtherProofs.InstantonKnot
