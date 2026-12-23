/-
Rectilinear data are moved to levelled ones.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Level
import Canon.Lemmas.Knot.RectSurface.Ordered.Step

/-!
# Ordering and levelling rectilinear data

The crossings with the horizontal curve above are removed one by one by pairs of jogs; then the
heights move linearly to a vertical plane above and a horizontal plane below
(`Knot.SpineModel.IsRectilinear.exists_levelled`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.IsRectilinear

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail}

/-- **Rectilinear data give an isotopic knot on levelled data.** -/
theorem exists_levelled (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (he : IsEmbedded g a d) : ∃ δ' d' r', IsWindow g a δ' ∧ IsRectilinear g a δ' d' r' ∧
      IsEmbedded g a d' ∧ IsLevelled g a d' r' ∧
      SpineIsotopic g a (realise g a δ d) (realise g a δ' d') := by
  induction hn : (wrongCrossings g a d r).ncard using Nat.strong_induction_on
    generalizing δ d r with
  | _ n ih =>
    by_cases ho : IsOrdered g a d r
    · obtain ⟨δ', d', hw, hd, he', hl, hi⟩ := h.exists_levelled_of_ordered hr hδ he ho
      exact ⟨δ', d', r, hw, hd, he', hl, hi⟩
    · obtain ⟨δ₁, d₁, r₁, hw₁, h₁, he₁, hlt, hi₁⟩ := h.exists_fewer_of_not_ordered hr hδ he ho
      obtain ⟨δ', d', r', hw, hd, he', hl, hi⟩ := ih _ (hn ▸ hlt) hw₁ h₁ he₁ rfl
      exact ⟨δ', d', r', hw, hd, he', hl, hi₁.trans hi⟩

end Knot.SpineModel.IsRectilinear

end
