/-
Staircases keep a filling.
-/
import Canon.Lemmas.Knot.Filling.Phases.Push
import Canon.Lemmas.Knot.Transverse.Staircase

/-!
# Flattening a filled polygon

`Knot.Filling.IsFilledPath.exists_flat`: the staircases of `Knot.IsTransPath.exists_stairs`, with
bends that turn less than the clearness of the filling, keep a filled polygon.
-/

open scoped Manifold

open PolyLink

noncomputable section

namespace Knot.Filling

variable {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **Flattening.**  A filled transverse polygon may be replaced by a flat filled one without
changing the transverse isotopy class of the nearby links. -/
theorem IsFilledPath.exists_flat (h : IsFilledPath B γ μ C q) {L : Link (𝓡 3) R3 n}
    (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3),
      IsFilledPath B' γ' μ' C' q' ∧ IsFlat B' q' ∧ NearTransverseIso q' L := by
  obtain ⟨B₁, γ₁, hB₁, hsub, hstairs⟩ := h.trans.exists_stairs h.inj
  have h₁ := h.subdivide hB₁ hsub
  obtain ⟨S, δ, hδ, hS, hclear⟩ := h₁.filled
  obtain ⟨B', γ', μ', C', q', h', hbend, hmix, hflat, hclass⟩ := hstairs δ hδ
  exact ⟨B', γ', μ', C', q', h₁.bend hδ hS hclear h' hbend hmix, hflat, hclass L hL⟩

end Knot.Filling
