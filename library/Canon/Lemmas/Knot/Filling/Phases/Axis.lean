/-
Sliding over the axis keeps a filling.
-/
import Canon.Lemmas.Knot.Filling.Phases.Push
import Canon.Lemmas.Knot.Transverse.AxisSlide

/-!
# Sliding a filled clear polygon over the axis

`Knot.Filling.IsFilledPath.exists_counterclockwise`: the bends of
`Knot.IsTransPath.exists_axis_bends` have no clockwise edges, and keep a filling.
-/

open scoped Manifold

open PolyLink

noncomputable section

namespace Knot.Filling

variable {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **Counterclockwise edges.**  A clear filled transverse polygon may be replaced by a filled
one with counterclockwise edges, without changing the transverse isotopy class of the nearby
links. -/
theorem IsFilledPath.exists_counterclockwise (h : IsFilledPath B γ μ C q) (hclear : IsClear B q)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3) (S : Set (ℂ × ℂ)),
      IsTransPath B' γ' μ' C' q' ∧
      (∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B' i) a b → 0 < cross2 (q' i a) (q' i b)) ∧
      IsFilling (pathEdges B' q') S ∧ NearTransverseIso q' L := by
  obtain ⟨γ₀, hγ₀, hB⟩ : ∃ γ₀, 0 < γ₀ ∧ ∀ i, IsBreakSet (B i) γ₀ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, one_pos, fun i => i.elim0⟩
    · exact ⟨γ, (h.trans.breaks ⟨0, hn⟩).pos, h.trans.breaks⟩
  have h₀ := h.subdivide hB fun _ => subset_rfl
  obtain ⟨B₁, γ₁, hB₁, hsub, B', γ', μ', C', q', h', hbend, hmix, hpos, hclass⟩ :=
    h₀.trans.exists_axis_bends hγ₀ h.inj h.ne hclear
  have h₁ := h₀.subdivide hB₁ hsub
  obtain ⟨S, δ, hδ, hS, hclear₁⟩ := h₁.filled
  obtain ⟨S', -, -, hS', -⟩ := (h₁.bend hδ hS hclear₁ h' (hbend δ) hmix).filled
  exact ⟨B', γ', μ', C', q', S', h', hmix.injective, hpos, hS', hclass L hL⟩

end Knot.Filling
