/-
Turned vertical pieces keep a filling.
-/
import Canon.Lemmas.Knot.Filling.Phases.Push
import Canon.Lemmas.Knot.Transverse.Verticals

/-!
# Clearing a filled flat polygon

`Knot.Filling.IsFilledPath.exists_clear`: the two bends of
`Knot.IsTransPath.exists_clear_bends`, each turning less than the clearness of the filling it
acts on, keep a filled polygon.
-/

open scoped Manifold

open PolyLink

noncomputable section

namespace Knot.Filling

variable {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **A clear filled polygon.**  A flat filled transverse polygon may be replaced by a clear
filled one without changing the transverse isotopy class of the nearby links. -/
theorem IsFilledPath.exists_clear (h : IsFilledPath B γ μ C q) (hflat : IsFlat B q)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3),
      IsFilledPath B' γ' μ' C' q' ∧ IsClear B' q' ∧ NearTransverseIso q' L := by
  obtain ⟨B₁, γ₁, hB₁, hsub, hbends⟩ := h.trans.exists_clear_bends h.inj h.ne hflat
  have h₁ := h.subdivide hB₁ hsub
  obtain ⟨S, δ, hδ, hS, hclear⟩ := h₁.filled
  obtain ⟨Bm, γm, μm, Cm, qm, hqm, hbend₁, hmix₁, hbends₂⟩ := hbends δ hδ
  have hm := h₁.bend hδ hS hclear hqm hbend₁ hmix₁
  obtain ⟨S', δ', hδ', hS', hclear'⟩ := hm.filled
  obtain ⟨B', γ', μ', C', q', -, h', hbend₂, hmix₂, hc, hclass⟩ := hbends₂ δ' hδ'
  exact ⟨B', γ', μ', C', q', hm.bend hδ' hS' hclear' h' hbend₂ hmix₂, hc, hclass L hL⟩

end Knot.Filling
