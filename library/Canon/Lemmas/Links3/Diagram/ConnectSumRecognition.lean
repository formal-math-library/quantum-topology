/-
Recognising a diagram code as the connected sum of two others.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.Iso

/-!
# Recognising connected sums

A diagram code whose crossings are those of two codes `D₁` and `D₂`, with the arcs of the two codes
except that the ends of one arc of each are joined crosswise, is the connected sum of `D₁` and `D₂`
along these two arcs, up to a relabelling.

* `Published3.iso_of_connectSum`: the criterion.
-/

open Diagram Diagram.PD

namespace Published3

/-- **Recognition of a connected sum**: the maps `k₁` and `k₂` match the crossings of `D₁` and of
`D₂` with those of `D`, together exactly once; all arcs of `D₁` and `D₂` are arcs of `D`, except the
arcs through `a` and through `b`, whose four ends are joined crosswise. -/
theorem iso_of_connectSum {D D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart} {k₁ : D₁.Crossing → D.Crossing}
    {k₂ : D₂.Crossing → D.Crossing} (h₁ : Function.Injective k₁) (h₂ : Function.Injective k₂)
    (h₁₂ : ∀ c c', k₁ c ≠ k₂ c') (hs : ∀ c, (∃ x, k₁ x = c) ∨ ∃ x, k₂ x = c)
    (e₁ : ∀ d, d ≠ a → d ≠ D₁.edge a →
      D.edge (k₁ d.1, d.2) = (k₁ (D₁.edge d).1, (D₁.edge d).2))
    (e₂ : ∀ d, d ≠ b → d ≠ D₂.edge b →
      D.edge (k₂ d.1, d.2) = (k₂ (D₂.edge d).1, (D₂.edge d).2))
    (ea : D.edge (k₁ a.1, a.2) = (k₂ (D₂.edge b).1, (D₂.edge b).2))
    (eb : D.edge (k₂ b.1, b.2) = (k₁ (D₁.edge a).1, (D₁.edge a).2))
    (o₁ : ∀ d, D.isOver (k₁ d.1, d.2) = D₁.isOver d)
    (o₂ : ∀ d, D.isOver (k₂ d.1, d.2) = D₂.isOver d) (hl : D₁.loops + D₂.loops = D.loops) :
    (D₁.connectSum a D₂ b).Iso D := by
  let k : (D₁.connectSum a D₂ b).Crossing → D.Crossing :=
    Fin.addCases (motive := fun _ => D.Crossing) k₁ k₂
  let ψ : (D₁.connectSum a D₂ b).Dart → D.Dart := fun d => (k d.1, d.2)
  have hψ₁ : ∀ d, ψ (sumInl a b d) = (k₁ d.1, d.2) := fun d =>
    Prod.ext (Fin.addCases_left (motive := fun _ => D.Crossing) d.1) rfl
  have hψ₂ : ∀ d, ψ (sumInr a b d) = (k₂ d.1, d.2) := fun d =>
    Prod.ext (Fin.addCases_right (motive := fun _ => D.Crossing) d.1) rfl
  have hk : Function.Bijective k := by
    constructor
    · intro c c' h
      rcases exists_castAdd_or_natAdd c with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases exists_castAdd_or_natAdd c' with ⟨x', rfl⟩ | ⟨x', rfl⟩ <;>
        simp only [k, Fin.addCases_left, Fin.addCases_right] at h
      · rw [h₁ h]
      · exact (h₁₂ _ _ h).elim
      · exact (h₁₂ _ _ h.symm).elim
      · rw [h₂ h]
    · intro c
      rcases hs c with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨Fin.castAdd _ x, Fin.addCases_left x⟩
      · exact ⟨Fin.natAdd _ x, Fin.addCases_right x⟩
  have hedge : ∀ d, D.edge (ψ d) = ψ ((D₁.connectSum a D₂ b).edge d) := by
    intro d
    rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · by_cases h1 : d = a
      · rw [h1, connectSum_edge_sumInl_self, hψ₁, hψ₂, ea]
      by_cases h2 : d = D₁.edge a
      · rw [h2, connectSum_edge_sumInl_edge, hψ₁, hψ₂, ← eb, D.edge_edge]
      rw [connectSum_edge_sumInl_of_ne h1 h2, hψ₁, hψ₁, e₁ d h1 h2]
    · by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, hψ₁, hψ₂, eb]
      by_cases h2 : d = D₂.edge b
      · rw [h2, connectSum_edge_sumInr_edge, hψ₁, hψ₂, ← ea, D.edge_edge]
      rw [connectSum_edge_sumInr_of_ne h1 h2, hψ₂, hψ₂, e₂ d h1 h2]
  have hover : ∀ d, D.isOver (ψ d) = (D₁.connectSum a D₂ b).isOver d := by
    intro d
    rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [connectSum_isOver_sumInl, hψ₁, o₁]
    · rw [connectSum_isOver_sumInr, hψ₂, o₂]
  exact (iso_iff _ _).2 ⟨Equiv.ofBijective k hk, fun _ => 0, hl,
    fun c i => by rw [add_zero, add_zero]; exact hedge (c, i),
    fun c i => by rw [add_zero]; exact hover (c, i)⟩

end Published3
