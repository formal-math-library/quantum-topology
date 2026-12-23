/-
Equivalent structures have the same complexes of local changes.
-/
import Canon.FurtherTheory.LocalChange
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso

/-!
# Complexes of local changes of equivalent structures

A bijection between two kinds of structures on a set which respects their equivalences and the
relations of agreement gives isomorphic complexes of local changes.

## Main results

* `FurtherTheory.localChangeGraphIso`
* `FurtherTheory.isSimplyConnectedWith_localChangeCells_of_equiv`
-/

open Set SimpleGraph

namespace FurtherTheory

variable {S α β : Type*} {s : Setoid α} {t : Setoid β} {agree : Set S → α → α → Prop}
  {agree' : Set S → β → β → Prop} (small : Set (Set S)) {large : Set (Set S)} (e : α ≃ β)
  (he : ∀ x y, s x y ↔ t (e x) (e y)) (ha : ∀ U x y, agree U x y ↔ agree' U (e x) (e y))

/-- Equivalent structures have isomorphic graphs of local changes. -/
def localChangeGraphIso : localChangeGraph s agree small ≃g localChangeGraph t agree' small where
  toEquiv := Quotient.congr e he
  map_rel_iff' := by
    intro a b
    have key : ∀ a b : Quotient s, (∃ U ∈ small, ∃ x y : α, ⟦x⟧ = a ∧ ⟦y⟧ = b ∧ agree U x y) ↔
        ∃ U ∈ small, ∃ x y : β, ⟦x⟧ = Quotient.congr e he a ∧ ⟦y⟧ = Quotient.congr e he b ∧
          agree' U x y := by
      intro a b
      constructor
      · rintro ⟨U, hU, x, y, rfl, rfl, h⟩
        exact ⟨U, hU, e x, e y, rfl, rfl, (ha U x y).1 h⟩
      · rintro ⟨U, hU, x, y, hx, hy, h⟩
        refine ⟨U, hU, e.symm x, e.symm y, ?_, ?_, (ha U _ _).2 (by simpa using h)⟩
        · exact (Quotient.congr e he).injective ((congrArg _ (e.apply_symm_apply x)).trans hx)
        · exact (Quotient.congr e he).injective ((congrArg _ (e.apply_symm_apply y)).trans hy)
    simp only [localChangeGraph, fromRel_adj, key, ne_eq, EmbeddingLike.apply_eq_iff_eq]

include he ha in
/-- The complex of local changes of equivalent structures is simply connected if that of the
structures is. -/
theorem isSimplyConnectedWith_localChangeCells_of_equiv
    (h : IsSimplyConnectedWith (localChangeCells s agree small large)) :
    IsSimplyConnectedWith (localChangeCells t agree' small large) := by
  refine h.of_iso (localChangeGraphIso small e he ha) fun a c hc => ?_
  have hs : (c.map (localChangeGraphIso small e he ha).toHom).support =
      c.support.map (Quotient.congr e he) := Walk.support_map _ _
  rcases hc with ⟨x, x₁, x₁₂, x₂, U₁, U₂, h₁, h₂, hd, a₁, a₁', a₂, a₂', hc⟩ | ⟨U, hU, l, hl, hc⟩
  · refine .inl ⟨e x, e x₁, e x₁₂, e x₂, U₁, U₂, h₁, h₂, hd, (ha _ _ _).1 a₁, (ha _ _ _).1 a₁',
      (ha _ _ _).1 a₂, (ha _ _ _).1 a₂', ?_⟩
    rw [hs, hc]
    rfl
  · refine .inr ⟨U, hU, l.map e, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (ha _ _ _).1 (hl x hx y hy)
    · rw [hs, hc, List.map_map, List.map_map]
      rfl

end FurtherTheory
