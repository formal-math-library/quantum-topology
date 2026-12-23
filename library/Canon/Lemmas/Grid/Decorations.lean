/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Grid.Diagram

/-!
# Grid diagrams as decorated grids

## Main results

* `Grid.Diagram.exists_iff_decorations`: the decorations of the squares of a grid by which they are
  a grid diagram.
-/

open Set Function

namespace Grid.Diagram

variable {n : ℕ}

/-- **A grid diagram is a grid of squares** `(i, j)`, the column `i` and the row `j`, some with an
`O` and some with an `X`, such that every column and every row contains exactly one `O` and exactly
one `X` and no square carries both. -/
theorem exists_iff_decorations {O X : Set (Fin n × Fin n)} :
    (∃ G : Diagram n, O = {p | G.O p.1 = p.2} ∧ X = {p | G.X p.1 = p.2}) ↔
      (∀ i, (∃! j, (i, j) ∈ O) ∧ ∃! j, (i, j) ∈ X) ∧
        (∀ j, (∃! i, (i, j) ∈ O) ∧ ∃! i, (i, j) ∈ X) ∧ Disjoint O X := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    exact ⟨fun i => ⟨⟨G.O i, rfl, fun _ h => h.symm⟩, ⟨G.X i, rfl, fun _ h => h.symm⟩⟩,
      fun j => ⟨G.O.bijective.existsUnique j, G.X.bijective.existsUnique j⟩,
      disjoint_left.2 fun p h h' => G.O_ne_X p.1 (h.trans h'.symm)⟩
  · rintro ⟨hc, hr, hd⟩
    have key {S : Set (Fin n × Fin n)} (hc : ∀ i, ∃! j, (i, j) ∈ S) (hr : ∀ j, ∃! i, (i, j) ∈ S) :
        ∃ σ : Equiv.Perm (Fin n), S = {p | σ p.1 = p.2} := by
      choose f hf hu using hc
      refine ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun a b h =>
        (hr (f a)).unique (hf a) (h ▸ hf b)), ?_⟩
      ext ⟨i, j⟩
      exact ⟨fun h => (hu i j h).symm, fun h : f i = j => h ▸ hf i⟩
    obtain ⟨σ, rfl⟩ := key (fun i => (hc i).1) fun j => (hr j).1
    obtain ⟨τ, rfl⟩ := key (fun i => (hc i).2) fun j => (hr j).2
    exact ⟨⟨σ, τ, fun i h => disjoint_left.1 hd (show (i, σ i) ∈ _ from rfl) h.symm⟩, rfl, rfl⟩

end Grid.Diagram
