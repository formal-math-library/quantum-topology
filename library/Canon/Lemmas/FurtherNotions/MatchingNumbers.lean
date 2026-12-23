/-
Numbers of perfect matchings of snake graphs.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBand
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum

/-!
# Numbers of perfect matchings

Every snake graph has at least two perfect matchings. In the annulus with one mark on each boundary
circle a path turns alternately to the left and to the right, so the snake graph of a path with four
crossings has eight.

## Main results

* `FurtherNotions.two_le_card_perfectMatchings`: there are at least two.
* `FurtherNotions.card_perfectMatchings_annulus`: four crossings in the annulus.
-/

open Cluster.Farey MarkedSurface

noncomputable section

namespace FurtherNotions

/-- Every snake graph has at least two perfect matchings. -/
theorem two_le_card_perfectMatchings {Δ ι E : Type*} {side : Δ → Fin 3 → ι ⊕ E} {d : ℕ} (hd : 0 < d)
    (q : CrossingPath side d) : 2 ≤ q.perfectMatchings.card := by
  have key : ∀ l g, 1 ≤ (stripPaths l g).length := fun l => by
    induction l with
    | nil => simp [stripPaths]
    | cons b l ih =>
      intro g
      have h := ih g
      have h' := ih false
      unfold stripPaths
      split_ifs <;> simp <;> omega
  rw [Finset.card_eq_sum_ones, q.sum_perfectMatchings hd]
  have h := key q.turnBits false
  have h' := key q.turnBits true
  simp only [CrossingPath.heightLists, List.map_const', List.sum_replicate, List.length_append,
    List.length_map, smul_eq_mul, mul_one]
  omega

set_option synthInstance.maxSize 1000 in
/-- In the annulus a snake graph with four tiles has eight perfect matchings. -/
theorem card_perfectMatchings_annulus (q : CrossingPath AnnulusBand.sides 4) :
    q.perfectMatchings.card = 8 := by
  -- the ways through two triangles in a row turn to different sides
  have key : ∀ f f' : Fin 2, ∀ n x n' x' : Fin 3,
      (∃ l, AnnulusBand.sides f n = Sum.inl l) → (∃ l, AnnulusBand.sides f x = Sum.inl l ∧
        AnnulusBand.sides f' n' = Sum.inl l) → (∃ l, AnnulusBand.sides f' x' = Sum.inl l) →
      n ≠ x → n' ≠ x' → (f, x) ≠ (f', n') →
        decide (x' ≠ n' + 1) = !decide (x ≠ n + 1) := by
    unfold AnnulusBand.sides
    decide +kernel
  have h1 := key (q.face 1) (q.face 2) (q.entry 0) (q.exit 1) (q.entry 1) (q.exit 2)
    ⟨_, q.side_entry 0⟩ ⟨_, q.side_exit 1, q.side_entry 1⟩ ⟨_, q.side_exit 2⟩
    (q.entry_ne_exit 0 1 rfl) (q.entry_ne_exit 1 2 rfl) (q.exit_ne_entry 1)
  have h2 := key (q.face 2) (q.face 3) (q.entry 1) (q.exit 2) (q.entry 2) (q.exit 3)
    ⟨_, q.side_entry 1⟩ ⟨_, q.side_exit 2, q.side_entry 2⟩ ⟨_, q.side_exit 3⟩
    (q.entry_ne_exit 1 2 rfl) (q.entry_ne_exit 2 3 rfl) (q.exit_ne_entry 2)
  have hbits : ∃ a, q.turnBits = [a, !a, a] :=
    ⟨decide (q.exit 1 ≠ q.entry 0 + 1), by
      change [decide (q.exit 1 ≠ q.entry 0 + 1), decide (q.exit 2 ≠ q.entry 1 + 1),
        decide (q.exit 3 ≠ q.entry 2 + 1)] = _
      rw [h2, h1, Bool.not_not]⟩
  obtain ⟨a, ha⟩ := hbits
  rw [Finset.card_eq_sum_ones, q.sum_perfectMatchings four_pos]
  cases a <;> simp [CrossingPath.heightLists, ha, stripPaths]

end FurtherNotions

end
