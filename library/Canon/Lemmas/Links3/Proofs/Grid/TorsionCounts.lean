/-
Markings in rectangles and merge moves of grid diagrams.
-/
import Canon.Lemmas.Grid.Torsion.CollapsedModel
import Canon.Lemmas.Grid.Torsion.OSwitch
import Canon.Lemmas.Perm.CycleCount
import Canon.Published3.Grid.Multiplicity
import Canon.Published3.Grid.Saddle
import Canon.Published3.Grid.Symmetry

/-!
# Markings in rectangles and merge moves

The proof on torsion in grid homology counts the `O`s in a rectangle, and it switches the `O`s of
two adjacent columns on different components. The first is the sum of the official multiplicities,
the second the official merge move of the diagrams with `O` and `X` exchanged.

## Main results

* `Published3.Links.GridTorsion.rectNumO_eq_sum`
* `Published3.Links.GridTorsion.exists_isOSwitch_iff`
-/

open Equiv

namespace Published3.Links.GridTorsion

open Published3.Grid

variable {n : ℕ}

/-- **Markings in a rectangle.** The number of `O`s in the rectangle `r` with its lower left and
upper right corners at the state `x` is the sum of their official multiplicities. -/
theorem rectNumO_eq_sum (G : _root_.Grid.Diagram n) (x : Perm (Fin n)) (r : _root_.Grid.RectB n)
    (hl : x r.left = r.bottom) (hr : x r.right = r.top) :
    (G.rectNumO x r.left r.right : ℤ) = ∑ i, oMultiplicity G r.chain i := by
  simp only [_root_.Grid.Diagram.rectNumO, oMultiplicity, _root_.Grid.RectB.chain, hl, hr,
    Finset.sum_boole]

/-- With both sides on one column there is no rectangle, and no `O` is counted. -/
theorem rectNumO_self (G : _root_.Grid.Diagram n) (x : Perm (Fin n)) (a : Fin n) :
    G.rectNumO x a a = 0 := by
  simp [_root_.Grid.Diagram.rectNumO, _root_.Grid.InArc]

/-- **Switches and merge moves.** A diagram arises from another one by a switch of the `O`s of two
adjacent columns on different components exactly when the official merge move leads from the one to
the other after `O` and `X` are exchanged. -/
theorem exists_isOSwitch_iff (G G' : _root_.Grid.Diagram n) :
    (∃ j j', _root_.Grid.Diagram.IsOSwitch G G' j j') ↔ IsMerge (exchange G) (exchange G') := by
  have hcomp : ∀ i j, (exchange G).next.SameCycle i j ↔ G.comp i = G.comp j := fun i j => by
    rw [G.comp_eq_comp_iff, ← Perm.sameCycle_inv]
    exact iff_of_eq (congrArg (fun σ : Perm (Fin n) => σ.SameCycle i j) (by
      simp [_root_.Grid.Diagram.next, exchange]))
  have hnext : ∀ i j, G'.X = G.X → G'.O = G.O * swap i j →
      (exchange G').next = swap i j * (exchange G).next := fun i j hX hO => by
    simp [_root_.Grid.Diagram.next, exchange, hX, hO, mul_assoc]
  constructor
  · rintro ⟨j, j', hj, hX, hO, hne⟩
    refine ⟨⟨hX, j, j', Fin.lt_def.2 (by omega), by omega, hO⟩, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have key := Perm.card_cycles_swap_mul_of_not_sameCycle (exchange G).next
      (mt (hcomp j j').1 hne)
    rwa [← hnext j j' hX hO] at key
  · rintro ⟨⟨hX, j, j', hlt, hle, hO⟩, hc⟩
    refine ⟨j, j', by have := Fin.lt_def.1 hlt; omega, hX, hO, fun h => ?_⟩
    have key := Perm.card_cycles_swap_mul_of_sameCycle (exchange G).next ((hcomp j j').2 h) hlt.ne
    rw [← hnext j j' hX hO] at key
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
    have : Nat.card (exchange G').Component = Nat.card (exchange G).Component + 1 := key
    omega

end Published3.Links.GridTorsion
