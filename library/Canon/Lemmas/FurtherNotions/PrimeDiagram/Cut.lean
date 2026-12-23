/-
Cuts of prime codes by at most two arcs.
-/
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.Pieces

/-!
# Two arcs do not cut a prime code

The walk around a region that leaves a set of crossings along an arc comes back into it along
another arc.  So if only two arcs join a set of crossings to the remaining ones, they lie between
the same two regions; and for a prime code the set is empty or contains every crossing.

## Main results

* `FurtherNotions.PrimeDiagram.exists_return`: the arc along which a region comes back.
* `FurtherNotions.PrimeDiagram.forall_of_isPrime`: two arcs do not cut a prime code.

A code is prime if one piece at most has crossings and every arc is determined by the regions on its
right and on its left: the two conditions of `Diagram.PD.IsPrime` are written out here.
-/

open Diagram

namespace FurtherNotions.PrimeDiagram

variable {P : PD} {σ : P.Crossing → Prop}

/-- The walk around a region that leaves a set of crossings comes back: it runs along an arc, from
its far end, that leaves the set at another dart. -/
theorem exists_return {d : P.Dart} (h0 : σ d.1) (h1 : ¬ σ (P.edge d).1) :
    ∃ e : P.Dart, P.nextCorner.SameCycle d (P.edge e) ∧ σ e.1 ∧ ¬ σ (P.edge e).1 := by
  by_contra! hno
  have key : ∀ n : ℕ, ¬ σ ((P.nextCorner ^ (n + 1)) d).1 := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; exact h1
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      intro h
      refine ih ?_
      have := hno (P.edge ((P.nextCorner ^ (n + 1)) d))
        (by rw [P.edge_edge]; exact ⟨(n + 1 : ℕ), by rw [zpow_natCast]⟩) h
      rwa [P.edge_edge] at this
  refine key (orderOf P.nextCorner - 1) ?_
  rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
  exact h0

/-- **Two arcs do not cut a prime code**: a set of crossings of a prime code that at most two arcs
leave contains all crossings or none. -/
theorem forall_of_isPrime (hP : P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d)
    (h3 : ∀ d e f : P.Dart, σ d.1 → ¬ σ (P.edge d).1 → σ e.1 → ¬ σ (P.edge e).1 →
      σ f.1 → ¬ σ (P.edge f).1 → d = e ∨ d = f ∨ e = f)
    {c : P.Crossing} (hc : σ c) (c' : P.Crossing) : σ c' := by
  have hone : P.numPieces = 1 := le_antisymm hP.1 (P.numPieces_pos_iff.2 c.pos)
  induction P.reachable_of_numPieces_eq_one hone c c' with
  | refl => exact hc
  | @tail b b' _ hb ih =>
    obtain ⟨i, rfl⟩ := hb
    by_contra hd
    set d : P.Dart := (b, i)
    have hne : ∀ {x y : P.Dart}, P.nextCorner.SameCycle x (P.edge y) → x ≠ y := fun h e =>
      P.not_sameCycle_nextCorner_edge _ (e ▸ h)
    obtain ⟨e, hde, he, he'⟩ := exists_return (σ := σ) (d := d) ih hd
    obtain ⟨f, hef, hf, hf'⟩ := exists_return he he'
    obtain rfl : d = f := by
      rcases h3 d e f ih hd he he' hf hf' with h | h | h
      exacts [absurd h (hne hde), h, absurd h (hne hef)]
    have := hP.2 d (P.edge e) hde (by rw [P.edge_edge]; exact hef.symm)
    exact he' (this ▸ ih)

end FurtherNotions.PrimeDiagram
