import Canon.Lemmas.Grid.Transpose
import Canon.Lemmas.Links3.Proofs.Grid.Decorations
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Splitting

/-!
# Sequences of grid moves

The moves `Canon.GridMove` differ from the official ones, `Grid.Diagram.Move`: a cyclic permutation
moves one line only, a commutation may also exchange the last line and the first one, and the new
column of a stabilization stands next to a decoration of the row that is split.  Two diagrams are
joined by a sequence of moves of the one kind exactly when they are by one of the other kind.

## Main results

* `Published3.Links.GridMoveSequences.isStabilization_iff`: the official stabilizations.
* `Published3.Links.GridMoveSequences.moveReachable_iff`: diagrams joined by grid moves.
-/

namespace Published3.Links.GridMoveSequences

open Relation

variable {n m : ℕ}

/-- The official stabilizations of a grid diagram are the splittings of a row with the new column
anywhere. -/
theorem isStabilization_iff (G : Canon.GridDiagram n) (H : Canon.GridDiagram (n + 1)) :
    (gridDiagram G).IsStabilization (gridDiagram H) ↔ ∃ j c p q, G.IsSplitting H j c p q := by
  constructor
  · rintro ⟨j, c, q, p, h, hO, hX, hp, hq⟩
    have h' := h.symm.imp And.symm And.symm
    exact ⟨j, c, p, q, h', hp, hq, fun i =>
      ⟨(hO i).trans (Grid.Diagram.splitRow_eq_succAbove_of_split h _),
        (hX i).trans (Grid.Diagram.splitRow_eq_succAbove_of_split h' _)⟩⟩
  · rintro ⟨j, c, p, q, h, hp, hq, hi⟩
    have h' := h.symm.imp And.symm And.symm
    exact ⟨j, c, q, p, h', fun i =>
      (hi i).1.trans (Grid.Diagram.splitRow_eq_succAbove_of_split h' _).symm, fun i =>
      (hi i).2.trans (Grid.Diagram.splitRow_eq_succAbove_of_split h _).symm, hp, hq⟩

/-- Cyclic permutations can be undone by cyclic permutations. -/
theorem isCyclicPermutation_symm {G G' : Grid.Diagram n} (h : G.IsCyclicPermutation G') :
    G'.IsCyclicPermutation G := by
  obtain ⟨a, b, hO, hX⟩ := h
  have : NeZero n := ⟨fun h => (h ▸ a).elim0⟩
  have key {P P' : Equiv.Perm (Fin n)} (h : P' = finCycle a * P * finCycle b) :
      P = finCycle (-a) * P' * finCycle (-b) := by
    ext i
    simp [h, finCycle_apply]
  exact ⟨-a, -b, key hO, key hX⟩

/-- An official cyclic permutation is a sequence of grid moves. -/
theorem moveReachable_of_isCyclicPermutation {G H : Canon.GridDiagram n}
    (h : (gridDiagram G).IsCyclicPermutation (gridDiagram H)) : G.MoveReachable H := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.pos.ne'
  let f (a b : Fin (n + 1)) : Canon.GridDiagram (n + 1) :=
    (gridDiagramEquiv G.pos).symm (gridShift a b (gridDiagram G))
  have hrow (a b : Fin (n + 1)) : (f a b).IsCyclicShift (f (a + 1) b) :=
    have h (P : Equiv.Perm (Fin (n + 1))) : finCycle (a + 1) * P * finCycle b =
        finRotate (n + 1) * (finCycle a * P * finCycle b) := by ext i; simp [add_assoc]
    .inl ⟨h _, h _⟩
  have hcol (a b : Fin (n + 1)) : (f a b).IsCyclicShift (f a (b + 1)) :=
    have h (P : Equiv.Perm (Fin (n + 1))) : finCycle a * P * finCycle (b + 1) =
        finCycle a * P * finCycle b * finRotate (n + 1) := by
      ext i; simp [add_assoc, add_comm b]
    .inr (.inr (.inl ⟨h _, h _⟩))
  have key (a b : Fin (n + 1)) : G.MoveReachable (f a b) := by
    induction a using Fin.induction with
    | zero =>
      induction b using Fin.induction with
      | zero =>
        have h0 : f 0 0 = G :=
          (gridDiagramEquiv G.pos).symm_apply_eq.2 (Grid.Diagram.ext (by ext; simp [gridShift]; rfl)
            (by ext; simp [gridShift]; rfl))
        rw [h0]
      | succ b ih => exact Fin.coeSucc_eq_succ ▸ ih.tail (.cyclicPermutation (hcol _ _))
    | succ a ih => exact Fin.coeSucc_eq_succ ▸ ih.tail (.cyclicPermutation (hrow _ _))
  obtain ⟨a, b, h⟩ := (isCyclicPermutation_iff _ _).1 h
  exact (gridDiagramEquiv G.pos).eq_symm_apply.2 h ▸ key a b

/-- An official grid move is a sequence of grid moves. -/
theorem moveReachable_of_move {D : Grid.Diagram n} {D' : Grid.Diagram m} (h : D.Move D')
    (hn : 0 < n) :
    ∃ hm : 0 < m, ((gridDiagramEquiv hn).symm D).MoveReachable ((gridDiagramEquiv hm).symm D') := by
  cases h with
  | cyclicPermutation h => exact ⟨hn, moveReachable_of_isCyclicPermutation h⟩
  | commutation h => exact ⟨hn, .single (.commutation (isCommutation_of_isCommutation h))⟩
  | @stabilization _ D D' h =>
    obtain ⟨j, c, p, q, h⟩ := (isStabilization_iff ((gridDiagramEquiv hn).symm D)
      ((gridDiagramEquiv n.succ_pos).symm D')).1 h
    exact ⟨n.succ_pos, h.moveReachable⟩
  | @destabilization _ D' D h =>
    have hm : 0 < m := h.choose.pos
    obtain ⟨j, c, p, q, h⟩ := (isStabilization_iff ((gridDiagramEquiv hm).symm D')
      ((gridDiagramEquiv hn).symm D)).1 h
    exact ⟨hm, Canon.GridDiagram.moveReachable_symm h.moveReachable⟩

/-- A grid move is a sequence of official grid moves. -/
theorem reflTransGen_move_of_gridMove {D D' : Σ n, Canon.GridDiagram n} (h : Canon.GridMove D D') :
    ReflTransGen (fun D D' : (k : ℕ) × Grid.Diagram k => D.2.Move D'.2)
      ⟨D.1, gridDiagram D.2⟩ ⟨D'.1, gridDiagram D'.2⟩ := by
  cases h with
  | @cyclicPermutation n G H h =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.pos.ne'
    obtain ⟨a, b, h⟩ := h.isCyclicPermutation
    exact .single
      (.cyclicPermutation ⟨b, a, Equiv.ext fun i => (h i).1, Equiv.ext fun i => (h i).2⟩)
  | @commutation n G H h =>
    obtain ⟨a, b, h⟩ := (isCommutation_iff _ _).1 h
    have key (D : Grid.Diagram n) : D.IsCyclicPermutation (gridShift a b D) :=
      (isCyclicPermutation_iff _ _).2 ⟨a, b, rfl⟩
    exact ((ReflTransGen.single (b := ⟨n, gridShift a b (gridDiagram G)⟩)
      (.cyclicPermutation (key _))).tail (c := ⟨n, gridShift a b (gridDiagram H)⟩)
      (.commutation h)).tail
        (.cyclicPermutation (isCyclicPermutation_symm (key _)))
  | stabilization h =>
    obtain ⟨j, i, -, c, -, p, q, h⟩ := h
    exact .single (.stabilization ((isStabilization_iff _ _).2 ⟨j, c, p, q, h⟩))
  | destabilization h =>
    obtain ⟨j, i, -, c, -, p, q, h⟩ := h
    exact .single (.destabilization ((isStabilization_iff _ _).2 ⟨j, c, p, q, h⟩))

/-- **Diagrams joined by grid moves.**  Two grid diagrams are joined by a sequence of the moves
`Canon.GridMove` exactly when they are joined by a sequence of official grid moves. -/
theorem moveReachable_iff (G : Canon.GridDiagram n) (H : Canon.GridDiagram m) :
    G.MoveReachable H ↔
      ReflTransGen (fun D D' : (k : ℕ) × Grid.Diagram k => D.2.Move D'.2)
        ⟨n, gridDiagram G⟩ ⟨m, gridDiagram H⟩ := by
  constructor
  · intro h
    let f (D : Σ n, Canon.GridDiagram n) : (k : ℕ) × Grid.Diagram k := ⟨D.1, gridDiagram D.2⟩
    exact h.lift' f fun D D' => reflTransGen_move_of_gridMove
  · intro h
    suffices key : ∀ D : (k : ℕ) × Grid.Diagram k,
        ReflTransGen (fun D D' : (k : ℕ) × Grid.Diagram k => D.2.Move D'.2)
          ⟨n, gridDiagram G⟩ D →
        ∃ h : 0 < D.1, G.MoveReachable ((gridDiagramEquiv h).symm D.2) from
      (key _ h).2
    intro D h
    induction h with
    | refl => exact ⟨G.pos, .refl⟩
    | @tail D D' _ h ih =>
      obtain ⟨hD, ih⟩ := ih
      exact (moveReachable_of_move h hD).imp fun _ => ih.trans

end Published3.Links.GridMoveSequences
