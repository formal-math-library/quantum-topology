/-
The crossings of the closure diagram of a braid word at the root darts, as the crossings of the
level wiring after the contraction.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks.PrevLetter

/-!
# The crossings of the level wiring after the contraction

The level wiring of the closed braid of a word `w` has the crossing of every letter at the four
marks around it.  When the chains of arcs of the level wiring are contracted, a mark becomes the
root dart of the arc of the closure diagram on which it lies.  This file shows that the four
marks around a letter become the root darts of the four darts of its crossing in the closure
diagram, in the order of the code of the crossing.

## Main results

* `KhovanovRozansky.Rasmussen.crossingCode_closureTangle`: the code of the crossing of a letter
  in the closure diagram, at its darts below on the right, below on the left, above on the left
  and above on the right.
* `KhovanovRozansky.Rasmussen.markRoot_below_of_touches`, `markRoot_above_of_touches`: the arcs
  on which the marks around a letter lie.
* `KhovanovRozansky.Rasmussen.map_markRoot_keptCodes_perm`: after the contraction the kept
  factors of the level wiring are the closed arcs at the positions at which no letter crosses
  and the crossings of the closure diagram at the root darts.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The crossings of the closure diagram -/

/-- In the closure diagram the strands leave the crossing of a letter at the darts `3` and `0`
below it. -/
theorem outIndex_closureTangle (j : Fin w.length) :
    outIndex (closureTangleOrientation w) j = 3 :=
  rfl

/-- A generator of the braid group is a negative crossing in the convention of Khovanov and
Rozansky. -/
theorem isPositive_closureTangle (j : Fin w.length) :
    complex.isPositive (closureTangle w) (closureTangleOrientation w) j = !(w.get j).2 := by
  change (!(decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) ==
    (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2))) = _
  cases (w.get j).2 <;> rfl

/-- The code of the crossing of a letter of the closure diagram at its four darts: below on the
right, below on the left, above on the left, above on the right. -/
theorem crossingCode_closureTangle (j : Fin w.length) :
    crossingCode (closureTangle w) (closureTangleOrientation w) j =
      .crossing (!(w.get j).2) (Sum.inl (j, 0)) (Sum.inl (j, 3)) (Sum.inl (j, 2))
        (Sum.inl (j, 1)) := by
  unfold crossingCode
  rw [isPositive_closureTangle, outIndex_closureTangle]
  rfl

/-- A dart below a letter is the root dart of its arc. -/
theorem rootDart_closureTangle_of_below {j : Fin w.length} {i : ZMod 4} (hi : i = 0 ∨ i = 3) :
    (rootDart (closureTangle w) (closureTangleOrientation w) (Sum.inl (j, i))).1 =
      Sum.inl (j, i) := by
  have h1 : ¬ ((Sum.inl (j, i) : (closureTangle w).Dart).isLeft = false) := by simp
  have h2 : ¬ (((closureTangle w).edge (Sum.inl (j, i))).isLeft = false) := by simp
  have h3 : (closureTangleOrientation w).out (Sum.inl (j, i)) = true := decide_eq_true hi
  rw [rootDart, dif_neg h1, dif_neg h2, dif_pos h3]
  rfl

/-- The root dart of the arc that ends at a dart above a letter is the other end of the arc. -/
theorem rootDart_closureTangle_of_above {j : Fin w.length} {i : ZMod 4}
    (hi : ¬ (i = 0 ∨ i = 3)) :
    (rootDart (closureTangle w) (closureTangleOrientation w) (Sum.inl (j, i))).1 =
      Sum.inl (Braid.closureEdge w (j, i)) := by
  have h1 : ¬ ((Sum.inl (j, i) : (closureTangle w).Dart).isLeft = false) := by simp
  have h2 : ¬ (((closureTangle w).edge (Sum.inl (j, i))).isLeft = false) := by simp
  have h3 : ¬ ((closureTangleOrientation w).out (Sum.inl (j, i)) = true) := fun h =>
    hi (of_decide_eq_true h)
  rw [rootDart, dif_neg h1, dif_neg h2, dif_neg h3]
  rfl

variable {w}

/-- The mark just below a letter at a position at which it crosses lies on the arc that starts
at the dart below the letter at this position. -/
theorem markRoot_below_of_touches {j : Fin w.length} {s : Fin m}
    (h : Braid.Touches w s.val j) :
    markRoot w (below w j s) = Sum.inl (rootDart (closureTangle w) (closureTangleOrientation w)
      (Sum.inl (j, Braid.dartAt w j s.val true))) := by
  rw [markRoot_of_prevLetter (r := below w j s) (prevLetter_succ_of_touches h)]
  refine congrArg Sum.inl (Subtype.ext ?_)
  rw [rootDart_closureTangle_of_below w ((Braid.dartAt_below_iff w j s.val true).2 rfl)]
  rfl

/-- The mark just above a letter at a position at which it crosses lies on the arc that ends at
the dart above the letter at this position. -/
theorem markRoot_above_of_touches {j : Fin w.length} {s : Fin m}
    (h : Braid.Touches w s.val j) :
    markRoot w (above w j s) = Sum.inl (rootDart (closureTangle w) (closureTangleOrientation w)
      (Sum.inl (j, Braid.dartAt w j s.val false))) := by
  rcases hk : prevLetter w s.val j.val with _ | k
  · exact absurd h (prevLetter_eq_none_iff.1 hk j)
  · obtain ⟨hk1, hk2⟩ := isCyclicNext_of_prevLetter h hk
    rw [markRoot_of_prevLetter (r := above w j s) hk]
    refine congrArg Sum.inl (Subtype.ext ?_)
    rw [rootDart_closureTangle_of_above w fun h' => by
      simpa using (Braid.dartAt_below_iff w j s.val false).1 h']
    exact congrArg Sum.inl (Braid.closureEdge_above hk1 hk2).symm

variable (w)

/-- After the contraction the kept factors are the closed arcs at the positions at which no
letter crosses and the crossings of the closure diagram at the root darts of their four
darts. -/
theorem map_markRoot_keptCodes_perm :
    ((keptCodes w).map (PieceCode.map (markRoot w))).Perm
      ((freePositions w).map (fun t => PieceCode.arc (Sum.inr t) (Sum.inr t)) ++
        ((List.finRange (closureTangle w).numCrossings).map fun c =>
          (crossingCode (closureTangle w) (closureTangleOrientation w) c).map
            (rootDart (closureTangle w) (closureTangleOrientation w))).map
          (PieceCode.map Sum.inl)) := by
  rw [keptCodes, List.map_append]
  refine List.perm_append_comm.trans (List.Perm.append (List.Perm.of_eq ?_) (List.Perm.of_eq ?_))
  · rw [freePositions, List.map_pmap, List.pmap_eq_map_attach, List.map_map,
      ← List.attach_map_val (l := (List.finRange m).filter fun s =>
        ∀ j : Fin w.length, ¬ Braid.Touches w s.val j) (f := _)]
    refine List.map_congr_left fun s _ => ?_
    have hs : ∀ j : Fin w.length, ¬ Braid.Touches w s.1.val j :=
      of_decide_eq_true (List.mem_filter.1 s.2).2
    change PieceCode.arc (markRoot w (toLex (Fin.last w.length, s.1)))
      (markRoot w (toLex (0, s.1))) = _
    rw [markRoot_of_forall_not_touches (r := toLex (Fin.last w.length, s.1)) hs,
      markRoot_of_forall_not_touches (r := toLex ((0 : Fin (w.length + 1)), s.1)) hs]
    rfl
  · rw [List.ofFn_eq_map, List.map_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    have hR : Braid.Touches w (rightPos (w.get j).1).val j := Or.inr rfl
    have hL : Braid.Touches w (leftPos (w.get j).1).val j := Or.inl rfl
    have h0 : Braid.dartAt w j (rightPos (w.get j).1).val true = 0 := by
      simp [Braid.dartAt, rightPos]
    have h1 : Braid.dartAt w j (rightPos (w.get j).1).val false = 1 := by
      simp [Braid.dartAt, rightPos]
    have h2 : Braid.dartAt w j (leftPos (w.get j).1).val false = 2 := by
      simp [Braid.dartAt, leftPos]
    have h3 : Braid.dartAt w j (leftPos (w.get j).1).val true = 3 := by
      simp [Braid.dartAt, leftPos]
    change PieceCode.crossing (!(w.get j).2) (markRoot w (below w j (rightPos (w.get j).1)))
      (markRoot w (below w j (leftPos (w.get j).1))) (markRoot w (above w j (leftPos (w.get j).1)))
      (markRoot w (above w j (rightPos (w.get j).1))) =
      PieceCode.map Sum.inl (PieceCode.map
        (rootDart (closureTangle w) (closureTangleOrientation w))
        (crossingCode (closureTangle w) (closureTangleOrientation w) j))
    rw [crossingCode_closureTangle, markRoot_below_of_touches hR, markRoot_below_of_touches hL,
      markRoot_above_of_touches hL, markRoot_above_of_touches hR, h0, h1, h2, h3]
    rfl

end Rasmussen

end KhovanovRozansky
