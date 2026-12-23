/-
The complex of the closure diagram of a braid word is equivalent to the complex of its level
wiring.
-/
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks.PrevLetter
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks.Potential
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks.Removed
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureMarks.Crossings
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.Marks

/-!
# The complex of a closed braid diagram is the complex of its level wiring

The closure diagram of a braid word `w` on `m` strands has one arc from every letter, at each of
its two positions, to the next letter that crosses there, going down the braid and around the
closure.  The level wiring has a variable at every level between two letters, at every
position: such an arc is a chain of arcs of the level wiring, and a position at which no letter
crosses is a closed chain.  Contracting the chains gives the root wiring of the diagram, which
has the complex of the diagram marked once on every arc.

## Main results

* `KhovanovRozansky.Rasmussen.rootCodes_closureTangle_perm`: the root wiring of the closure
  diagram consists of its crossings and of one circle for every position at which no letter
  crosses.
* `KhovanovRozansky.Rasmussen.markRoot_rootMark`, `markRoot_markParent`,
  `markHeight_markParent_lt`: the arcs of the level wiring that end at the contracted marks
  form a forest over the marks that remain.
* `KhovanovRozansky.Rasmussen.complexEquiv_strict_closure_levelComplex`: the complex of the
  closure diagram is equivalent to the complex of the level wiring.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The root wiring of the closure diagram -/

/-- The list of the free positions has no repetition. -/
theorem nodup_freePositions : (freePositions w).Nodup :=
  List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) ((List.nodup_finRange m).filter _)

/-- Every free position is in the list. -/
theorem mem_freePositions (t : FreePos w) : t ∈ freePositions w := by
  rw [freePositions, List.mem_pmap]
  exact ⟨t.1, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true t.2⟩, rfl⟩

/-- The closure diagram has one component without crossings for every free position. -/
theorem length_freePositions : (freePositions w).length = (closureTangle w).loops := by
  rw [freePositions, List.length_pmap]
  change _ = (Finset.univ.filter fun p : Fin m =>
    ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1
  ext s
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_univ]
  constructor
  · intro H a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
    exact not_or.1 (H j)
  · intro H j
    exact not_or.2 (H _ (List.get_mem _ _))

/-- The root wiring of the closure diagram: the crossings at the root darts and one circle for
every position at which no letter crosses; the diagram has no end points. -/
theorem rootCodes_closureTangle_perm :
    (List.replicate (freePositions w).length PieceCode.circle ++
      (List.finRange (closureTangle w).numCrossings).map fun c =>
        (crossingCode (closureTangle w) (closureTangleOrientation w) c).map
          (rootDart (closureTangle w) (closureTangleOrientation w))).Perm
      (rootCodes (closureTangle w) (closureTangleOrientation w)) := by
  have h0 : (allDarts (closureTangle w)).filter (fun d =>
      (closureTangleOrientation w).out d && (!d.isLeft && !((closureTangle w).edge d).isLeft)) =
      [] := by
    refine List.filter_eq_nil_iff.2 fun d _ => ?_
    rcases d with x | p
    · simp
    · exact p.elim (fun i => i.elim0) fun i => i.elim0
  rw [rootCodes, h0, List.map_nil, List.append_nil, length_freePositions]
  exact List.perm_append_comm

/-! ### The contraction -/

/-- The arc on which a remaining mark lies is the arc of the mark. -/
theorem markRoot_rootMark
    (x : RootDart (closureTangle w) (closureTangleOrientation w) ⊕ FreePos w) :
    markRoot w (rootMark w x) = x := by
  rcases x with ⟨(⟨j, i⟩ | p), h⟩ | s
  · have hi : i = 0 ∨ i = 3 := by
      rcases h with h | h
      · cases h
      · exact of_decide_eq_true h.1
    have ht : Braid.Touches w
        (if i = 0 then rightPos (w.get j).1 else leftPos (w.get j).1).val j := by
      rcases hi with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    have h1 : markRoot w (rootMark w (Sum.inl ⟨Sum.inl (j, i), h⟩)) = Sum.inl (belowRoot w j
        (if i = 0 then rightPos (w.get j).1 else leftPos (w.get j).1).val) :=
      markRoot_of_prevLetter (prevLetter_succ_of_touches ht)
    rw [h1]
    refine congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Prod.ext rfl ?_)))
    rcases hi with rfl | rfl
    · simp [Braid.dartAt, rightPos]
    · have h3 : ¬ ((3 : ZMod 4) = 0) := by decide
      simp [Braid.dartAt, leftPos, h3]
  · exact p.elim (fun i => i.elim0) fun i => i.elim0
  · exact markRoot_of_forall_not_touches s.2

/-- Two marks at the same position with the same last letter crossing there lie on the same
arc. -/
theorem markRoot_eq_of_prevLetter_eq {y z : Mark w} (hpos : (ofLex y).2 = (ofLex z).2)
    (hprev : prevLetter w (ofLex y).2.val (ofLex y).1.val =
      prevLetter w (ofLex z).2.val (ofLex z).1.val) :
    markRoot w y = markRoot w z := by
  rcases hy : prevLetter w (ofLex y).2.val (ofLex y).1.val with _ | j
  · have hfree := prevLetter_eq_none_iff.1 hy
    rw [markRoot_of_forall_not_touches hfree, markRoot_of_forall_not_touches (hpos ▸ hfree)]
    exact congrArg Sum.inr (Subtype.ext hpos)
  · rw [markRoot_of_prevLetter hy, markRoot_of_prevLetter (hprev ▸ hy), hpos]

/-- A letter does not cross at the positions other than its left and right positions. -/
theorem not_touches_of_ne {j : Fin w.length} {s : Fin m}
    (h : s ≠ leftPos (w.get j).1 ∧ s ≠ rightPos (w.get j).1) : ¬ Braid.Touches w s.val j := by
  rintro (h' | h')
  · exact h.1 (Fin.ext h')
  · exact h.2 (Fin.ext h')

/-- A contracted mark and the mark one level up lie on the same arc. -/
theorem markRoot_markParent (x : Mark w) (hx : x ∈ removedMarks w) :
    markRoot w (markParent w x) = markRoot w x := by
  rcases mem_removedMarks.1 hx with ⟨j, s, hs, rfl⟩ | ⟨s, -, rfl⟩
  · rw [markParent_below]
    exact markRoot_eq_of_prevLetter_eq w rfl
      (prevLetter_succ_of_not_touches (not_touches_of_ne w hs)).symm
  · rw [markParent_zero]
    exact markRoot_eq_of_prevLetter_eq w rfl (prevLetter_zero s.val).symm

/-- The height decreases from a contracted mark to the mark one level up. -/
theorem markHeight_markParent_lt (x : Mark w) (hx : x ∈ removedMarks w) :
    markHeight w (markParent w x) < markHeight w x := by
  rcases mem_removedMarks.1 hx with ⟨j, s, hs, rfl⟩ | ⟨s, ⟨j, hj⟩, rfl⟩
  · rw [markParent_below]
    have h1 : lastLetterBelow w s.val (j.val + 1) = lastLetterBelow w s.val j.val :=
      lastLetterBelow_succ_of_not_touches (not_touches_of_ne w hs)
    change j.val + (if lastLetterBelow w s.val j.val = none then w.length + 1 else 0) <
      j.val + 1 + (if lastLetterBelow w s.val (j.val + 1) = none then w.length + 1 else 0)
    rw [h1]
    omega
  · rw [markParent_zero]
    have h1 : lastLetterBelow w s.val w.length ≠ none := fun h =>
      lastLetterBelow_eq_none_iff.1 h j j.isLt hj
    change w.length + (if lastLetterBelow w s.val w.length = none then w.length + 1 else 0) <
      0 + (if lastLetterBelow w s.val 0 = none then w.length + 1 else 0)
    rw [if_neg h1, if_pos (show lastLetterBelow w s.val 0 = none from rfl)]
    omega

/-- **The complex of the closure diagram is the complex of the level wiring.**  The complex of
the closure diagram of a braid word, marked once on every arc between two crossings, is
equivalent to the complex of the level wiring, which has a variable at every level and every
position: the level wiring contracts onto the root wiring of the diagram, every arc of the
diagram being a chain of arcs of the level wiring and every position at which no letter crosses
a closed chain. -/
theorem complexEquiv_strict_closure_levelComplex :
    ComplexEquiv
      (complex.strict n (TangleB.PD.ofLinkCode (Braid.closureDiagram w))
        (linkOrientation (Braid.closureDiagram w) (Braid.closureOrientation w))
        (Marking.minimal (TangleB.PD.ofLinkCode (Braid.closureDiagram w))) (fun _ => false)
        (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))
      (levelComplex n w) := by
  have C := wiringCalculus n
  have hb : noBoundary (Mark w) =
      rootMark w ∘ Sum.inl ∘ rootBoundary (closureTangle w) (closureTangleOrientation w) :=
    funext fun p => p.elim (fun i => i.elim0) fun i => i.elim0
  have hpot : boundaryPotential n (fun _ : Fin 0 ⊕ Fin 0 => false) = 0 :=
    Finset.sum_of_isEmpty _
  have hw : (wiringPiece n (levelCodes w)).1 =
      MvPolynomial.rename
        (rootMark w ∘ Sum.inl ∘ rootBoundary (closureTangle w) (closureTangleOrientation w))
        (boundaryPotential n fun _ => false) := by
    rw [wiringPiece_levelCodes_fst, hpot, map_zero]
  have step := C.multiContractLoop (rootMark w) (rootMark_injective w) (markRoot w)
    (markRoot_rootMark w) (removedMarks w) (nodup_removedMarks w) (mem_removedMarks_iff w)
    (markParent w) (fun _ => true) (markHeight w) (markRoot_markParent w)
    (markHeight_markParent_lt w) (freePositions w) (nodup_freePositions w) (mem_freePositions w)
    (rootBoundary (closureTangle w) (closureTangleOrientation w))
    (fun p => p.elim (fun i => i.elim0) fun i => i.elim0) (boundaryPotential n fun _ => false)
    (keptCodes w) (levelCodes w) _ (levelCodes_perm w) (map_markRoot_keptCodes_perm w) hw
  have step' := step.trans (C.perm (rootCodes_closureTangle_perm w) _ _)
  rw [← hb] at step'
  exact (C.complexEquiv_strict_rootComplex _ _ _ _ _).trans step'.symm

end Rasmussen

end KhovanovRozansky
