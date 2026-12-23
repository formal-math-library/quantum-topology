/-
The pigments of a coloured resolution on the strands through three crossings.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ThirdMoveUnique.Strands
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveSides
import Canon.Lemmas.FloerLinks.Locality.InnerCopies

/-!
# Colours run along the strands of three crossings

In a diagram that is the lower side of a third move in the disc, a coloured resolution has one
pigment on each of the nine strands between and beyond the three crossings.  The six strands that
reach the rim have the pigments of the outside, and the pigments at the ends of the crossings tell
all those in the disc.

* `FurtherTheory.ThirdMoveUnique.strandPoints`: the strands as paths on the lattice.
* `FurtherTheory.ThirdMoveUnique.PigmentsAt`: the pigments of all pieces at a point.
* `FurtherTheory.ThirdMoveUnique.exists_pigmentsAt`: a strand has one pigment at all its points.
* `FurtherTheory.ThirdMoveUnique.exists_strandColours`: so the ends of the crossings have nine.
* `FurtherTheory.ThirdMoveUnique.pigments_eq_of_outside`: six of them come from outside.
* `FurtherTheory.ThirdMoveUnique.sameInnerColours_of_ends`: they tell those in the disc.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.Locality

namespace FurtherTheory.ThirdMoveUnique

variable {N : ℕ} {E : DrawnDiagram} {m : ℕ}

/-- The points of a strand, from a crossing on. -/
def strandPoints : Fin 9 → List (ℤ × ℤ) :=
  ![[(0, 0), (-1, 0)], [(4, 0), (4, -1)], [(8, 5), (9, 0)], [(0, 4), (0, 10)], [(4, 4), (4, 5)],
    [(4, 9), (4, 10)],
    [(8, 9), (8, 15), (7, 16), (7, 18), (8, 19), (8, 20), (7, 21), (7, 23), (8, 24), (9, 24)],
    [(0, 14), (-1, 24)],
    [(4, 14), (4, 15), (5, 16), (5, 18), (4, 19), (4, 20), (5, 21), (5, 23), (4, 24), (4, 25)]]

/-- All pieces present at the point have the given pigments. -/
def PigmentsAt (x : Coloured N E) (p : ℝ × ℝ) (s : Finset (Fin N)) : Prop :=
  ∀ z, E.pieceThickness x.1 z ≠ 0 → (E.pieceTail z = p ∨ E.pieceHead z = p) → pigments x z = s

/-- At an end of a segment of the diagram all pieces have the same pigments. -/
theorem pigmentsAt_of_piece {x : Coloured N E} {p : ℝ × ℝ} {e : Fin E.numEdges} {z : E.Piece}
    (he : E.tail e = p ∨ E.head e = p) (hz : E.pieceThickness x.1 z ≠ 0)
    (hp : E.pieceTail z = p ∨ E.pieceHead z = p) : PigmentsAt x p (pigments x z) := by
  obtain ⟨f, rfl⟩ : ∃ f, E.head f = p := by
    rcases he with rfl | he
    · exact (E.existsUnique_prev e).exists
    · exact ⟨e, he⟩
  have hκ := isPieceColouring_pigments x
  have hg := E.isThinning_pieceThickness x.1
  intro y hy hyp
  rcases hp with hp | hp <;> rcases hyp with hyp | hyp
  · rw [E.eq_of_pieceTail_eq x.1 hy hz hyp hp]
  · exact hκ.eq_of_meet hg hy hz hyp hp
  · exact (hκ.eq_of_meet hg hz hy hp hyp).symm
  · rw [E.eq_of_pieceHead_eq x.1 hy hz hyp hp]

/-- A corner of a crossing is an end of a segment. -/
theorem exists_edge_at_corner (c : Fin E.numCrossings) {k : Fin 8} (hk : k < 4) :
    ∃ e, E.tail e = E.node c k ∨ E.head e = E.node c k := by
  fin_cases k
  exacts [⟨E.leftStrand c, .inl rfl⟩, ⟨E.rightStrand c, .inl rfl⟩, ⟨E.leftStrand c, .inr rfl⟩,
    ⟨E.rightStrand c, .inr rfl⟩, absurd hk (by decide), absurd hk (by decide),
    absurd hk (by decide), absurd hk (by decide)]

/-- Two lattice points are the ends of a segment in the disc that takes part in no crossing. -/
def AreLinked (a b : ℤ × ℤ) : Prop :=
  ∃ e, Inside (Lattice.seg (places true) (others true) e) ∧
    (∀ c, Lattice.strandIndex (places true) (others true) c ≠ e) ∧
    (Lattice.seg (places true) (others true) e = (a, b) ∨
      Lattice.seg (places true) (others true) e = (b, a))

instance : DecidableRel AreLinked := fun a b => by unfold AreLinked; infer_instance

/-- The points of a strand are linked one after the other. -/
theorem isChain_strandPoints : ∀ r, (strandPoints r).IsChain AreLinked := by
  decide +kernel

variable (hs : SameInside (side true) E disc 0 m) (hf : FitsDisc E disc m) (hu : E.IsUncoloured)
include hs hf hu

/-- Pigments go along the segments that take part in no crossing. -/
theorem PigmentsAt.of_linked {x : Coloured N E} {a b : ℤ × ℤ} {s : Finset (Fin N)}
    (hab : AreLinked a b) (h : PigmentsAt x (intPoint a) s) : PigmentsAt x (intPoint b) s := by
  obtain ⟨e₀, hin, hplain, hseg⟩ := hab
  obtain ⟨e, he, ht, hh⟩ := exists_inDisc_of_sameInside hs (e := e₀) ((inDisc_iff _).2 hin)
  have hp : E.IsPlain e := isPlain_of_sameInside convex_disc nonempty_interior_disc hs hf he ht
    fun c => ⟨hplain _, hplain _⟩
  have hz : E.pieceThickness x.1 (.inl e) ≠ 0 := by simp [pieceThickness, hp, hu e]
  have hends : (E.tail e = intPoint a ∧ E.head e = intPoint b) ∨
      (E.tail e = intPoint b ∧ E.head e = intPoint a) := by
    rw [← ht, ← hh]
    exact hseg.imp
      (fun q => ⟨congrArg (fun s => intPoint s.1) q, congrArg (fun s => intPoint s.2) q⟩)
      fun q => ⟨congrArg (fun s => intPoint s.1) q, congrArg (fun s => intPoint s.2) q⟩
  rw [← h (.inl e) hz (hends.imp And.left And.right)]
  exact pigmentsAt_of_piece (e := e) (hends.symm.imp And.left And.right) hz
    (hends.symm.imp And.left And.right)

/-- **A strand has one pigment** at all its points. -/
theorem exists_pigmentsAt (x : Coloured N E) :
    ∃ w : Fin 9 → Fin N, ∀ r, ∀ a ∈ strandPoints r, PigmentsAt x (intPoint a) {w r} := by
  have start : ∀ r, ∃ i k, IsEnd k ∧ ∀ h : strandPoints r ≠ [], ∃ j : Fin 8, j < 4 ∧
      Lattice.innerNode (origin (braidThree true i)) j = (strandPoints r).head h ∧
      (ladderSource k = j ∨ ladderTarget k = j) := by
    decide +kernel
  have key : ∀ r, ∃ p : Fin N, ∀ a ∈ strandPoints r, PigmentsAt x (intPoint a) {p} := by
    intro r
    obtain ⟨i, k, hk, h⟩ := start r
    obtain ⟨p, hp⟩ := exists_pigment_end hu x (splitSide hs (.inr i)) hk
    refine ⟨p, (isChain_strandPoints r).induction _ _ (fun a b hab ha => ha.of_linked hs hf hu hab)
      fun hne => ?_⟩
    obtain ⟨j, hj, hhead, hjk⟩ := h hne
    obtain ⟨e, he⟩ := exists_edge_at_corner (E := E) (splitSide hs (.inr i)) hj
    rw [← hhead, ← (node_side hs i).1, ← hp]
    exact pigmentsAt_of_piece he (by rw [thickness_end hu _ _ hk]; exact one_ne_zero)
      (hjk.imp (fun q => congrArg (E.node _) q) fun q => congrArg (E.node _) q)
  choose w hw using key
  exact ⟨w, hw⟩

omit hf in
/-- The ends of the crossings have the pigments of their strands. -/
theorem pigments_end {x : Coloured N E} {w : Fin 9 → Fin N}
    (hw : ∀ r, ∀ a ∈ strandPoints r, PigmentsAt x (intPoint a) {w r}) (i : Fin 3) {k : Fin 8}
    (hk : IsEnd k) : pigments x (.inr (splitSide hs (.inr i), k)) = {w (strandAt i k)} := by
  have ends : ∀ i k, IsEnd k → ∃ a ∈ strandPoints (strandAt i k),
      Lattice.innerNode (origin (braidThree true i)) (ladderSource k) = a ∨
        Lattice.innerNode (origin (braidThree true i)) (ladderTarget k) = a := by
    decide +kernel
  obtain ⟨a, ha, h⟩ := ends i k hk
  exact hw _ a ha _ (by rw [thickness_end hu _ _ hk]; exact one_ne_zero)
    (h.imp (fun q => ((node_side hs i).1 _).trans (congrArg intPoint q))
      fun q => ((node_side hs i).1 _).trans (congrArg intPoint q))

/-- The nine strands have one pigment each. -/
theorem exists_strandColours (x : Coloured N E) :
    ∃ w : Fin 9 → Fin N, ∀ i k, IsEnd k →
      pigments x (.inr (splitSide hs (.inr i), k)) = {w (strandAt i k)} := by
  obtain ⟨w, hw⟩ := exists_pigmentsAt hs hf hu x
  exact ⟨w, fun i k hk => pigments_end hs hu hw i hk⟩

omit hs in
/-- Where a segment leaves the disc a piece of every resolution does. -/
theorem exists_outer_piece {f : Fin E.numEdges} (hfd : ¬ InDisc E disc f) {p : ℝ × ℝ}
    (hp : E.tail f = p ∨ E.head f = p) :
    ∃ z, (∀ r, E.pieceThickness r z ≠ 0) ∧ (E.pieceTail z ∉ disc ∨ E.pieceHead z ∉ disc) ∧
      (E.pieceTail z = p ∨ E.pieceHead z = p) := by
  by_cases hpl : E.IsPlain f
  · exact ⟨.inl f, fun r => by simp [pieceThickness, hpl, hu f], not_and_or.1 hfd, hp⟩
  have hout : ∀ c, E.leftStrand c = f ∨ E.rightStrand c = f → (c : ℕ) < m := fun c hc => by
    by_contra hge
    obtain ⟨h₁, h₂⟩ := hf.2.2.2 c (not_lt.1 hge)
    rcases E.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr] at hc <;>
      rcases hc with rfl | rfl <;> exact hfd (by assumption)
  have found : ∀ c : Fin E.numCrossings, (c : ℕ) < m → ∀ k, IsEnd k →
      (E.node c (ladderSource k) = p ∨ E.node c (ladderTarget k) = p) →
      ∃ z, (∀ r, E.pieceThickness r z ≠ 0) ∧ (E.pieceTail z ∉ disc ∨ E.pieceHead z ∉ disc) ∧
        (E.pieceTail z = p ∨ E.pieceHead z = p) := fun c hc k hk h =>
    ⟨.inr (c, k), fun r => by rw [thickness_end hu _ _ hk]; exact one_ne_zero,
      (piece_leaves_iff convex_disc nonempty_interior_disc hf c k).2 hc, h⟩
  rw [E.isPlain_iff] at hpl
  push Not at hpl
  obtain ⟨c | c, hc⟩ := hpl
  · have hlt := hout c (.inl hc)
    rw [← show E.leftStrand c = f from hc] at hp
    exact hp.elim (fun h => found c hlt 0 (by decide) (.inl h))
      fun h => found c hlt 6 (by decide) (.inr h)
  · have hlt := hout c (.inr hc)
    rw [← show E.rightStrand c = f from hc] at hp
    exact hp.elim (fun h => found c hlt 1 (by decide) (.inl h))
      fun h => found c hlt 7 (by decide) (.inr h)

/-- Six of them come from outside. -/
theorem pigments_eq_of_outside {x y : Coloured N E}
    (ho : SameOuterColours disc x.2.1 y.2.1) (i : Fin 3) (k : Fin 8)
    (hk : IsEnd k) (hr : strandAt i k ∈ ([0, 1, 2, 6, 7, 8] : List (Fin 9))) :
    pigments x (.inr (splitSide hs (.inr i), k)) =
      pigments y (.inr (splitSide hs (.inr i), k)) := by
  have rim : ∀ r ∈ ([0, 1, 2, 6, 7, 8] : List (Fin 9)), ∃ a ∈ strandPoints r,
      ∃ e, Inside (Lattice.seg (places true) (others true) e) ∧
        ((Lattice.seg (places true) (others true) e).1 = a ∧
            (∀ f, Inside (Lattice.seg (places true) (others true) f) →
              (Lattice.seg (places true) (others true) f).2 ≠ a) ∨
          (Lattice.seg (places true) (others true) e).2 = a ∧
            ∀ f, Inside (Lattice.seg (places true) (others true) f) →
              (Lattice.seg (places true) (others true) f).1 ≠ a) := by
    decide +kernel
  obtain ⟨a, ha, e₀, hin, hrim⟩ := rim _ hr
  obtain ⟨e, he, ht, hh⟩ := exists_inDisc_of_sameInside hs (e := e₀) ((inDisc_iff _).2 hin)
  obtain ⟨f, hfd, hfa⟩ : ∃ f, ¬ InDisc E disc f ∧
      (E.tail f = intPoint a ∨ E.head f = intPoint a) := by
    rcases hrim with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨f, hf, -⟩ := E.existsUnique_prev e
      have hfa : E.head f = intPoint a := by rw [hf, ← ht, ← h₁]
      refine ⟨f, fun hd => ?_, .inr hfa⟩
      obtain ⟨f₀, hf₀, -, q⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) hd
      exact h₂ f₀ ((inDisc_iff _).1 hf₀) (intPoint_injective (q.symm.trans hfa))
    · obtain ⟨f, hf, -⟩ := E.existsUnique_next e
      have hfa : E.tail f = intPoint a := by rw [hf, ← hh, ← h₁]
      refine ⟨f, fun hd => ?_, .inl hfa⟩
      obtain ⟨f₀, hf₀, q, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) hd
      exact h₂ f₀ ((inDisc_iff _).1 hf₀) (intPoint_injective (q.symm.trans hfa))
  obtain ⟨z, hz, hleave, hza⟩ := exists_outer_piece hf hu hfd hfa
  obtain ⟨w, hw⟩ := exists_pigmentsAt hs hf hu x
  obtain ⟨w', hw'⟩ := exists_pigmentsAt hs hf hu y
  rw [pigments_end hs hu hw i hk, pigments_end hs hu hw' i hk, ← hw _ a ha z (hz _) hza,
    ← hw' _ a ha z (hz _) hza]
  obtain ⟨g, rfl⟩ := E.exists_pieceAt (hz x.1)
  obtain ⟨g', hg'⟩ := E.exists_pieceAt (hz y.1)
  refine (E.pieceColour_pieceAt x.2.1 g).trans (Eq.trans (ho g g' hleave ?_ ?_) ?_)
  · exact congrArg E.pieceTail hg'
  · exact congrArg E.pieceHead hg'
  · rw [← hg']
    exact (E.pieceColour_pieceAt y.2.1 g').symm

/-- **The pigments inside are told by those at the ends of the three crossings.** -/
theorem sameInnerColours_of_ends {E' : DrawnDiagram} {m' : ℕ}
    (hs' : SameInside (side true) E' disc 0 m') (hf' : FitsDisc E' disc m')
    (hu' : E'.IsUncoloured) {x : Coloured N E} {y : Coloured N E'}
    (hi : ∀ i, innerState E m x.1 i = innerState E' m' y.1 i)
    (he : ∀ i k, IsEnd k → pigments x (.inr (splitSide hs (.inr i), k)) =
      pigments y (.inr (splitSide hs' (.inr i), k))) : SameInnerColours disc x.2.1 y.2.1 := by
  intro e e' ht hh htt hhh
  rw [← E.pieceColour_pieceAt x.2.1 e, ← E'.pieceColour_pieceAt y.2.1 e']
  change pigments x _ = pigments y _
  have hne := E.pieceThickness_pieceAt x.1 e
  have hne' := E'.pieceThickness_pieceAt y.1 e'
  change E.pieceTail (E.pieceAt x.1 e) ∈ disc at ht
  change E.pieceHead (E.pieceAt x.1 e) ∈ disc at hh
  change E'.pieceTail (E'.pieceAt y.1 e') = E.pieceTail (E.pieceAt x.1 e) at htt
  change E'.pieceHead (E'.pieceAt y.1 e') = E.pieceHead (E.pieceAt x.1 e) at hhh
  generalize E.pieceAt x.1 e = z at *
  generalize hz' : E'.pieceAt y.1 e' = z' at *
  rcases z with f | ⟨c, k⟩
  · -- a plain segment is on one of the strands
    have onStrand : ∀ e, Inside (Lattice.seg (places true) (others true) e) →
        (∀ c, Lattice.strandIndex (places true) (others true) c ≠ e) →
        ∃ r, (Lattice.seg (places true) (others true) e).1 ∈ strandPoints r := by
      decide +kernel
    have all : ∀ r, ∃ i k, IsEnd k ∧ strandAt i k = r := by decide
    have hp := E.isPlain_of_present x.1 hne
    obtain ⟨e₀, he₀, q, -⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) (e := f) ⟨ht, hh⟩
    have hp₀ : (side true).IsPlain e₀ := isPlain_of_sameInside convex_disc nonempty_interior_disc
      (sameInside_symm hs) (fitsDisc_side true) he₀ q hp
    obtain ⟨r, hr⟩ := onStrand e₀ ((inDisc_iff _).1 he₀) (by
      rintro ⟨c, b⟩
      cases b
      exacts [(hp₀ c).2, (hp₀ c).1])
    obtain ⟨w, hw⟩ := exists_pigmentsAt hs hf hu x
    obtain ⟨w', hw'⟩ := exists_pigmentsAt hs' hf' hu' y
    obtain ⟨i, k, hk, rfl⟩ := all r
    rw [hw _ _ hr (.inl f) hne (.inl q), hw' _ _ hr z' hne' (.inl (htt.trans q)),
      ← pigments_end hs hu hw i hk, he i k hk, pigments_end hs' hu' hw' i hk]
  · have hc : ¬ (c : ℕ) < m := fun h =>
      ((piece_leaves_iff convex_disc nonempty_interior_disc hf c k).2 h).elim (· ht) (· hh)
    have hn := numCrossings_side hs
    have hn' := numCrossings_side hs'
    obtain ⟨i, rfl⟩ : ∃ i, c = splitSide hs (.inr i) :=
      ⟨⟨(c : ℕ) - m, by omega⟩, Fin.ext (by rw [val_splitSide_inr]; simp only; omega)⟩
    have hval : (x.1 (splitSide hs (.inr i)) : ℕ) = y.1 (splitSide hs' (.inr i)) := by
      have h := hi i
      rwa [innerState, innerState, dif_pos (by omega), dif_pos (by omega)] at h
    have hpres : E'.pieceThickness y.1 (.inr (splitSide hs' (.inr i), k)) ≠ 0 := by
      rwa [pieceThickness_ladder hu', ← hval, ← pieceThickness_ladder hu]
    have hnode : ∀ j, E'.node (splitSide hs' (.inr i)) j = E.node (splitSide hs (.inr i)) j :=
      fun j => ((node_side hs' i).1 j).trans ((node_side hs i).1 j).symm
    obtain rfl : z' = .inr (splitSide hs' (.inr i), k) :=
      E'.piece_eq_of_ends (E'.isValidPiece_of_present hne') (E'.isValidPiece_of_present hpres)
        (Sym2.eq_iff.2 (.inl ⟨htt.trans (hnode _).symm, hhh.trans (hnode _).symm⟩))
    have h₀ := he i 0 (by decide)
    have h₁ := he i 1 (by decide)
    have h₆ := he i 6 (by decide)
    have h₇ := he i 7 (by decide)
    have hκ := isPieceColouring_pigments x
    have hκ' := isPieceColouring_pigments y
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (choice_le_one hu x.1 (splitSide hs (.inr i)))
      with h | h
    · have h' := hval.symm.trans h
      obtain ⟨-, -, a₂, a₃⟩ := hκ.straight (c := splitSide hs (.inr i))
        (by simp [pieceThickness_smooth hu h]) (by simp [pieceThickness_smooth hu h])
      obtain ⟨-, -, b₂, b₃⟩ := hκ'.straight (c := splitSide hs' (.inr i))
        (by simp [pieceThickness_smooth hu' h']) (by simp [pieceThickness_smooth hu' h'])
      rw [pieceThickness_smooth hu h] at hne
      fin_cases k
      exacts [h₀, h₁, a₂.trans (h₀.trans b₂.symm), a₃.trans (h₁.trans b₃.symm), absurd rfl hne,
        absurd rfl hne, h₆, h₇]
    · have h' := hval.symm.trans h
      obtain ⟨-, -, a₄, a₅, a₂, -⟩ := hκ.disjoint (c := splitSide hs (.inr i))
        (by simp [pieceThickness_crossing hu h])
      obtain ⟨-, -, b₄, b₅, b₂, -⟩ := hκ'.disjoint (c := splitSide hs' (.inr i))
        (by simp [pieceThickness_crossing hu' h'])
      rw [pieceThickness_crossing hu h] at hne
      fin_cases k
      exacts [h₀, h₁, a₂.trans ((congrArg₂ _ h₀ h₁).trans b₂.symm), absurd rfl hne,
        a₄.trans (h₁.trans b₄.symm), a₅.trans (h₆.trans b₅.symm), h₆, h₇]

end FurtherTheory.ThirdMoveUnique
