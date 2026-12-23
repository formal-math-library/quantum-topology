/-
The cycle steps of a curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceCorners
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# The steps round the circle and the square of a curl

Where the crossing of a curl is smoothed only two segments meet at each point of its circle, so
the diagram pulled straight and the smoothed one differ by a step round the circle, whichever side
is taken as the inner one.  The circle misses the other crossings and has exits, so its maps
commute with the steps of the complexes there.

* `GlFoam.DrawnDiagram.eq_of_pieceTail_eq_of_smoothed`,
  `GlFoam.DrawnDiagram.eq_of_pieceHead_eq_of_smoothed`: two pieces meet at most.
* `GlFoam.DrawnDiagram.CurlStraightening.isCycleStep_loop`: the step round the circle, with
  `GlFoam.DrawnDiagram.CurlStraightening.hasExits_loop` and
  `GlFoam.DrawnDiagram.CurlStraightening.foamMap_stepFoam_loop`.
-/

namespace GlFoam

/-- At a smoothed crossing two pieces at most meet at an inner point, one coming and one going. -/
theorem smoothed_table : ∀ i i' : Fin 8, ladderLabel 1 1 0 i ≠ 0 → ladderLabel 1 1 0 i' ≠ 0 →
    (4 ≤ ladderSource i → ladderSource i' = ladderSource i → i' = i) ∧
      (4 ≤ ladderTarget i → ladderTarget i' = ladderTarget i → i' = i) := by
  decide

/-- The pieces of a circle of a curl have thickness one where the crossing is smoothed. -/
theorem loop_table : ∀ l : Bool, ∀ i ∈ DrawnDiagram.bigonExit l ::
    DrawnDiagram.bigonEntry l :: DrawnDiagram.bigonInner l false,
      ladderLabel 1 1 0 i = 1 := by
  decide

namespace DrawnDiagram

section Smoothed

variable {D : DrawnDiagram} {R : D.State}

/-- A piece starts at the end of a segment or at an inner point of its crossing. -/
theorem pieceTail_cases (x : D.Piece) :
    (∃ e, D.pieceTail x = D.head e) ∨ ∃ d i, x = .inr (d, i) ∧ 4 ≤ ladderSource i := by
  rcases x with e | ⟨d, i⟩
  · obtain ⟨e', he, -⟩ := D.existsUnique_prev e
    exact .inl ⟨e', he.symm⟩
  · by_cases hi : 4 ≤ ladderSource i
    · exact .inr ⟨d, i, rfl, hi⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by revert hi; revert i; decide
      · obtain ⟨e', he, -⟩ := D.existsUnique_prev (D.leftStrand d)
        exact .inl ⟨e', he.symm⟩
      · obtain ⟨e', he, -⟩ := D.existsUnique_prev (D.rightStrand d)
        exact .inl ⟨e', he.symm⟩

/-- A piece ends at the end of a segment or at an inner point of its crossing. -/
theorem pieceHead_cases (x : D.Piece) :
    (∃ e, D.pieceHead x = D.head e) ∨ ∃ d i, x = .inr (d, i) ∧ 4 ≤ ladderTarget i := by
  rcases x with e | ⟨d, i⟩
  · exact .inl ⟨e, rfl⟩
  · by_cases hi : 4 ≤ ladderTarget i
    · exact .inr ⟨d, i, rfl, hi⟩
    · obtain rfl | rfl : i = 6 ∨ i = 7 := by revert hi; revert i; decide
      exacts [.inl ⟨D.leftStrand d, rfl⟩, .inl ⟨D.rightStrand d, rfl⟩]

variable (hD : ∀ e, D.colour e = 1) {x y : D.Piece} (hx : D.pieceThickness R x ≠ 0)
  (hy : D.pieceThickness R y ≠ 0) (hs : ∀ d i, x = .inr (d, i) → (R d : ℕ) = 0)
include hD hx hy hs

/-- Outside the thick edges one piece goes from each point. -/
theorem eq_of_pieceTail_eq_of_smoothed (h : D.pieceTail y = D.pieceTail x) : y = x := by
  rcases pieceTail_cases x with ⟨e, he⟩ | ⟨d, i, rfl, hi⟩
  · exact piece_eq_of_tail_head (D.isValidPiece_of_present hy) (D.isValidPiece_of_present hx)
      (h.trans he) he
  rcases y with e | ⟨d', i'⟩
  · exact absurd h.symm (D.inner_ne_end d hi e).1
  obtain ⟨rfl, hii⟩ := D.inner_inj hi h.symm
  simp only [pieceThickness, Sum.elim_inr, rung, leftColour, rightColour, hD, hs d i rfl] at hx hy
  rw [(smoothed_table i i' hx hy).1 hi hii.symm]

/-- Outside the thick edges one piece comes to each point. -/
theorem eq_of_pieceHead_eq_of_smoothed (h : D.pieceHead y = D.pieceHead x) : y = x := by
  rcases pieceHead_cases x with ⟨e, he⟩ | ⟨d, i, rfl, hi⟩
  · exact piece_eq_of_head_head (D.isValidPiece_of_present hy) (D.isValidPiece_of_present hx)
      (h.trans he) he
  rcases y with e | ⟨d', i'⟩
  · exact absurd h.symm (D.inner_ne_end d hi e).2
  obtain ⟨rfl, hii⟩ := D.inner_inj hi h.symm
  simp only [pieceThickness, Sum.elim_inr, rung, leftColour, rightColour, hD, hs d i rfl] at hx hy
  rw [(smoothed_table i i' hx hy).2 hi hii.symm]

end Smoothed

section Loop

variable {D : DrawnDiagram} {c : Fin D.numCrossings} {l : Bool}

/-- The circle has three points at least. -/
theorem three_le_loop : 3 ≤ (D.bigonSide l false c c).length := by
  cases l <;> simp [bigonSide, bigonInner]

/-- The pieces of the circle differ. -/
theorem nodup_loop : (D.bigonSide l false c c).Nodup := by
  have hinj : Function.Injective fun k : Fin (D.arcLength (c, !l)) =>
      (.inl (D.succEdge^[k.val + 1] (D.strand (c, !l))) : D.Piece) := fun k k' h =>
    Fin.ext (plain_iterate_inj k.2 k'.2 (Sum.inl_injective h)).2
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨List.nodup_ofFn.2 hinj, ?_, ?_⟩⟩ <;>
    cases l <;> simp [bigonExit, bigonEntry, bigonInner]

variable (hl : D.arcEnd (c, !l) = (c, l))
include hl

/-- A piece of the circle runs to the next point. -/
theorem loopCycle_succ (j : Fin (D.bigonSide l false c c).length) :
    D.loopCycle c l (j + 1) = D.pieceHead ((D.bigonSide l false c c).get j) :=
  ((IsAntiBigon.isPath_side hl false).head_get j).symm

omit hl

variable (hD : ∀ e, D.colour e = 1) {R : D.State} (hR : (R c : ℕ) = 0)
include hD hR

/-- The pieces of the circle have thickness one. -/
theorem pieceThickness_loopCycle {x : D.Piece} (hx : x ∈ D.bigonSide l false c c) :
    D.pieceThickness R x = 1 := by
  rcases IsAntiBigon.mem_side hx with ⟨e, rfl, he⟩ | ⟨d, i, rfl, hd, hi⟩
  · simp [pieceThickness, he, hD]
  · obtain rfl : d = c := hd.elim id id
    simp only [pieceThickness, Sum.elim_inr, rung, leftColour, rightColour, hD, hR]
    exact loop_table l i hi

omit hD in
/-- A piece of the circle is at a smoothed crossing if at any. -/
theorem state_of_mem_loop {x : D.Piece} (hx : x ∈ D.bigonSide l false c c) {d : Fin D.numCrossings}
    {i : Fin 8} (e : x = .inr (d, i)) : (R d : ℕ) = 0 := by
  rcases IsAntiBigon.mem_side hx with ⟨f, rfl, -⟩ | ⟨d', i', rfl, hd, -⟩
  · exact absurd e Sum.inl_ne_inr
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
    rwa [show d' = c from hd.elim id id]

/-- From a point of the circle only its piece goes. -/
theorem eq_get_of_pieceTail {y : D.Piece} (hy : D.pieceThickness R y ≠ 0)
    {j : Fin (D.bigonSide l false c c).length} (h : D.pieceTail y = D.loopCycle c l j) :
    y = (D.bigonSide l false c c).get j :=
  eq_of_pieceTail_eq_of_smoothed hD
    (by rw [pieceThickness_loopCycle hD hR (List.get_mem _ j)]; exact one_ne_zero) hy
    (fun _ _ e => state_of_mem_loop hR (List.get_mem _ j) e) h

/-- To a point of the circle only its piece comes. -/
theorem eq_get_of_pieceHead (hl : D.arcEnd (c, !l) = (c, l)) {y : D.Piece}
    (hy : D.pieceThickness R y ≠ 0) {j : Fin (D.bigonSide l false c c).length}
    (h : D.pieceHead y = D.loopCycle c l j) : y = (D.bigonSide l false c c).get (j - 1) := by
  refine eq_of_pieceHead_eq_of_smoothed hD
    (by rw [pieceThickness_loopCycle hD hR (List.get_mem _ (j - 1))]; exact one_ne_zero) hy
    (fun _ _ e => state_of_mem_loop hR (List.get_mem _ (j - 1)) e) (h.trans ?_)
  rw [← loopCycle_succ hl (j - 1), sub_add_cancel]

/-- The points of the circle differ. -/
theorem loopCycle_injective : Function.Injective (D.loopCycle c l) := fun _ _ h =>
  List.nodup_iff_injective_get.1 nodup_loop <| eq_get_of_pieceTail hD hR
    (by rw [pieceThickness_loopCycle hD hR (List.get_mem _ _)]; exact one_ne_zero) h

omit hD hR

/-- The circle passes no inner point of another crossing. -/
theorem loopCycle_ne_node {d : Fin D.numCrossings} (hd : d ≠ c)
    (j : Fin (D.bigonSide l false c c).length) {k : Fin 8} (hk : 4 ≤ k) :
    D.loopCycle c l j ≠ D.node d k := by
  show D.pieceTail ((D.bigonSide l false c c).get j) ≠ _
  have hx := List.get_mem (D.bigonSide l false c c) j
  generalize (D.bigonSide l false c c).get j = x at hx ⊢
  intro h
  rcases IsAntiBigon.mem_side hx with ⟨e, rfl, -⟩ | ⟨d', i, rfl, hd', -⟩
  · exact (D.inner_ne_end d hk e).1 h.symm
  · exact hd ((D.inner_inj hk h.symm).1.trans (hd'.elim id id))

end Loop

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool}
  (S : CurlStraightening E D' c l) (hD' : ∀ e, D'.colour e = 1) {r : E.State} {R : D'.State}
  (h : S.Agrees r R 0)
include S hD' h

/-- A piece present in the straightened diagram is present with the curl smoothed. -/
theorem thickness_piece_ne_zero {x : E.Piece} (hx : E.pieceThickness r x ≠ 0) :
    D'.pieceThickness R (S.piece x) ≠ 0 := by
  rwa [S.thickness_piece hD' r R h.1 h.2]

variable (hc : D'.arcEnd (c, !l) = (c, l))
include hc

/-- No segment of the straightened diagram ends on the circle. -/
theorem loopCycle_ne_end (i : Fin (E.resolution r).numEdges)
    (j : Fin (D'.bigonSide l false c c).length) :
    (E.resolution r).tail i ≠ D'.loopCycle c l j ∧
      (E.resolution r).head i ≠ D'.loopCycle c l j := by
  have hy := S.thickness_piece_ne_zero hD' h (E.pieceThickness_pieceAt r i)
  constructor <;> intro e
  · exact S.piece_notMem _ (eq_get_of_pieceTail hD' h.2 hy ((S.tail_piece _).trans e) ▸
      List.get_mem _ _)
  · exact S.piece_notMem _ (eq_get_of_pieceHead hD' h.2 hc hy ((S.head_piece _).trans e) ▸
      List.get_mem _ _)

/-- Nothing of it runs along the circle. -/
theorem netFlow_loopCycle (j : Fin (D'.bigonSide l false c c).length) (q : ℝ × ℝ) :
    (E.resolution r).netFlow (D'.loopCycle c l j) q = 0 := by
  simp [PlaneWeb.netFlow, (S.loopCycle_ne_end hD' h hc · j)]

open Classical in
/-- **The step round the circle.**  The diagram pulled straight and the one with the curl smoothed
differ by a step round the circle. -/
theorem isCycleStep_loop (left : Bool) :
    IsCycleStep (E.resolution r) (D'.resolution R) 1 (D'.loopCycle c l) left := by
  have up : ∀ x, ∃ y, D'.pieceThickness R y ≠ 0 ∧
      unionTail (E.resolution r) (D'.resolution R) x = D'.pieceTail y ∧
        unionHead (E.resolution r) (D'.resolution R) x = D'.pieceHead y := by
    rintro (i | i)
    exacts [⟨_, S.thickness_piece_ne_zero hD' h (E.pieceThickness_pieceAt r i),
      (S.tail_piece _).symm, (S.head_piece _).symm⟩,
      ⟨_, D'.pieceThickness_pieceAt R i, rfl, rfl⟩]
  refine ⟨one_pos, three_le_loop, loopCycle_injective hD' h.2, fun p q => ?_, fun x y => ?_,
    fun j q hq hq' hjoin => ?_, fun p => ?_⟩
  · rw [E.netFlow_resolution, D'.netFlow_resolution, Nat.cast_one, one_mul]
    set F : D'.Piece → ℤ := fun y => (D'.pieceThickness R y : ℤ) *
      ((if D'.pieceTail y = p ∧ D'.pieceHead y = q then 1 else 0) -
        if D'.pieceTail y = q ∧ D'.pieceHead y = p then 1 else 0) with hF
    have hon : ∑ y, (if y ∈ D'.bigonSide l false c c then F y else 0) =
        ∑ j, F ((D'.bigonSide l false c c).get j) :=
      (Fintype.sum_of_injective (D'.bigonSide l false c c).get
        (List.nodup_iff_injective_get.1 nodup_loop) (fun j => F ((D'.bigonSide l false c c).get j))
        (fun y => if y ∈ D'.bigonSide l false c c then F y else 0)
        (fun y hy => if_neg fun hm => hy (List.mem_iff_get.1 hm))
        fun j => (if_pos (List.get_mem _ j)).symm).symm
    have hoff : ∑ y, (if y ∈ D'.bigonSide l false c c then 0 else F y) =
        ∑ x, F (S.piece x) :=
      (Fintype.sum_of_injective _ S.piece_injective _ _ (fun y hy => by
        split_ifs with hm
        · rfl
        · by_contra h0
          have hy0 : D'.pieceThickness R y ≠ 0 := fun e => h0 (by simp [hF, e])
          exact hy (S.exists_piece R h.2 y hy0 hm))
        fun x => (if_neg (S.piece_notMem x)).symm).symm
    rw [← Finset.sum_congr rfl fun y _ => (ite_add_ite (y ∈ D'.bigonSide l false c c) (F y) 0 0
      (F y)).trans (by simp), Finset.sum_add_distrib, hon, hoff, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hF, S.thickness_piece hD' r R h.1 h.2, S.tail_piece, S.head_piece]
    · simp only [hF, pieceThickness_loopCycle hD' h.2 (List.get_mem _ _), Nat.cast_one, one_mul,
        Finset.sum_sub_distrib, Finset.sum_boole, loopCycle_succ hc]
      rfl
  · obtain ⟨a, ha, hat, hah⟩ := up x
    obtain ⟨b, hb, hbt, hbh⟩ := up y
    rw [hat, hah, hbt, hbh]
    by_cases hab : a = b
    · exact .inl (by rw [hab])
    · exact .inr (D'.piece_meet R hab ha hb)
  · obtain ⟨x, hx⟩ := exists_union_of_joins hjoin
    obtain ⟨y, hy, hyt, hyh⟩ := up x
    rw [hyt, hyh, Set.pair_eq_pair_iff] at hx
    exfalso
    rcases hx with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · obtain rfl := eq_get_of_pieceTail hD' h.2 hy ht
      exact hq (hh.symm.trans (loopCycle_succ hc j).symm)
    · obtain rfl := eq_get_of_pieceHead hD' h.2 hc hy hh
      exact hq' ht.symm
  · refine le_trans (Set.ncard_le_ncard ?_ ?_) (D'.ncard_neighbours_le p)
    · rintro q ⟨x, hx⟩
      obtain ⟨y, hy, hyt, hyh⟩ := up x
      rw [hyt, hyh] at hx
      exact ⟨y, fun e he => D'.isValidPiece_of_present hy e he, hx⟩
    · refine ((Set.finite_range D'.pieceTail).union (Set.finite_range D'.pieceHead)).subset ?_
      rintro q ⟨x, -, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
      exacts [.inr ⟨x, rfl⟩, .inl ⟨x, rfl⟩]

/-- No circle closes up along the circle of the curl, in either direction of the step. -/
theorem hasExits_loop (left : Bool) :
    HasExits (E.resolution r) (D'.resolution R) (D'.loopCycle c l) ∧
      HasExits (D'.resolution R) (E.resolution r) (D'.loopCycle c l ∘ Fin.rev) := by
  have step := S.isCycleStep_loop hD' h hc left
  have h0 : ∀ j, (E.resolution r).netFlow (D'.loopCycle c l j) (D'.loopCycle c l (j + 1)) = 0 :=
    fun j => S.netFlow_loopCycle hD' h hc j _
  refine ⟨step.hasExits_of_bottom ⟨0, (h0 0).le⟩ ⟨0, (h0 0).ge⟩, ?_⟩
  have h0' : ∀ j, (E.resolution r).netFlow ((D'.loopCycle c l ∘ Fin.rev) j)
      ((D'.loopCycle c l ∘ Fin.rev) (j + 1)) = 0 := fun j =>
    S.netFlow_loopCycle hD' h hc _ _
  exact step.symm.hasExits_of_top ⟨0, (h0' 0).le⟩ ⟨0, (h0' 0).ge⟩

omit hc h hD'

/-- The square of a crossing is the same in both diagrams. -/
theorem squareCycle_crossing (d : Fin E.numCrossings) :
    D'.squareCycle (S.crossing d).1 = E.squareCycle d := by
  unfold DrawnDiagram.squareCycle
  simp only [S.node_eq]
  classical
  exact if_congr (S.positive_iff d) rfl rfl

include hc h hD'

variable {N : ℕ} {d : Fin E.numCrossings} {r' : E.State} {R' : D'.State}
  (h' : S.Agrees r' R' 0) (u : E.IsStepAt d r r') (u' : D'.IsStepAt (S.crossing d).1 R R')
  (hr : IsDualWeb N (E.resolution r)) (hr' : IsDualWeb N (E.resolution r'))
  (hR : IsDualWeb N (D'.resolution R)) (hR' : IsDualWeb N (D'.resolution R'))
  (F : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
include h' hr hr' hR hR'

/-- **Putting the circle in commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_loop (left : Bool) (x : StateSpace N ℤ (E.resolution r)) :
    StateSpace.foamMap N ℤ (D'.stepFoam u')
        (((S.isCycleStep_loop hD' h hc left).slab F).map hr hR x) =
      ((S.isCycleStep_loop hD' h' hc left).slab F).map hr' hR'
        (StateSpace.foamMap N ℤ (E.stepFoam u) x) := by
  obtain ⟨hsq, -⟩ := E.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₀⟩ := hsq.exists_isCycleStep
  obtain ⟨hsq', -⟩ := D'.exists_isSquareStep_stepFoam u'
  obtain ⟨_, k₁⟩ := hsq'.exists_isCycleStep
  have k₁' := S.squareCycle_crossing d ▸ k₁
  have e := (S.isCycleStep_loop hD' h hc left).map_comm (S.isCycleStep_loop hD' h' hc left) k₀ k₁'
    F 1
    (fun i j => by
      rw [← S.squareCycle_crossing d]
      exact ne_squareCycle (fun i _ hk => loopCycle_ne_node
        (Set.mem_singleton_iff.not.1 (S.crossing d).2) i hk) i j)
    (S.hasExits_loop hD' h hc left).1
    (S.squareCycle_crossing d ▸ hasExits_squareCycle (S.crossing d).1
      (D'.isThinning_pieceThickness R) (D'.isThinning_pieceThickness R'))
    hr hr' hR hR'
  rw [map_squareCycle u k₀] at e
  have e' : (k₁'.slab 1).map hR hR' = StateSpace.foamMap N ℤ (D'.stepFoam u') := by
    refine Eq.trans ?_ (map_squareCycle u' k₁ hR hR')
    congr 2; simp [S.squareCycle_crossing d]
  rw [e'] at e
  exact LinearMap.congr_fun e x

/-- **Taking it out commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_loop_symm (left : Bool) (x : StateSpace N ℤ (D'.resolution R)) :
    StateSpace.foamMap N ℤ (E.stepFoam u)
        (((S.isCycleStep_loop hD' h hc left).symm.slab F).map hR hr x) =
      ((S.isCycleStep_loop hD' h' hc left).symm.slab F).map hR' hr'
        (StateSpace.foamMap N ℤ (D'.stepFoam u') x) := by
  obtain ⟨hsq, -⟩ := E.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₀⟩ := hsq.exists_isCycleStep
  obtain ⟨hsq', -⟩ := D'.exists_isSquareStep_stepFoam u'
  obtain ⟨_, k₁⟩ := hsq'.exists_isCycleStep
  have k₁' := S.squareCycle_crossing d ▸ k₁
  have e := (S.isCycleStep_loop hD' h hc left).symm.map_comm
    (S.isCycleStep_loop hD' h' hc left).symm k₁' k₀ F 1
    (fun i j => by
      rw [← S.squareCycle_crossing d]
      exact ne_squareCycle (fun i _ hk => loopCycle_ne_node
        (Set.mem_singleton_iff.not.1 (S.crossing d).2) i hk) i.rev j)
    (S.hasExits_loop hD' h hc left).2
    (hasExits_squareCycle d (E.isThinning_pieceThickness r) (E.isThinning_pieceThickness r'))
    hR hR' hr hr'
  have e' : (k₁'.slab 1).map hR hR' = StateSpace.foamMap N ℤ (D'.stepFoam u') := by
    refine Eq.trans ?_ (map_squareCycle u' k₁ hR hR')
    congr 2; simp [S.squareCycle_crossing d]
  rw [map_squareCycle u k₀, e'] at e
  exact LinearMap.congr_fun e x

end CurlStraightening

end DrawnDiagram

end GlFoam
