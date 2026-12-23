/-
A standard curl inside the disc of any pair of diagrams.
-/
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurl
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstStraight

/-!
# Diagrams with a standard curl in the disc

Where one diagram is the standard strand in the disc and the other, the same outside, is the
standard curl there, the first is the second pulled straight, whatever lies outside, and the
resolutions at the smoothed curl differ by a step round the convex pentagon of the loop.

* `FoamCat.StandardCurl.nodePoints`: the ladder of the crossing.
* `FoamCat.StandardCurl.exists_crossing`: the crossing in such a diagram.
* `FoamCat.StandardCurl.exists_loop`: the pieces of its loop.
* `FoamCat.StandardCurl.exists_curlStraightening`: the straightening.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

namespace StandardCurl

/-- The points of the ladder of the crossing of the standard curl. -/
def nodePoints : Fin 8 → ℤ × ℤ :=
  ![(0, 0), (4, 0), (4, 4), (0, 4), (1, 1), (3, 1), (3, 3), (1, 3)]

/-- The corners of the loop of the standard curl, in the order of its pieces. -/
def pentagon : Fin 5 → ℤ × ℤ := ![(1, 3), (0, 4), (-1, 2), (0, 0), (1, 1)]

/-- The ladder of the crossing of the standard curl. -/
theorem node_curl (pos : Bool) (c : Fin (curl pos).numCrossings) (k : Fin 8) :
    (curl pos).node c k = intPoint (nodePoints k) := by
  unfold DrawnDiagram.node DrawnDiagram.leftStrand DrawnDiagram.rightStrand
  by_cases h : (curl pos).IsPositive c
  all_goals
    have h' := h
    rw [isPositive_curl] at h'
    simp only [h, if_true, if_false]
    cases pos <;> simp at h'
    fin_cases k <;>
      simp [ladderNode, ladderCentre, halfway, intPoint, nodePoints, curlPoints] <;> norm_num

/-- The straight strand runs along three pieces of the ladder. -/
theorem strand_piece : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 → ∃ i ∈ ([1, 3, 6] : List (Fin 8)),
    nodePoints (ladderSource i) = strandPoints e ∧
      nodePoints (ladderTarget i) = strandPoints (e + 1) := by
  decide

variable {E E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hA : AgreeOutside E E' disc m)
  (hs : SameInside strand E disc 0 m) (hs' : SameInside (curl pos) E' disc 0 m)

include hs in
/-- There are no crossings but those outside. -/
theorem numCrossings_eq : E.numCrossings = m := by
  have h : (0 : ℕ) + m = E.numCrossings + 0 := hs.2.1
  omega

include hs' in
/-- There is one crossing more. -/
theorem numCrossings_succ : E'.numCrossings = m + 1 := by
  have h : (1 : ℕ) + m = E'.numCrossings + 0 := hs'.2.1
  omega

/-- The crossing in the disc. -/
def crossingIndex : Fin E'.numCrossings := ⟨m, by
  have := numCrossings_succ hs'; omega⟩

include hs' in
/-- **The crossing in the disc** has the ladder and the sign of the standard curl. -/
theorem exists_crossing :
    (∀ k, E'.node (crossingIndex hs') k = intPoint (nodePoints k)) ∧
      (E'.IsPositive (crossingIndex hs') ↔ pos = true) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs'.2.2 (0 : Fin 1) (crossingIndex hs') (Nat.zero_le _)
    (by simp [crossingIndex])
  obtain ⟨hn, hp⟩ := node_congr h₁ h₂ h₃ h₄
  exact ⟨fun k => by rw [← node_curl pos (0 : Fin 1) k, hn],
    hp.symm.trans (isPositive_curl pos (0 : Fin 1))⟩

include hA hs' in
/-- The two plain segments of the loop. -/
theorem exists_loopSegment (i : Fin 6) (hi : i = 1 ∨ i = 2) :
    ∃ e, InDisc E' disc e ∧ E'.IsPlain e ∧ E'.tail e = intPoint (curlPoints i) ∧
      E'.head e = intPoint (curlPoints (i + 1)) := by
  obtain ⟨e, he, ht, hh⟩ := exists_inDisc_of_sameInside hs'
    ((inDisc_curl pos i).2 (by rcases hi with rfl | rfl <;> decide))
  refine ⟨e, he, isPlain_of_sameInside hA.1.convex hA.2.2.1 hs' hA.2.2.2.2.2.2.1 he ht
    (fun c => ?_), ht.symm, hh.symm⟩
  cases pos <;> rcases hi with rfl | rfl <;> simp

include hA hs' in
/-- **The pieces of the loop.** -/
theorem exists_loop : ∃ a b : Fin E'.numEdges,
    E'.tail a = intPoint (0, 4) ∧ E'.head a = intPoint (-1, 2) ∧
    E'.tail b = intPoint (-1, 2) ∧ E'.head b = intPoint (0, 0) ∧
    E'.arcEnd (crossingIndex hs', !true) = (crossingIndex hs', true) ∧
    E'.bigonSide true false (crossingIndex hs') (crossingIndex hs') =
      [.inr (crossingIndex hs', 7), .inl a, .inl b, .inr (crossingIndex hs', 0),
        .inr (crossingIndex hs', 2)] := by
  obtain ⟨a, -, hap, hat, hah⟩ := exists_loopSegment hA hs' 1 (.inl rfl)
  obtain ⟨b, -, hbp, hbt, hbh⟩ := exists_loopSegment hA hs' 2 (.inr rfl)
  obtain ⟨hn, -⟩ := exists_crossing hs'
  set c := crossingIndex hs'
  have hnext : ∀ {x y}, E'.head x = E'.tail y → E'.succEdge x = y := fun h =>
    E'.tail_injective ((E'.tail_succEdge _).trans h)
  have s₁ : E'.succEdge (E'.strand (c, !true)) = a := hnext (by
    show E'.node c 3 = _
    rw [hn, hat]; rfl)
  have s₂ : E'.succEdge a = b := hnext (by rw [hah, hbt]; rfl)
  have s₃ : E'.succEdge b = E'.strand (c, true) := hnext (by
    show _ = E'.node c 0
    rw [hn, hbh]; rfl)
  have plain : ∀ j < 2, E'.IsPlain (E'.succEdge^[j + 1] (E'.strand (c, !true))) := by
    intro j hj
    interval_cases j
    · show E'.IsPlain (E'.succEdge (E'.strand (c, !true)))
      rw [s₁]
      exact hap
    · show E'.IsPlain (E'.succEdge (E'.succEdge (E'.strand (c, !true))))
      rw [s₁, s₂]
      exact hbp
  have three : E'.succEdge^[2 + 1] (E'.strand (c, !true)) = E'.strand (c, true) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s₁, s₂, s₃]
  have hlen : E'.arcLength (c, !true) = 2 := by
    classical
    refine (Nat.find_eq_iff _).2 ⟨?_, fun j hj h => h (plain j hj)⟩
    rw [three]
    exact E'.not_isPlain_strand _
  refine ⟨a, b, hat, hah, hbt, hbh, arcEnd_eq_of_iterate three plain, ?_⟩
  rw [bigonSide, List.ofFn_congr hlen]
  have e₁ : E'.succEdge^[1] (E'.strand (c, !true)) = a := by simpa using s₁
  have e₂ : E'.succEdge^[2] (E'.strand (c, !true)) = b := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s₁, s₂]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_cast, Fin.val_zero, Fin.val_succ, bigonExit, bigonEntry, bigonInner, cond_true,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, zero_add, e₁, e₂]

include hA hs in
/-- A segment of the straight diagram in the disc is one of the three pieces. -/
theorem exists_strandPiece {e : Fin E.numEdges} (he : InDisc E disc e) :
    E.IsPlain e ∧ ∃ i ∈ ([1, 3, 6] : List (Fin 8)),
      E.tail e = intPoint (nodePoints (ladderSource i)) ∧
      E.head e = intPoint (nodePoints (ladderTarget i)) := by
  obtain ⟨e₀, he₀, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm hs) he
  obtain ⟨i, hi, hit, hih⟩ := strand_piece e₀ ((inDisc_strand e₀).1 he₀)
  refine ⟨fun d => ?_, i, hi, by rw [hit, ht], by rw [hih, hh]⟩
  obtain ⟨ho, hu⟩ := not_inDisc_of_outer hA.1.convex hA.2.2.1 hA.2.2.2.2.2.1
    (show (d : ℕ) < m from lt_of_lt_of_eq d.2 (numCrossings_eq hs))
  exact ⟨fun h => ho (h ▸ he), fun h => hu (h ▸ he)⟩

include hA hs in
/-- A segment outside corresponds to one that is plain exactly if it is. -/
theorem exists_outerSegment {e : Fin E.numEdges} (he : ¬InDisc E disc e) :
    ∃ e', ¬InDisc E' disc e' ∧ E.tail e = E'.tail e' ∧ E.head e = E'.head e' ∧
      (E.IsPlain e ↔ E'.IsPlain e') := by
  obtain ⟨e', he', ht, hh⟩ := hA.exists_not_inDisc he
  obtain ⟨-, -, -, -, -, hf, hf', -, hx⟩ := hA
  refine ⟨e', he', ht, hh, fun hp d => ?_, fun hp d => ?_⟩
  · by_cases hd : (d : ℕ) < m
    · obtain ⟨q₁, -, q₃, -⟩ := hx ⟨d, hd.trans_le hf.1⟩ d rfl hd
      exact ⟨fun q => (hp _).1 (E.tail_injective (by rw [q₁, q, ht])),
        fun q => (hp _).2 (E.tail_injective (by rw [q₃, q, ht]))⟩
    · obtain ⟨ho, hu⟩ := hf'.2.2.2 d (not_lt.1 hd)
      exact ⟨fun q => he' (q ▸ ho), fun q => he' (q ▸ hu)⟩
  · have hd : (d : ℕ) < m := lt_of_lt_of_eq d.2 (numCrossings_eq hs)
    obtain ⟨q₁, -, q₃, -⟩ := hx d ⟨d, hd.trans_le hf'.1⟩ rfl hd
    exact ⟨fun q => (hp _).1 (E'.tail_injective (by rw [← q₁, q, ht])),
      fun q => (hp _).2 (E'.tail_injective (by rw [← q₃, q, ht]))⟩

include hA hs hs' in
/-- **The strand is the curl pulled straight.** -/
theorem exists_curlStraightening :
    ∃ S : CurlStraightening E E' (crossingIndex hs') true,
      ∀ d : Fin E.numCrossings, ((S.crossing d).1 : ℕ) = d := by
  classical
  have hN := numCrossings_eq hs
  have hN' := numCrossings_succ hs'
  obtain ⟨hn, -⟩ := exists_crossing hs'
  obtain ⟨a, b, hat, hah, hbt, hbh, -, hside⟩ := exists_loop hA hs'
  set c := crossingIndex hs' with hcdef
  have hlt : ∀ d : Fin E.numCrossings, (d : ℕ) < m := fun d => lt_of_lt_of_eq d.2 hN
  let up : Fin E.numCrossings ≃ {d // d ∉ ({c} : Set (Fin E'.numCrossings))} :=
    { toFun := fun d => ⟨⟨d, by omega⟩, fun h => by
        have := congrArg Fin.val (Set.mem_singleton_iff.1 h)
        simp [c, crossingIndex] at this
        have := hlt d; omega⟩
      invFun := fun d => ⟨(d.1 : ℕ), by
        have h₁ := d.1.2
        have h₂ : (d.1 : ℕ) ≠ m := fun h => d.2 (Fin.ext h)
        omega⟩
      left_inv := fun d => Fin.ext rfl
      right_inv := fun d => Subtype.ext (Fin.ext rfl) }
  have hcong : ∀ d, E'.node (up d).1 = E.node d ∧ (E'.IsPositive (up d).1 ↔ E.IsPositive d) :=
    fun d => by
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hA.2.2.2.2.2.2.2.2 d (up d).1 rfl (hlt d)
    exact node_congr q₁.symm q₂.symm q₃.symm q₄.symm
  have hin : ∀ e, InDisc E disc e → ∃ i ∈ ([1, 3, 6] : List (Fin 8)),
      E.tail e = E'.node c (ladderSource i) ∧ E.head e = E'.node c (ladderTarget i) :=
    fun e he => by
    obtain ⟨-, i, hi, ht, hh⟩ := exists_strandPiece hA hs he
    exact ⟨i, hi, by rw [hn, ht], by rw [hn, hh]⟩
  choose ι hι hιt hιh using hin
  choose σ hσ hσt hσh hσp using fun e he => exists_outerSegment hA hs (e := e) he
  let piece : E.Piece → E'.Piece := Sum.elim
    (fun e => if h : InDisc E disc e then .inr (c, ι e h) else .inl (σ e h))
    fun x => .inr ((up x.1).1, x.2)
  have htail : ∀ x, E'.pieceTail (piece x) = E.pieceTail x := by
    rintro (e | ⟨d, i⟩)
    · simp only [piece, Sum.elim_inl]
      split_ifs with h
      · exact (hιt e h).symm
      · exact (hσt e h).symm
    · show E'.node (up d).1 _ = E.node d _
      rw [(hcong d).1]
  have hhead : ∀ x, E'.pieceHead (piece x) = E.pieceHead x := by
    rintro (e | ⟨d, i⟩)
    · simp only [piece, Sum.elim_inl]
      split_ifs with h
      · exact (hιh e h).symm
      · exact (hσh e h).symm
    · show E'.node (up d).1 _ = E.node d _
      rw [(hcong d).1]
  have hinj : Function.Injective piece := by
    rintro (e | ⟨d, i⟩) (e₂ | ⟨d₂, i₂⟩) h
    · have := htail (.inl e)
      rw [h, htail] at this
      exact congrArg Sum.inl (E.tail_injective this.symm)
    · simp only [piece, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h with h'
      exact absurd (Prod.mk.inj (Sum.inr_injective h)).1.symm (up d₂).2
    · simp only [piece, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h with h'
      exact absurd (Prod.mk.inj (Sum.inr_injective h)).1 (up d).2
    · simp only [piece, Sum.elim_inr] at h
      obtain ⟨h₁, rfl⟩ := Prod.mk.inj (Sum.inr_injective h)
      rw [up.injective (Subtype.ext h₁)]
  refine ⟨{
    crossing := up
    positive_iff := fun d => (hcong d).2
    node_eq := fun d k => congrFun (hcong d).1 k
    colour_eq := fun _ => hA.2.2.2.1
    piece := piece
    piece_injective := hinj
    piece_inr := fun _ _ => rfl
    tail_piece := htail
    head_piece := hhead
    thickness_piece := fun hD r R hr hc x => ?_
    piece_notMem := fun x => ?_
    exists_piece := fun R hR y hy hy' => ?_ }, fun _ => rfl⟩
  · have hE := hA.2.2.2.1
    rcases x with e | ⟨d, i⟩
    · simp only [piece, Sum.elim_inl]
      split_ifs with h
      · rw [pieceThickness_ladder hD, hc]
        simp only [DrawnDiagram.pieceThickness, Sum.elim_inl, (exists_strandPiece hA hs h).1,
          if_true, hE e]
        have := hι e h
        generalize ι e h = j at this ⊢
        revert this j
        decide
      · simp only [DrawnDiagram.pieceThickness, Sum.elim_inl, hσp e h, hD, hE e]
    · show E'.pieceThickness R (.inr ((up d).1, i)) = _
      rw [pieceThickness_ladder hD, pieceThickness_ladder hE, hr d]
  · rw [hside]
    rcases x with e | ⟨d, i⟩
    · simp only [piece, Sum.elim_inl]
      split_ifs with h
      · have := hι e h
        generalize ι e h = j at this ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl <;> simp
      · have hab : InDisc E' disc a ∧ InDisc E' disc b := by
          constructor <;> constructor <;> simp only [hat, hah, hbt, hbh]
          exacts [(curlPoints_mem 1).2 (by decide), (curlPoints_mem 2).2 (by decide),
            (curlPoints_mem 2).2 (by decide), (curlPoints_mem 3).2 (by decide)]
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, or_false,
          false_or]
        rintro (q | q)
        exacts [hσ e h (q ▸ hab.1), hσ e h (q ▸ hab.2)]
    · simp only [piece, Sum.elim_inr, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
        List.not_mem_nil, or_false, false_or]
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact (up d).2 h
  · rcases y with e | ⟨d, i⟩
    · have hplain := E'.isPlain_of_present R hy
      by_cases he : InDisc E' disc e
      · exfalso
        obtain ⟨(e₀ : Fin 6), he₀, ht, hh⟩ :=
          exists_inDisc_of_sameInside (sameInside_symm hs') he
        have h4 := (inDisc_curl pos e₀).1 he₀
        have hte : ∀ {f}, E'.tail f = E'.tail e → e = f := fun h => (E'.tail_injective h).symm
        rw [hside] at hy'
        fin_cases e₀
        · obtain rfl := hte (f := E'.rightStrand c) (by
            show E'.node c 1 = _
            rw [hn, ht]; rfl)
          exact E'.not_isPlain_strand (c, false) hplain
        · obtain rfl := hte (f := a) (by rw [hat, ht]; rfl)
          simp at hy'
        · obtain rfl := hte (f := b) (by rw [hbt, ht]; rfl)
          simp at hy'
        · obtain rfl := hte (f := E'.leftStrand c) (by
            show E'.node c 0 = _
            rw [hn, ht]; rfl)
          exact E'.not_isPlain_strand (c, true) hplain
        · simp at h4
        · simp at h4
      · obtain ⟨e₀, he₀, ht, -⟩ := hA.symm.exists_not_inDisc he
        refine ⟨.inl e₀, ?_⟩
        simp only [piece, Sum.elim_inl, dif_neg he₀]
        exact congrArg Sum.inl (E'.tail_injective (by rw [← hσt e₀ he₀, ht]))
    · by_cases hd : d = c
      · subst hd
        rw [pieceThickness_ladder (fun e => hA.2.2.2.2.1 e), hR] at hy
        rw [hside] at hy'
        obtain hi : i = 1 ∨ i = 3 ∨ i = 6 := by
          revert hy hy'
          fin_cases i <;> simp [ladderLabel]
        obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin 5, (e₀ ≠ 3 ∧ e₀ ≠ 4) ∧
            strandPoints e₀ = nodePoints (ladderSource i) := by
          rcases hi with rfl | rfl | rfl <;> decide
        obtain ⟨e, hin', ht, -⟩ := exists_inDisc_of_sameInside hs ((inDisc_strand e₀).2 he₀.1)
        refine ⟨.inl e, ?_⟩
        simp only [piece, Sum.elim_inl, dif_pos hin']
        have h₁ := hιt e hin'
        rw [← ht, hn] at h₁
        have h₂ : nodePoints (ladderSource (ι e hin')) = nodePoints (ladderSource i) :=
          (intPoint_injective h₁).symm.trans he₀.2
        have := hι e hin'
        congr 2
        revert h₂ this hi
        generalize ι e hin' = j
        clear hy hy' he₀ h₁
        revert i j
        decide
      · exact ⟨.inr (up.symm ⟨d, hd⟩, i), by simp [piece]⟩

end StandardCurl

end FoamCat
