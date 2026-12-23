/-
The steps round a bigon of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonWalk
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceCorners

/-!
# The steps round a bigon

The resolution with two thick edges at the ends of a bigon, and the one with the last of them
smoothed, both differ by a cycle step from the web in which the bigon has collapsed.  The cycles
bound on their right: at their three-valent points the third piece leaves them outwards.

* `GlFoam.BraidDrawing.IsBigon.collapsedWeb`: the web with one long thick edge.
* `GlFoam.BraidDrawing.IsBigon.isCycleStep_digon`, `GlFoam.BraidDrawing.IsBigon.isCycleStep_move`:
  the two steps.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The relation of a clear corner on the right of a walk. -/
abbrev Clear (S : (diagram w).Piece → Prop) (s s' : (diagram w).Piece × Bool) : Prop :=
  (diagram w).IsClearCorner S false s s'

variable {w} {S : (diagram w).Piece → Prop}

/-- The ends of a step as points. -/
theorem stepEnd_true (x : (diagram w).Piece) :
    (diagram w).stepEnd (x, true) = ptPos w (headPt w x) := pieceHead_eq w x

/-- The ends of a step as points. -/
theorem stepEnd_false (x : (diagram w).Piece) :
    (diagram w).stepEnd (x, false) = ptPos w (tailPt w x) := pieceTail_eq w x

/-- The ends of a step as points. -/
theorem stepStart_true (x : (diagram w).Piece) :
    (diagram w).stepStart (x, true) = ptPos w (tailPt w x) := pieceTail_eq w x

/-- The ends of a step as points. -/
theorem stepStart_false (x : (diagram w).Piece) :
    (diagram w).stepStart (x, false) = ptPos w (headPt w x) := pieceHead_eq w x

/-- A corner is clear if at its point the pieces in `S` are those of the two steps or leave it
outwards. -/
theorem clear_of_point {s s' : (diagram w).Piece × Bool} {P : Pt w}
    (hs : (diagram w).stepEnd s = ptPos w P) (hs' : (diagram w).stepStart s' = ptPos w P)
    (hz : ∀ z q, S z → (tailPt w z = P ∧ headPt w z = q ∨ tailPt w z = q ∧ headPt w z = P) →
      z ≠ s.1 → z ≠ s'.1 →
        TurnsLeft ((diagram w).stepStart s - ptPos w P) ((diagram w).stepEnd s' - ptPos w P)
          (ptPos w q - ptPos w P)) : Clear w S s s' := by
  refine ⟨hs.trans hs'.symm, fun z hS q hq h₁ h₂ => ?_⟩
  rw [hs', pieceTail_eq, pieceHead_eq] at hq
  rw [hs']
  simp only [Bool.false_eq_true, if_false]
  rcases Sym2.eq_iff.1 hq with ⟨e, rfl⟩ | ⟨rfl, e⟩
  · exact hz z _ hS (.inl ⟨ptPos_injective w e, rfl⟩) h₁ h₂
  · exact hz z _ hS (.inr ⟨rfl, ptPos_injective w e⟩) h₁ h₂

/-- A piece with an inner point of a ladder as an end is one of that ladder. -/
theorem eq_ladderPiece_of_pt {z : (diagram w).Piece} {d : Fin w.length} {t : Fin 4} {q : Pt w}
    (hq : tailPt w z = .inr (d, t) ∧ headPt w z = q ∨ tailPt w z = q ∧ headPt w z = .inr (d, t)) :
    ∃ k, z = ladderPiece w d k ∧
      ((ladderSource k).1 = t.1 + 4 ∨ (ladderTarget k).1 = t.1 + 4) := by
  rcases z with e | ⟨d', k⟩
  · simp [tailPt, headPt] at hq
  change Fin w.length at d'
  rcases hq with ⟨hq, -⟩ | ⟨-, hq⟩ <;> obtain ⟨rfl, hk⟩ := ladderPt_inr w hq
  exacts [⟨k, rfl, .inl hk⟩, ⟨k, rfl, .inr hk⟩]

/-- Along a run the corners are clear where all corners between present pieces are. -/
theorem isChain_of_isRun {R : (diagram w).Piece → (diagram w).Piece → Prop} :
    ∀ {l : List (diagram w).Piece} {P Q : Pt w}, IsRun w l P Q →
      (∀ x ∈ l.dropLast, ∀ y ∈ l, headPt w x = tailPt w y → R x y) → List.IsChain R l
  | [], _, _, _, _ => List.isChain_nil
  | [x], _, _, _, _ => List.isChain_singleton x
  | x :: y :: l, _, _, ⟨_, hy, hl⟩, hR =>
    List.isChain_cons_cons.2 ⟨hR x (by simp) y (by simp) hy.symm,
      isChain_of_isRun (l := y :: l) ⟨rfl, hl⟩ fun a ha b hb => hR a
        (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ ha)
        b (List.mem_cons_of_mem _ hb)⟩

variable {c c' : Fin w.length} {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The pieces of either resolution that meet at a corner of a side are those of its steps. -/
theorem eq_of_side {x y z : (diagram w).Piece}
    (hx : x ∈ ladderPiece w c 7 :: betweenPieces w c c' (hi w c) ∨
      x ∈ ladderPiece w c 6 :: betweenPieces w c c' (lo w c))
    (hy : y ∈ leftSide w c c' ∨ y ∈ rightSide w c c') (hxy : headPt w x = tailPt w y)
    (hz : (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0)
    (he : tailPt w z = headPt w x ∨ headPt w z = headPt w x) : z = x ∨ z = y := by
  have hx' : x ∈ leftSide w c c' ∨ x ∈ rightSide w c c' :=
    hx.imp (fun e => List.mem_append_left _ e) fun e => List.mem_append_left _ e
  have smooth : ∀ s, s = r ∨ s = r' → ∀ d t, headPt w x = .inr (d, t) → wide w s d = false := by
    intro s hs d t hd
    have hn : 2 * c.1 + 1 + (2 * c'.1 - (2 * c.1 + 1)) ≤ 2 * w.length := by
      have := c'.isLt
      have : c.1 < c'.1 := h.lt
      omega
    rcases hx with hx | hx <;> rcases List.mem_cons.1 hx with rfl | hx'
    · simp [pts_ladderPiece, ladderPt, ladderTarget] at hd
    · exact wide_eq_false_of_headPt w hn (h.free hs (.inr rfl)) hx' hd
    · simp [pts_ladderPiece, ladderPt, ladderTarget] at hd
    · exact wide_eq_false_of_headPt w hn (h.free hs (.inl rfl)) hx' hd
  obtain ⟨s, hs, hzs⟩ : ∃ s, (s = r ∨ s = r') ∧ (diagram w).pieceThickness s z ≠ 0 :=
    hz.elim (fun e => ⟨r, .inl rfl, e⟩) fun e => ⟨r', .inr rfl, e⟩
  have hxs : (diagram w).pieceThickness s x ≠ 0 := by simp [h.thickness_side hs hx']
  have hys : (diagram w).pieceThickness s y ≠ 0 := by simp [h.thickness_side hs hy]
  rcases he with he | he
  · exact .inr (eq_of_tailPt_eq w s hzs hys (he.trans hxy) fun d t hd =>
      smooth s hs d t (he ▸ hd))
  · exact .inl (eq_of_headPt_eq w s hzs hxs he fun d t hd => smooth s hs d t (he ▸ hd))

/-- The corners along a side are clear. -/
theorem isChain_side (hS : ∀ z, S z →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0) :
    List.IsChain (fun x y => Clear w S (x, true) (y, true)) (leftSide w c c') ∧
      List.IsChain (fun x y => Clear w S (y, false) (x, false)) (rightSide w c c') := by
  constructor
  · refine isChain_of_isRun h.isRun_left fun x hx y hy hxy => ?_
    rw [leftSide, List.dropLast_concat] at hx
    refine clear_of_point (P := headPt w x) (pieceHead_eq w x)
      ((pieceTail_eq w y).trans (by rw [hxy]))
      fun z q hz hq hn hn' => absurd ?_ (not_or.2 ⟨hn, hn'⟩)
    exact h.eq_of_side (.inl hx) (.inl hy) hxy (hS z hz) (hq.imp And.left And.right)
  · refine isChain_of_isRun h.isRun_right fun x hx y hy hxy => ?_
    rw [rightSide, List.dropLast_concat] at hx
    refine clear_of_point (P := headPt w x) ((pieceTail_eq w y).trans (by rw [hxy]))
      (pieceHead_eq w x) fun z q hz hq hn hn' => absurd ?_ (not_or.2 ⟨hn', hn⟩)
    exact h.eq_of_side (.inr hx) (.inr hy) hxy (hS z hz) (hq.imp And.left And.right)

/-- The corners of a walk round the bigon are clear if those off its sides are. -/
theorem isChain_round (hS : ∀ z, S z →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0)
    {mid : List ((diagram w).Piece × Bool)}
    (first : Clear w S (ladderPiece w c 5, false) (ladderPiece w c 7, true))
    (middle : List.IsChain (Clear w S)
      ((ladderPiece w c' 0, true) :: (mid ++ [(ladderPiece w c' 1, false)])))
    (last : Clear w S (ladderPiece w c 6, false) (ladderPiece w c 5, false)) :
    List.IsChain (Clear w S) ((ladderPiece w c 5, false) ::
      (roundSteps w c c' mid ++ [(ladderPiece w c 5, false)])) := by
  obtain ⟨hl, hr⟩ := h.isChain_side hS
  rw [← List.isChain_map (R := Clear w S) (f := fun x => (x, true))] at hl
  have hr' : List.IsChain (Clear w S) ((rightSide w c c').reverse.map (·, false)) := by
    rw [List.isChain_map, List.isChain_reverse]
    exact hr
  have el : (leftSide w c c').map (·, true) = ((ladderPiece w c 7, true) ::
      (betweenPieces w c c' (hi w c)).map (·, true)) ++ [(ladderPiece w c' 0, true)] := by
    simp [leftSide]
  have er : (rightSide w c c').reverse.map (·, false) = (ladderPiece w c' 1, false) ::
      ((betweenPieces w c c' (lo w c)).reverse.map (·, false) ++ [(ladderPiece w c 6, false)]) := by
    simp [rightSide]
  rw [el] at hl
  rw [er] at hr'
  simp only [roundSteps, el, er, List.cons_append, List.append_assoc, List.nil_append]
  simp only [List.cons_append] at hl
  refine List.isChain_cons_cons.2 ⟨first, ?_⟩
  rw [← List.cons_append]
  refine List.isChain_split.2 ⟨by simpa using hl, ?_⟩
  rw [← List.cons_append]
  refine List.isChain_split.2 ⟨middle, ?_⟩
  rw [List.append_cons]
  refine List.isChain_append.2 ⟨hr', List.isChain_singleton _, fun x hx y hy => ?_⟩
  simp only [← List.cons_append, List.getLast?_concat, List.head?_cons, Option.mem_def,
    Option.some.injEq] at hx hy
  subst hx hy
  exact last

omit h in
/-- The corner above the first thick edge on the left. -/
theorem clear_first (S : (diagram w).Piece → Prop) :
    Clear w S (ladderPiece w c 5, false) (ladderPiece w c 7, true) := by
  refine clear_of_point (P := .inr (c, 3)) (stepEnd_false _) (stepStart_true _) ?_
  intro z q hz hq hn hn'
  obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
  fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
  · obtain rfl : q = .inr (c, 0) := by
      simpa [pts_ladderPiece, ladderPt, ladderSource, ladderTarget, eq_comm] using hq
    show TurnsLeft ((diagram w).node c 6 - ptPos w (ladderPt w c 7))
      ((diagram w).node c 3 - ptPos w (ladderPt w c 7))
      (ptPos w (ladderPt w c 4) - ptPos w (ladderPt w c 7))
    simp only [ptPos_ladderPt]
    exact ((diagram w).turnsLeft_node_seven c).rotate.rotate

/-- The corner above the first thick edge on the right. -/
theorem clear_last (S : (diagram w).Piece → Prop) (hS : ∀ z, S z →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0) :
    Clear w S (ladderPiece w c 6, false) (ladderPiece w c 5, false) := by
  refine clear_of_point (P := .inr (c, 2)) (stepEnd_false _) (stepStart_false _) ?_
  intro z q hz hq hn hn'
  obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
  fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
  · refine absurd (hS _ hz) ?_
    simp [thickness_ladderPiece, h.first, h.first']

/-- The corners at the last thick edge. -/
theorem chain_digon (S : (diagram w).Piece → Prop)
    (hS : ∀ z, S z → (diagram w).pieceThickness r' z ≠ 0) :
    List.IsChain (Clear w S) ((ladderPiece w c' 0, true) ::
      ([(ladderPiece w c' 4, false)] ++ [(ladderPiece w c' 1, false)])) := by
  refine List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_singleton _⟩⟩
  · refine clear_of_point (P := .inr (c', 0)) (stepEnd_true _) (stepStart_false _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · obtain rfl : q = .inr (c', 3) := by
        simpa [pts_ladderPiece, ladderPt, ladderSource, ladderTarget, eq_comm] using hq
      show TurnsLeft ((diagram w).node c' 0 - ptPos w (ladderPt w c' 4))
        ((diagram w).node c' 5 - ptPos w (ladderPt w c' 4))
        (ptPos w (ladderPt w c' 7) - ptPos w (ladderPt w c' 4))
      simp only [ptPos_ladderPt]
      exact ((diagram w).turnsLeft_node_four c')
  · refine clear_of_point (P := .inr (c', 1)) (stepEnd_false _) (stepStart_false _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · refine absurd (hS _ hz) ?_
      simp [thickness_ladderPiece, h.last']

/-- The corners at the smoothed last crossing. -/
theorem chain_move (S : (diagram w).Piece → Prop)
    (hS : ∀ z, S z → (diagram w).pieceThickness r z ≠ 0 ∨ z = ladderPiece w c' 5) :
    List.IsChain (Clear w S) ((ladderPiece w c' 0, true) ::
      ([(ladderPiece w c' 2, true), (ladderPiece w c' 5, true), (ladderPiece w c' 3, false)] ++
        [(ladderPiece w c' 1, false)])) := by
  have h4 : ¬ S (ladderPiece w c' 4) := fun e => by
    rcases hS _ e with e | e
    · simp [thickness_ladderPiece, h.last] at e
    · exact absurd ((ladderPiece_inj w).1 e).2 (by decide)
  refine List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_, List.isChain_cons_cons.2 ⟨?_,
    List.isChain_cons_cons.2 ⟨?_, List.isChain_singleton _⟩⟩⟩⟩
  · refine clear_of_point (P := .inr (c', 0)) (stepEnd_true _) (stepStart_true _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · exact absurd hz h4
  · refine clear_of_point (P := .inr (c', 3)) (stepEnd_true _) (stepStart_true _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · obtain rfl : q = .inl (rowBelow w c', hi w c') := by
        simpa [pts_ladderPiece, ladderPt, ladderSource, ladderTarget, eq_comm] using hq
      show TurnsLeft ((diagram w).node c' 4 - ptPos w (ladderPt w c' 7))
        ((diagram w).node c' 6 - ptPos w (ladderPt w c' 7))
        (ptPos w (ladderPt w c' 3) - ptPos w (ladderPt w c' 7))
      simp only [ptPos_ladderPt]
      exact ((diagram w).turnsLeft_node_seven c').rotate
  · refine clear_of_point (P := .inr (c', 2)) (stepEnd_true _) (stepStart_false _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · obtain rfl : q = .inl (rowBelow w c', lo w c') := by
        simpa [pts_ladderPiece, ladderPt, ladderSource, ladderTarget, eq_comm] using hq
      show TurnsLeft ((diagram w).node c' 7 - ptPos w (ladderPt w c' 6))
        ((diagram w).node c' 5 - ptPos w (ladderPt w c' 6))
        (ptPos w (ladderPt w c' 2) - ptPos w (ladderPt w c' 6))
      simp only [ptPos_ladderPt]
      exact ((diagram w).turnsLeft_node_six c').rotate
  · refine clear_of_point (P := .inr (c', 1)) (stepEnd_false _) (stepStart_false _) ?_
    intro z q hz hq hn hn'
    obtain ⟨k, rfl, hk⟩ := eq_ladderPiece_of_pt hq
    fin_cases k <;> simp [ladderSource, ladderTarget] at hk hn hn'
    · exact absurd hz h4

/-- The collapsed thicknesses are a thinning of the resolution with both thick edges. -/
theorem isThinning_collapsed : (diagram w).IsThinning r' (collapsed w c c' r') := by
  have hS : ∀ z, (fun z => (diagram w).pieceThickness r' z ≠ 0) z →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0 := fun z => .inr
  refine (diagram w).isThinning_walk ((diagram w).isThinning_pieceThickness r') (m := 1)
    (fun j => (isChain_cyclic (h.isChain_round hS (clear_first _)
      (h.chain_digon _ fun z hz => hz) (h.clear_last _ hS)) j).1)
    (fun x => (h.collapsed_eq x).trans (by rw [one_mul]; rfl)) fun x hx => ?_
  have e := h.collapsed_eq x
  rw [hx, (diagram w).walkFlow_of_notMem fun j ej => ?_] at e
  · simpa using e
  · have := h.thickness_digon j
    rw [ej, hx] at this
    exact zero_ne_one this

/-- The web in which the bigon has collapsed. -/
noncomputable def collapsedWeb : PlaneWeb := (diagram w).pieceWeb h.isThinning_collapsed

/-- **The digon step.**  Between the resolution with both thick edges and the collapsed web. -/
theorem isCycleStep_digon : IsCycleStep ((diagram w).resolution r') h.collapsedWeb 1
    (fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j)) false := by
  rw [← (diagram w).pieceWeb_pieceThickness r']
  refine (diagram w).isCycleStep_walk (S := fun z => (diagram w).pieceThickness r' z ≠ 0)
    ((diagram w).isThinning_pieceThickness r') h.isThinning_collapsed
    (fun x hx => hx.elim id fun e e' => e (h.isThinning_collapsed.vanish x e'))
    (fun x hx => (diagram w).isValidPiece_of_present hx) Nat.one_pos
    (fun j => by simp [h.thickness_digon j])
    (h.injective_walk (mid := [(ladderPiece w c' 4, false)]) (ks := [4]) rfl (by simp) (by simp)
      (by simp))
    (fun x => by rw [Nat.cast_one, one_mul, h.collapsed_eq]) ?_
  exact isChain_cyclic (h.isChain_round (fun z => .inr) (clear_first _)
    (h.chain_digon _ fun z hz => hz) (h.clear_last _ fun z => .inr))

/-- The pieces of the move step are present before or are the new upper rung. -/
theorem present_move {x : (diagram w).Piece} (hx : collapsed w c c' r' x ≠ 0) :
    (diagram w).pieceThickness r x ≠ 0 ∨ x = ladderPiece w c' 5 := by
  have h' : (diagram w).pieceThickness r' x ≠ 0 := mt (h.isThinning_collapsed.vanish x) hx
  by_cases h4 : x = ladderPiece w c' 4
  · refine absurd ?_ hx
    have hmem : (ladderPiece w c' 4, false) ∈
        (ladderPiece w c 5, false) :: digonSteps w c c' :=
      List.mem_cons_of_mem _ (mem_roundSteps.2 (.inr (.inl (List.mem_singleton_self _))))
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    have e := h.collapsed_eq x
    rw [h4, thickness_ladderPiece, h.last'] at e
    have hf := (diagram w).walkFlow_apply (w := walkOf w c (digonSteps w c c'))
      (h.injective_walk (mid := [(ladderPiece w c' 4, false)]) (ks := [4]) rfl (by simp) (by simp)
        (by simp)) j
    simp only [walkOf] at hf e
    rw [hj] at hf
    rw [h4]
    simp only at hf
    rw [hf] at e
    simpa using e
  rcases x with e | ⟨d, k⟩
  · rw [(diagram w).pieceThickness_inl] at h' ⊢
    exact .inl h'
  change Fin w.length at d
  rw [show (Sum.inr (d, k) : (diagram w).Piece) = ladderPiece w d k from rfl] at h' h4 ⊢
  rcases eq_or_ne d c' with rfl | hd
  · rw [thickness_ladderPiece, h.last'] at h'
    rw [thickness_ladderPiece, h.last]
    fin_cases k <;> simp_all
  · rw [thickness_ladderPiece, show wide w r d = wide w r' d by simp [wide, h.agree d hd],
      ← thickness_ladderPiece]
    exact .inl h'

/-- **The move step.**  Between the resolution with the last crossing smoothed and the collapsed
web. -/
theorem isCycleStep_move : IsCycleStep ((diagram w).resolution r) h.collapsedWeb 1
    (fun j => (diagram w).stepStart (walkOf w c (moveSteps w c c') j)) false := by
  have hS : ∀ z, (diagram w).pieceThickness r z ≠ 0 ∨ z = ladderPiece w c' 5 →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0 := by
    rintro z (hz | rfl)
    · exact .inl hz
    · exact .inr (by simp [thickness_ladderPiece, h.last'])
  rw [← (diagram w).pieceWeb_pieceThickness r]
  refine (diagram w).isCycleStep_walk
    (S := fun z => (diagram w).pieceThickness r z ≠ 0 ∨ z = ladderPiece w c' 5)
    ((diagram w).isThinning_pieceThickness r) h.isThinning_collapsed
    (fun x hx => hx.elim .inl h.present_move)
    (fun x hx => (hS x hx).elim (diagram w).isValidPiece_of_present
      (diagram w).isValidPiece_of_present) Nat.one_pos ?_
    (h.injective_walk (ks := [2, 5, 3]) rfl (by simp) (by simp) (by simp))
    (fun x => by rw [Nat.cast_one, one_mul, h.collapsed_eq_move]) ?_
  · intro j
    have hmem := List.mem_cons.1
      (List.get_mem ((ladderPiece w c 5, false) :: moveSteps w c c') j)
    simp only [walkOf]
    rcases hmem with e | e
    · exact .inl (by rw [e, thickness_ladderPiece, h.first]; decide)
    rcases mem_roundSteps.1 e with ⟨-, e⟩ | e | ⟨-, e⟩
    · exact .inl ((h.thickness_side (.inl rfl) (.inl e)).trans_ne one_ne_zero)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e <;> rw [e]
      · exact .inl (by simp [thickness_ladderPiece, h.last])
      · exact .inr rfl
      · exact .inl (by simp [thickness_ladderPiece, h.last])
    · exact .inl ((h.thickness_side (.inl rfl) (.inr e)).trans_ne one_ne_zero)
  · exact isChain_cyclic (h.isChain_round hS (clear_first _) (h.chain_move _ fun z hz => hz)
      (h.clear_last _ hS))

end IsBigon

end BraidDrawing

end GlFoam
