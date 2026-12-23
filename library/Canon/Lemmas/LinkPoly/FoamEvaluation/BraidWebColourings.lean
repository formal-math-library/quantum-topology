/-
The colourings of the resolutions of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Data.Fintype.Card

/-!
# Colourings of the webs of a drawn braid closure

A colouring of a resolution of the drawn closure of a braid word is given by the colours of the
strands at the levels between the letters: they close up, a smooth letter keeps them, and a letter
with the thick edge has two different colours and keeps them or exchanges them.

## Main results

* `GlFoam.BraidDrawing.LevelColouring`: the closed sequences of colours at the levels.
* `GlFoam.BraidDrawing.pieceColour`: the colours of the pieces given by such a sequence.
* `GlFoam.BraidDrawing.levelColouringEquiv`: these are the colourings of the resolution.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- The colours of the strands at the levels are allowed in the resolution. -/
def IsLevelColouring (a : Fin (w.length + 1) → Fin m → Fin N) : Prop :=
  a (Fin.last w.length) = a 0 ∧ ∀ c : Fin w.length,
    if wide w r c then
      a c.castSucc (lo w c) ≠ a c.castSucc (hi w c) ∧
        (a c.succ = a c.castSucc ∨ a c.succ = a c.castSucc ∘ Equiv.swap (lo w c) (hi w c))
    else a c.succ = a c.castSucc

/-- The sequences of colours at the levels that are allowed in the resolution. -/
abbrev LevelColouring : Type :=
  {a : Fin (w.length + 1) → Fin m → Fin N // IsLevelColouring w N r a}

/-- The level of an index. -/
def levelIndex (j : Fin (turn w)) : Fin (w.length + 1) :=
  ⟨min ((j.1 + 1) / 2) w.length, by omega⟩

/-- The row of a letter lies at the level before it. -/
theorem levelIndex_row (c : Fin w.length) : levelIndex w (row w c) = c.castSucc := by
  have := c.isLt
  simp only [levelIndex, row, Fin.ext_iff, Fin.val_castSucc]
  omega

/-- The row below a letter lies at the level after it. -/
theorem levelIndex_rowBelow (c : Fin w.length) : levelIndex w (rowBelow w c) = c.succ := by
  have := c.isLt
  simp only [levelIndex, rowBelow, Fin.ext_iff, Fin.val_succ]
  omega

/-- Off the rows of the letters the next index has the same level, the last level being the
first. -/
theorem level_next {α : Type*} (a : Fin (w.length + 1) → α) (ha : a (Fin.last w.length) = a 0)
    {j : Fin (turn w)} (hj : ∀ c, j ≠ row w c) :
    a (levelIndex w (next w j)) = a (levelIndex w j) := by
  have hjt : j.1 < 2 * w.length + 5 := j.isLt
  have hodd : j.1 < 2 * w.length → j.1 % 2 = 1 := fun h => by
    by_contra h2
    exact hj ⟨j.1 / 2, by omega⟩ (Fin.ext (by simp only [row]; omega))
  rcases Nat.lt_or_ge j.1 (2 * w.length + 4) with h | h
  · have hn := next_val w h
    refine congrArg a (Fin.ext ?_)
    simp only [levelIndex, hn]
    rcases Nat.lt_or_ge j.1 (2 * w.length) with h' | h'
    · have := hodd h'
      omega
    · omega
  · have hn := next_last w (j := j) (Nat.eq_of_le_of_lt_succ h hjt)
    rw [show levelIndex w (next w j) = 0 from Fin.ext (by simp [levelIndex, hn]), ← ha]
    exact congrArg a (Fin.ext (by simp only [levelIndex, Fin.val_last]; omega))

variable (a : Fin (w.length + 1) → Fin m → Fin N)

/-- The colour of the strand at a point of the drawing. -/
def pointColour (e : Edge w) : Fin N := a (levelIndex w e.1) e.2

/-- The colours in the ladder of a letter. -/
def ladderColour (c : Fin w.length) : Fin 8 → Finset (Fin N) :=
  if wide w r c then
    ![{a c.castSucc (hi w c)}, {a c.castSucc (lo w c)},
      {a c.castSucc (hi w c), a c.castSucc (lo w c)}, ∅, {a c.castSucc (lo w c)},
      {a c.succ (lo w c)}, {a c.succ (lo w c)}, {a c.succ (hi w c)}]
  else
    ![{a c.castSucc (hi w c)}, {a c.castSucc (lo w c)}, {a c.castSucc (hi w c)},
      {a c.castSucc (lo w c)}, ∅, ∅, {a c.succ (lo w c)}, {a c.succ (hi w c)}]

open Classical in
/-- The colours of the pieces given by the colours at the levels. -/
noncomputable def pieceColour : (diagram w).Piece → Finset (Fin N) :=
  Sum.elim
    (fun e => if (diagram w).IsPlain e then {pointColour w N a (finProdFinEquiv.symm e)} else ∅)
    fun x => ladderColour w N r a x.1 x.2

variable {w N r a}

/-- A colouring of all pieces, absent pieces having no colour. -/
structure IsPieceColouring (f : (diagram w).Piece → Finset (Fin N)) : Prop where
  /-- As many colours as the thickness. -/
  card : ∀ x, (f x).card = (diagram w).pieceThickness r x
  /-- Pieces that come in at one point have no colour in common. -/
  disjoint_head : ∀ x y, x ≠ y → headPt w x = headPt w y → Disjoint (f x) (f y)
  /-- Pieces that go out at one point have no colour in common. -/
  disjoint_tail : ∀ x y, x ≠ y → tailPt w x = tailPt w y → Disjoint (f x) (f y)
  /-- What comes in at a point goes out of it. -/
  flow : ∀ P i, (∃ x, headPt w x = P ∧ i ∈ f x) ↔ ∃ x, tailPt w x = P ∧ i ∈ f x

/-- A coloured piece is present. -/
theorem thickness_ne_zero_of_mem {f : (diagram w).Piece → Finset (Fin N)}
    (hf : ∀ x, (f x).card = (diagram w).pieceThickness r x) {x : (diagram w).Piece} {i : Fin N}
    (hi : i ∈ f x) : (diagram w).pieceThickness r x ≠ 0 := by
  rw [← hf x]
  exact Finset.card_ne_zero.2 ⟨i, hi⟩

/-- The inner points of a ladder. -/
theorem ladderPt_eq_inr_iff (c d : Fin w.length) (k : Fin 8) (t : Fin 4) :
    ladderPt w d k = .inr (c, t) ↔ d = c ∧ k.1 = t.1 + 4 := by
  fin_cases k <;> fin_cases t <;> simp [ladderPt]

/-- The pieces that end at a point inside a crossing. -/
theorem exists_head_inner (c : Fin w.length) (t : Fin 4) (Q : (diagram w).Piece → Prop) :
    (∃ x, headPt w x = .inr (c, t) ∧ Q x) ↔
      ∃ k : Fin 8, (ladderTarget k).1 = t.1 + 4 ∧ Q (.inr (c, k)) := by
  constructor
  · rintro ⟨e | ⟨d, k⟩, hx, hQ⟩
    · simp [headPt] at hx
    · obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c d _ t).1 hx
      exact ⟨k, hk, hQ⟩
  · rintro ⟨k, hk, hQ⟩
    exact ⟨.inr (c, k), (ladderPt_eq_inr_iff c c _ t).2 ⟨rfl, hk⟩, hQ⟩

/-- The pieces that start at a point inside a crossing. -/
theorem exists_tail_inner (c : Fin w.length) (t : Fin 4) (Q : (diagram w).Piece → Prop) :
    (∃ x, tailPt w x = .inr (c, t) ∧ Q x) ↔
      ∃ k : Fin 8, (ladderSource k).1 = t.1 + 4 ∧ Q (.inr (c, k)) := by
  constructor
  · rintro ⟨e | ⟨d, k⟩, hx, hQ⟩
    · simp [tailPt] at hx
    · obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c d _ t).1 hx
      exact ⟨k, hk, hQ⟩
  · rintro ⟨k, hk, hQ⟩
    exact ⟨.inr (c, k), (ladderPt_eq_inr_iff c c _ t).2 ⟨rfl, hk⟩, hQ⟩

/-! ### From the levels to the pieces -/

section ToPieces

variable (ha : IsLevelColouring w N r a)

include ha

/-- The colours at the two positions of a letter below it are those above it. -/
theorem pair_below (c : Fin w.length) :
    ({a c.succ (lo w c), a c.succ (hi w c)} : Finset (Fin N)) =
      {a c.castSucc (hi w c), a c.castSucc (lo w c)} := by
  have := ha.2 c
  split_ifs at this with h
  · rcases this.2 with h' | h' <;> simp [h', Finset.pair_comm]
  · simp [this, Finset.pair_comm]

/-- Off the two positions of a letter the colour is kept. -/
theorem colour_below_of_ne (c : Fin w.length) {p : Fin m} (hl : p ≠ lo w c) (hh : p ≠ hi w c) :
    a c.succ p = a c.castSucc p := by
  have := ha.2 c
  split_ifs at this with h
  · rcases this.2 with h' | h' <;> simp [h', Equiv.swap_apply_of_ne_of_ne hl hh]
  · rw [this]

omit ha in
/-- The piece that starts at a point of the drawing has the colour of the point. -/
theorem pieceColour_tail {x : (diagram w).Piece} {e : Edge w} (hx : tailPt w x = .inl e)
    (hne : (diagram w).pieceThickness r x ≠ 0) :
    pieceColour w N r a x = {pointColour w N a e} := by
  rcases x with f | ⟨c, k⟩
  · obtain ⟨j, p, rfl⟩ := exists_seg w f
    rw [tailPt_seg, Sum.inl.injEq] at hx
    subst hx
    rw [pieceColour, Sum.elim_inl, if_pos ((thickness_seg w r _).1 hne)]
    exact congrArg _ (congrArg _ (finProdFinEquiv.symm_apply_apply (j, p)))
  · change Fin w.length at c
    rw [thickness_ladder w r c k] at hne
    show ladderColour w N r a c k = _
    unfold ladderColour
    fin_cases k <;> simp [tailPt, ladderPt, ladderSource] at hx hne ⊢ <;> subst hx <;>
      split_ifs <;> simp [pointColour, levelIndex_row]

/-- The piece that ends at a point of the drawing has the colour of the point. -/
theorem pieceColour_head {x : (diagram w).Piece} {e : Edge w} (hx : headPt w x = .inl e)
    (hne : (diagram w).pieceThickness r x ≠ 0) :
    pieceColour w N r a x = {pointColour w N a e} := by
  rcases x with f | ⟨c, k⟩
  · obtain ⟨j, p, rfl⟩ := exists_seg w f
    have hp := (thickness_seg w r _).1 hne
    rw [headPt_seg, Sum.inl.injEq] at hx
    subst hx
    rw [pieceColour, Sum.elim_inl, if_pos hp]
    refine congrArg _ ((congrArg _ (finProdFinEquiv.symm_apply_apply (j, p))).trans ?_)
    simp only [pointColour, succ, shift_of_isPlain w hp]
    by_cases hj : ∃ c, j = row w c
    · obtain ⟨c, rfl⟩ := hj
      rw [next_row, levelIndex_row, levelIndex_rowBelow]
      have hnot := mt (not_isPlain_seg_iff w (row w c) p).2 (not_not.2 hp)
      exact (colour_below_of_ne ha c (fun h => hnot ⟨c, rfl, .inl h⟩)
        fun h => hnot ⟨c, rfl, .inr h⟩).symm
    · exact (congrFun (level_next w a ha.1 fun c h => hj ⟨c, h⟩) p).symm
  · change Fin w.length at c
    rw [thickness_ladder w r c k] at hne
    show ladderColour w N r a c k = _
    unfold ladderColour
    fin_cases k <;> simp [headPt, ladderPt, ladderTarget] at hx hne ⊢ <;> subst hx <;>
      split_ifs <;> simp [pointColour, levelIndex_rowBelow]

/-- The colours of the pieces make a colouring. -/
theorem isPieceColouring_pieceColour : IsPieceColouring (r := r) (pieceColour w N r a) := by
  classical
  have hcard : ∀ x, (pieceColour w N r a x).card = (diagram w).pieceThickness r x := by
    rintro (e | ⟨c, k⟩)
    · simp only [pieceColour, DrawnDiagram.pieceThickness, Sum.elim_inl, colour_diagram]
      split_ifs <;> simp
    · rw [thickness_ladder w r c k]
      show (ladderColour w N r a c k).card = _
      have := ha.2 c
      unfold ladderColour
      split_ifs at this ⊢ with h
      · fin_cases k <;> simp [Ne.symm this.1]
      · fin_cases k <;> simp
  have hone : ∀ (P : Edge w) (g : (diagram w).Piece → Pt w),
      (∃! x, g x = .inl P ∧ (diagram w).pieceThickness r x ≠ 0) → ∀ x y, x ≠ y → g x = .inl P →
        g y = .inl P → Disjoint (pieceColour w N r a x) (pieceColour w N r a y) := by
    intro P g hu x y hne hx hy
    refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
    exact hu.unique ⟨hx, thickness_ne_zero_of_mem hcard hi⟩
      ⟨hy, thickness_ne_zero_of_mem hcard hi'⟩
  have hrow : ∀ c : Fin w.length, wide w r c = true →
      a c.castSucc (hi w c) ≠ a c.castSucc (lo w c) ∧ a c.succ (lo w c) ≠ a c.succ (hi w c) := by
    intro c h
    have := ha.2 c
    rw [if_pos h] at this
    refine ⟨Ne.symm this.1, ?_⟩
    rcases this.2 with h' | h' <;> simp [h', this.1, Ne.symm this.1]
  refine ⟨hcard, fun x y hne hxy => ?_, fun x y hne hxy => ?_, fun P i => ?_⟩
  · rcases hP : headPt w y with P | ⟨c, t⟩
    · exact hone P _ (existsUnique_head w r P) x y hne (hxy.trans hP) hP
    · rw [hP] at hxy
      rcases x with e | ⟨cx, k⟩
      · simp [headPt] at hxy
      rcases y with e | ⟨cy, k'⟩
      · simp [headPt] at hP
      obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c cx _ t).1 hxy
      obtain ⟨rfl, hk'⟩ := (ladderPt_eq_inr_iff _ cy _ t).1 hP
      show Disjoint (ladderColour w N r a cy k) (ladderColour w N r a cy k')
      have pairs : ∀ k k' : Fin 8, k ≠ k' → ladderTarget k = ladderTarget k' →
          k = 0 ∧ k' = 4 ∨ k = 4 ∧ k' = 0 ∨ k = 3 ∧ k' = 5 ∨ k = 5 ∧ k' = 3 := by decide
      have hk'' := pairs k k' (fun h => hne (by rw [h])) (Fin.ext (hk.trans hk'.symm))
      unfold ladderColour
      split_ifs with h
      · have h1 := (hrow cy h).1
        rcases hk'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [h1, Ne.symm h1]
      · rcases hk'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases hP : tailPt w y with P | ⟨c, t⟩
    · exact hone P _ (existsUnique_tail w r P) x y hne (hxy.trans hP) hP
    · rw [hP] at hxy
      rcases x with e | ⟨cx, k⟩
      · simp [tailPt] at hxy
      rcases y with e | ⟨cy, k'⟩
      · simp [tailPt] at hP
      obtain ⟨rfl, hk⟩ := (ladderPt_eq_inr_iff c cx _ t).1 hxy
      obtain ⟨rfl, hk'⟩ := (ladderPt_eq_inr_iff _ cy _ t).1 hP
      show Disjoint (ladderColour w N r a cy k) (ladderColour w N r a cy k')
      have pairs : ∀ k k' : Fin 8, k ≠ k' → ladderSource k = ladderSource k' →
          k = 3 ∧ k' = 4 ∨ k = 4 ∧ k' = 3 ∨ k = 5 ∧ k' = 7 ∨ k = 7 ∧ k' = 5 := by decide
      have hk'' := pairs k k' (fun h => hne (by rw [h])) (Fin.ext (hk.trans hk'.symm))
      unfold ladderColour
      split_ifs with h
      · have h2 := (hrow cy h).2
        rcases hk'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [h2, Ne.symm h2]
      · rcases hk'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases P with e | ⟨c, t⟩
    · obtain ⟨x₀, ⟨hx₀, hn₀⟩, hu₀⟩ := existsUnique_head w r e
      obtain ⟨y₀, ⟨hy₀, hm₀⟩, hv₀⟩ := existsUnique_tail w r e
      constructor
      · rintro ⟨x, hx, hi⟩
        rw [pieceColour_head ha hx (thickness_ne_zero_of_mem hcard hi)] at hi
        exact ⟨y₀, hy₀, by rwa [pieceColour_tail hy₀ hm₀]⟩
      · rintro ⟨x, hx, hi⟩
        rw [pieceColour_tail hx (thickness_ne_zero_of_mem hcard hi)] at hi
        exact ⟨x₀, hx₀, by rwa [pieceColour_head ha hx₀ hn₀]⟩
    · rw [exists_head_inner c t fun x => i ∈ pieceColour w N r a x,
        exists_tail_inner c t fun x => i ∈ pieceColour w N r a x]
      show (∃ k, _ ∧ i ∈ ladderColour w N r a c k) ↔ ∃ k, _ ∧ i ∈ ladderColour w N r a c k
      have hp := Finset.ext_iff.1 (pair_below ha c) i
      have hh := ha.2 c
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      unfold ladderColour
      split_ifs at hh ⊢ with h
      · fin_cases t <;> (simp [Fin.exists_fin_succ, ladderSource, ladderTarget]; try tauto)
      · fin_cases t <;> simp [Fin.exists_fin_succ, ladderSource, ladderTarget, hh]

end ToPieces

/-! ### From the pieces to the levels -/

/-- A piece that is present is one of the edges of the resolution. -/
theorem exists_pieceAt {x : (diagram w).Piece} (hx : (diagram w).pieceThickness r x ≠ 0) :
    ∃ i, (diagram w).pieceAt r i = x := by
  classical
  have hmem : (diagram w).pieceNumber x ∈ (diagram w).present r :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Equiv.symm_apply_apply]⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ rfl] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, by rw [DrawnDiagram.pieceAt, hi, Equiv.symm_apply_apply]⟩

/-- A colouring of the resolution is one of all pieces. -/
theorem exists_isPieceColouring
    {χ : Fin ((diagram w).resolution r).numEdges → Finset (Fin N)}
    (hχ : ((diagram w).resolution r).IsColouring χ) :
    ∃ f : (diagram w).Piece → Finset (Fin N), IsPieceColouring (r := r) f ∧
      ∀ i, χ i = f ((diagram w).pieceAt r i) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  have hinj := (diagram w).pieceAt_injective r
  let f : (diagram w).Piece → Finset (Fin N) := Function.extend ((diagram w).pieceAt r) χ fun _ => ∅
  have hf : ∀ i, f ((diagram w).pieceAt r i) = χ i := fun i => hinj.extend_apply _ _ i
  have hcard : ∀ x, (f x).card = (diagram w).pieceThickness r x := fun x => by
    by_cases hx : ∃ i, (diagram w).pieceAt r i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hf]
      exact h1 i
    · rw [show f x = ∅ from Function.extend_apply' _ _ _ hx, Finset.card_empty]
      by_contra h
      exact hx (exists_pieceAt (Ne.symm h))
  have hmem : ∀ {x i}, i ∈ f x → ∃ l, (diagram w).pieceAt r l = x ∧ i ∈ χ l := fun {x i} hi => by
    obtain ⟨l, rfl⟩ := exists_pieceAt (thickness_ne_zero_of_mem hcard hi)
    exact ⟨l, rfl, hf l ▸ hi⟩
  refine ⟨f, ⟨hcard, fun x y hne hxy => Finset.disjoint_left.2 fun i hi hi' => ?_,
    fun x y hne hxy => Finset.disjoint_left.2 fun i hi hi' => ?_, fun P i => ?_⟩,
    fun i => (hf i).symm⟩
  · obtain ⟨l, rfl, hl⟩ := hmem hi
    obtain ⟨l', rfl, hl'⟩ := hmem hi'
    refine Finset.disjoint_left.1 (h2 l l' (fun h => hne (by rw [h])) ?_) hl hl'
    show (diagram w).pieceHead _ = (diagram w).pieceHead _
    rw [pieceHead_eq, pieceHead_eq, hxy]
  · obtain ⟨l, rfl, hl⟩ := hmem hi
    obtain ⟨l', rfl, hl'⟩ := hmem hi'
    refine Finset.disjoint_left.1 (h3 l l' (fun h => hne (by rw [h])) ?_) hl hl'
    show (diagram w).pieceTail _ = (diagram w).pieceTail _
    rw [pieceTail_eq, pieceTail_eq, hxy]
  · constructor
    · rintro ⟨x, rfl, hi⟩
      obtain ⟨l, rfl, hl⟩ := hmem hi
      obtain ⟨l', hl', hl''⟩ := (h4 (ptPos w (headPt w ((diagram w).pieceAt r l))) i).1
        ⟨l, pieceHead_eq w _, hl⟩
      exact ⟨_, ptPos_injective w ((pieceTail_eq w _).symm.trans hl'), (hf l').symm ▸ hl''⟩
    · rintro ⟨x, rfl, hi⟩
      obtain ⟨l, rfl, hl⟩ := hmem hi
      obtain ⟨l', hl', hl''⟩ := (h4 (ptPos w (tailPt w ((diagram w).pieceAt r l))) i).2
        ⟨l, pieceTail_eq w _, hl⟩
      exact ⟨_, ptPos_injective w ((pieceHead_eq w _).symm.trans hl'), (hf l').symm ▸ hl''⟩

/-- The colourings of all pieces are colourings of the resolution. -/
theorem IsPieceColouring.isColouring {f : (diagram w).Piece → Finset (Fin N)}
    (hf : IsPieceColouring (r := r) f) :
    ((diagram w).resolution r).IsColouring (f ∘ (diagram w).pieceAt r) := by
  refine ⟨fun i => hf.card _, fun i j hne h => hf.disjoint_head _ _
      (fun e => hne ((diagram w).pieceAt_injective r e)) (ptPos_injective w ?_),
    fun i j hne h => hf.disjoint_tail _ _
      (fun e => hne ((diagram w).pieceAt_injective r e)) (ptPos_injective w ?_), fun p i => ?_⟩
  · rw [← pieceHead_eq, ← pieceHead_eq]
    exact h
  · rw [← pieceTail_eq, ← pieceTail_eq]
    exact h
  constructor
  · rintro ⟨l, hl, hi⟩
    obtain ⟨x, hx, hxi⟩ := (hf.flow _ i).1 ⟨_, rfl, hi⟩
    obtain ⟨l', rfl⟩ := exists_pieceAt (thickness_ne_zero_of_mem hf.card hxi)
    refine ⟨l', ?_, hxi⟩
    show (diagram w).pieceTail _ = p
    rw [pieceTail_eq, hx, ← pieceHead_eq]
    exact hl
  · rintro ⟨l, hl, hi⟩
    obtain ⟨x, hx, hxi⟩ := (hf.flow _ i).2 ⟨_, rfl, hi⟩
    obtain ⟨l', rfl⟩ := exists_pieceAt (thickness_ne_zero_of_mem hf.card hxi)
    refine ⟨l', ?_, hxi⟩
    show (diagram w).pieceHead _ = p
    rw [pieceHead_eq, hx, ← pieceTail_eq]
    exact hl

/-- Every colouring of all pieces comes from colours at the levels. -/
theorem IsPieceColouring.exists_level {f : (diagram w).Piece → Finset (Fin N)}
    (hf : IsPieceColouring (r := r) f) :
    ∃ a : LevelColouring w N r, pieceColour w N r a.1 = f := by
  classical
  have hsingle : ∀ e : Edge w, ∃ i : Fin N, ∀ x, (tailPt w x = .inl e ∨ headPt w x = .inl e) →
      (diagram w).pieceThickness r x ≠ 0 → f x = {i} := by
    intro e
    obtain ⟨y, ⟨hy, hyn⟩, hyu⟩ := existsUnique_tail w r e
    obtain ⟨x, ⟨hx, hxn⟩, hxu⟩ := existsUnique_head w r e
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1
      ((hf.card y).trans (thickness_eq_one w r y e (.inl hy) hyn))
    refine ⟨i, fun z hz hzn => ?_⟩
    rcases hz with hz | hz
    · rw [hyu z ⟨hz, hzn⟩, hi]
    · obtain ⟨x', hx', hix'⟩ := (hf.flow (.inl e) i).2 ⟨y, hy, by simp [hi]⟩
      obtain rfl := hxu x' ⟨hx', thickness_ne_zero_of_mem hf.card hix'⟩
      rw [hxu z ⟨hz, hzn⟩]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1
        ((hf.card x').trans (thickness_eq_one w r x' e (.inr hx) hxn))
      rw [hj] at hix' ⊢
      rw [Finset.mem_singleton.1 hix']
  choose col hcol using hsingle
  have hplain : ∀ {j p}, (diagram w).IsPlain (seg w j p) → col (next w j, p) = col (j, p) := by
    intro j p hp
    have hn := (thickness_seg w r _).2 hp
    have h1 := hcol (j, p) _ (.inl (tailPt_seg w j p)) hn
    have h2 := hcol (next w j, p) _ (.inr (by
      rw [headPt_seg, succ, shift_of_isPlain w hp])) hn
    exact Finset.singleton_injective (h2.symm.trans h1)
  have hnonrow : ∀ {j} (p), (∀ c, j ≠ row w c) → col (next w j, p) = col (j, p) :=
    fun {j} p hj => hplain (not_not.1 fun h =>
      let ⟨c, hc, _⟩ := (not_isPlain_seg_iff w j p).1 h
      hj c hc)
  let a : Fin (w.length + 1) → Fin m → Fin N := fun l p =>
    col (⟨2 * l.1, by have := l.isLt; simp only [turn]; omega⟩, p)
  have hclose : ∀ d ≤ 5, ∀ (h : 2 * w.length + d < turn w) (p : Fin m),
      col (⟨2 * w.length + d, h⟩, p) = a (Fin.last w.length) p := by
    intro d
    induction d with
    | zero => intro _ h p; rfl
    | succ d ih =>
      intro hd h p
      rw [← ih (Nat.le_of_succ_le hd) (Nat.lt_of_succ_le h.le) p,
        ← hnonrow p (j := ⟨2 * w.length + d, Nat.lt_of_succ_le h.le⟩) fun c hc => by
          have := c.isLt
          simp only [row, Fin.ext_iff] at hc
          omega]
      exact congrArg (fun j => col (j, p)) (Fin.ext (next_val w
        (j := ⟨2 * w.length + d, Nat.lt_of_succ_le h.le⟩)
            (by simp only [turn] at h; simp only; exact
            Nat.lt_of_succ_lt_succ h)).symm)
  have hlast : a (Fin.last w.length) = a 0 := by
    funext p
    rw [← hclose 4 (by norm_num) (by simp only [turn]; exact Nat.lt_of_succ_le le_rfl) p,
      ← hnonrow p (j := ⟨2 * w.length + 4, by simp only [turn]; exact Nat.lt_of_succ_le le_rfl⟩)
          fun c hc => by
        have := c.isLt
        simp only [row, Fin.ext_iff] at hc
        omega]
    exact congrArg (fun j => col (j, p)) (Fin.ext (by rw [next_last w rfl]; simp))
  have hlevel : ∀ j p, col (j, p) = a (levelIndex w j) p := by
    intro j p
    have hjt : j.1 < 2 * w.length + 5 := j.isLt
    rcases Nat.lt_or_ge j.1 (2 * w.length) with h | h
    · rcases Nat.even_or_odd j.1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine congrArg (fun j => col (j, p)) (Fin.ext ?_)
        simp only [levelIndex]
        omega
      · rw [← hnonrow p fun c hc => by simp only [row, Fin.ext_iff] at hc; omega]
        refine congrArg (fun j => col (j, p)) (Fin.ext ?_)
        simp only [next_val w (show j.1 < 2 * w.length + 4 from Nat.lt_add_right _ h), levelIndex]
        omega
    · have e := hclose (j.1 - 2 * w.length) (by omega) (by simp only [turn]; omega) p
      rw [show (⟨2 * w.length + (j.1 - 2 * w.length), _⟩ : Fin (turn w)) = j from
        Fin.ext (by simp only; exact Nat.add_sub_of_le h)] at e
      rw [e]
      exact congrArg (fun l => a l p) (Fin.ext (by simp only [levelIndex, Fin.val_last]; omega))
  have hcol' : ∀ e x, (tailPt w x = .inl e ∨ headPt w x = .inl e) →
      (diagram w).pieceThickness r x ≠ 0 → f x = {pointColour w N a e} := fun e x h hn => by
    rw [hcol e x h hn, pointColour, ← hlevel]
  have hladder : ∀ c : Fin w.length, (∀ k, f (.inr (c, k)) = ladderColour w N r a c k) ∧
      if wide w r c then
        a c.castSucc (lo w c) ≠ a c.castSucc (hi w c) ∧
          ({a c.succ (lo w c), a c.succ (hi w c)} : Finset (Fin N)) =
            {a c.castSucc (hi w c), a c.castSucc (lo w c)}
      else
        a c.succ (lo w c) = a c.castSucc (lo w c) ∧ a c.succ (hi w c) = a c.castSucc (hi w c) := by
    intro c
    have ht : ∀ k : Fin 8, (diagram w).pieceThickness r (.inr (c, k)) = _ :=
      fun k => thickness_ladder w r c k
    have hend : ∀ k : Fin 8, k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 →
        (diagram w).pieceThickness r (.inr (c, k)) ≠ 0 := by
      rintro k (rfl | rfl | rfl | rfl) <;> rw [ht] <;> split_ifs <;> decide
    have f0 := hcol' (row w c, hi w c) (.inr (c, 0)) (.inl rfl) (hend 0 (by simp))
    have f1 := hcol' (row w c, lo w c) (.inr (c, 1)) (.inl rfl) (hend 1 (by simp))
    have f6 := hcol' (rowBelow w c, lo w c) (.inr (c, 6)) (.inr rfl) (hend 6 (by simp))
    have f7 := hcol' (rowBelow w c, hi w c) (.inr (c, 7)) (.inr rfl) (hend 7 (by simp))
    simp only [pointColour, levelIndex_row, levelIndex_rowBelow] at f0 f1 f6 f7
    have u : ∀ (t : Fin 4) (i : Fin N),
        (∃ k : Fin 8, (ladderTarget k).1 = t.1 + 4 ∧ i ∈ f (.inr (c, k))) ↔
          ∃ k : Fin 8, (ladderSource k).1 = t.1 + 4 ∧ i ∈ f (.inr (c, k)) := fun t i => by
      rw [← exists_head_inner c t fun x => i ∈ f x, ← exists_tail_inner c t fun x => i ∈ f x]
      exact hf.flow (.inr (c, t)) i
    have e4 : f (.inr (c, 2)) = f (.inr (c, 0)) ∪ f (.inr (c, 4)) := Finset.ext fun i => by
      simpa [Fin.exists_fin_succ, ladderSource, ladderTarget] using (u 0 i).symm
    have e5 : f (.inr (c, 1)) = f (.inr (c, 3)) ∪ f (.inr (c, 4)) := Finset.ext fun i => by
      simpa [Fin.exists_fin_succ, ladderSource, ladderTarget] using u 1 i
    have e6 : f (.inr (c, 6)) = f (.inr (c, 3)) ∪ f (.inr (c, 5)) := Finset.ext fun i => by
      simpa [Fin.exists_fin_succ, ladderSource, ladderTarget] using (u 2 i).symm
    have e7 : f (.inr (c, 2)) = f (.inr (c, 5)) ∪ f (.inr (c, 7)) := Finset.ext fun i => by
      simpa [Fin.exists_fin_succ, ladderSource, ladderTarget] using u 3 i
    by_cases h : wide w r c = true
    · have f3 : f (.inr (c, 3)) = ∅ :=
        Finset.card_eq_zero.1 ((hf.card _).trans (by rw [ht, if_pos h]; rfl))
      rw [f3, Finset.empty_union] at e5 e6
      rw [f6] at e6
      rw [f1] at e5
      rw [f0, ← e5] at e4
      rw [← e6, f7, e4] at e7
      have hne : a c.castSucc (lo w c) ≠ a c.castSucc (hi w c) := fun he => by
        have h2 := hf.card (.inr (c, 2))
        rw [ht, if_pos h, e4, he] at h2
        simp at h2
      refine ⟨fun k => ?_, ?_⟩
      · unfold ladderColour
        rw [if_pos h]
        fin_cases k
        exacts [f0, f1, e4, f3, e5.symm, e6.symm, f6, f7]
      · rw [if_pos h]
        exact ⟨hne, (Finset.insert_eq _ _).trans (e7.symm.trans (Finset.insert_eq _ _).symm)⟩
    · have f4 : f (.inr (c, 4)) = ∅ :=
        Finset.card_eq_zero.1 ((hf.card _).trans (by rw [ht, if_neg h]; rfl))
      have f5 : f (.inr (c, 5)) = ∅ :=
        Finset.card_eq_zero.1 ((hf.card _).trans (by rw [ht, if_neg h]; rfl))
      rw [f4, Finset.union_empty, f0] at e4
      rw [f4, Finset.union_empty, f1] at e5
      rw [f5, Finset.union_empty, f6, ← e5] at e6
      rw [f5, Finset.empty_union, f7, e4] at e7
      refine ⟨fun k => ?_, ?_⟩
      · unfold ladderColour
        rw [if_neg h]
        fin_cases k
        exacts [f0, f1, e4, e5.symm, f4, f5, f6, f7]
      · rw [if_neg h]
        exact ⟨Finset.singleton_injective e6, (Finset.singleton_injective e7).symm⟩
  have hlc : IsLevelColouring w N r a := by
    refine ⟨hlast, fun c => ?_⟩
    have hoth : ∀ p, p ≠ lo w c → p ≠ hi w c → a c.succ p = a c.castSucc p := fun p hl hh => by
      have e := hplain (j := row w c) (p := p) (not_not.1 fun hp => by
        obtain ⟨d, hd, h⟩ := (not_isPlain_seg_iff w _ p).1 hp
        obtain rfl : c = d := Fin.ext (by simpa [row, Fin.ext_iff] using hd)
        exact h.elim hl hh)
      rwa [next_row, hlevel, hlevel, levelIndex_row, levelIndex_rowBelow] at e
    have key := (hladder c).2
    split_ifs at key ⊢ with h
    · refine ⟨key.1, ?_⟩
      obtain ⟨hne, hpair⟩ := key
      have hb := Finset.ext_iff.1 hpair
      have hl' := (hb (a c.succ (lo w c))).1 (by simp)
      have hr' := (hb (a c.succ (hi w c))).1 (by simp)
      have hl'' := (hb (a c.castSucc (lo w c))).2 (by simp)
      have hr'' := (hb (a c.castSucc (hi w c))).2 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl' hr' hl'' hr''
      rcases hl' with e1 | e1
      · right
        funext p
        rcases eq_or_ne p (lo w c) with rfl | hpl
        · simp [e1]
        rcases eq_or_ne p (hi w c) with rfl | hph
        · rw [Function.comp_apply, Equiv.swap_apply_right]
          rcases hl'' with e2 | e2
          · exact absurd (e2.trans e1) hne
          · exact e2.symm
        · simp [Equiv.swap_apply_of_ne_of_ne hpl hph, hoth p hpl hph]
      · left
        funext p
        rcases eq_or_ne p (lo w c) with rfl | hpl
        · exact e1
        rcases eq_or_ne p (hi w c) with rfl | hph
        · rcases hr'' with e2 | e2
          · exact absurd (e2.trans e1).symm hne
          · exact e2.symm
        · exact hoth p hpl hph
    · funext p
      rcases eq_or_ne p (lo w c) with rfl | hpl
      · exact key.1
      rcases eq_or_ne p (hi w c) with rfl | hph
      · exact key.2
      · exact hoth p hpl hph
  refine ⟨⟨a, hlc⟩, funext fun x => ?_⟩
  rcases x with e | ⟨c, k⟩
  · obtain ⟨j, p, rfl⟩ := exists_seg w e
    by_cases hp : (diagram w).IsPlain (seg w j p)
    · have hn := (thickness_seg w r _).2 hp
      rw [pieceColour_tail (tailPt_seg w j p) hn, hcol' _ _ (.inl (tailPt_seg w j p)) hn]
    · have : f (.inl (seg w j p)) = ∅ := Finset.card_eq_zero.1 ((hf.card _).trans
        (not_not.1 fun h => hp ((thickness_seg w r _).1 h)))
      simp [pieceColour, hp, this]
  · exact ((hladder c).1 k).symm

/-! ### The bijection -/

variable (w N r)

/-- The colouring of the resolution given by colours at the levels. -/
noncomputable def toColouring (a : LevelColouring w N r) :
    {χ // χ ∈ ((diagram w).resolution r).colourings N} :=
  ⟨pieceColour w N r a.1 ∘ (diagram w).pieceAt r, by
    classical
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, (isPieceColouring_pieceColour a.2).isColouring⟩⟩

/-- The colours at the levels are the colourings of the resolution. -/
theorem toColouring_bijective : Function.Bijective (toColouring w N r) := by
  classical
  constructor
  · intro a b h
    refine Subtype.ext (funext fun l => funext fun p => ?_)
    have hl : 2 * l.1 < turn w := by have := l.isLt; simp only [turn]; omega
    obtain ⟨x, ⟨hx, hn⟩, -⟩ := existsUnique_tail w r (⟨2 * l.1, hl⟩, p)
    obtain ⟨i, rfl⟩ := exists_pieceAt hn
    have e : pieceColour w N r a.1 _ = pieceColour w N r b.1 _ :=
      congrFun (Subtype.ext_iff.1 h) i
    rw [pieceColour_tail hx hn, pieceColour_tail hx hn] at e
    have e' := Finset.singleton_injective e
    have hlev : levelIndex w ⟨2 * l.1, hl⟩ = l :=
      Fin.ext (by have := l.isLt; simp only [levelIndex]; omega)
    simpa only [pointColour, hlev] using e'
  · rintro ⟨χ, hχ⟩
    obtain ⟨f, hf, hχf⟩ := exists_isPieceColouring (Finset.mem_filter.1 hχ).2
    obtain ⟨a, ha⟩ := hf.exists_level
    exact ⟨a, Subtype.ext (funext fun i => by
      show pieceColour w N r a.1 ((diagram w).pieceAt r i) = χ i
      rw [ha, hχf])⟩

/-- The colours at the levels are the colourings of the resolution, as an equivalence. -/
noncomputable def levelColouringEquiv :
    LevelColouring w N r ≃ {χ // χ ∈ ((diagram w).resolution r).colourings N} :=
  Equiv.ofBijective _ (toColouring_bijective w N r)

end BraidDrawing

end GlFoam
