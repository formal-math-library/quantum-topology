/-
The two walks round a bigon of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonRuns
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

/-!
# The walks round a bigon

Two rows of one letter bound a bigon when the thick edges between them are far from the letter.
One walk goes up its left side and down its right side between the two thick edges.  The other
goes on round the smoothed last crossing.  A unit of flow round the first from the resolution with
both thick edges, or round the second from the one with the last letter smoothed, leaves one long
thick edge.

* `GlFoam.BraidDrawing.IsBigon`: the two rows and the two resolutions.
* `GlFoam.BraidDrawing.digonSteps`, `GlFoam.BraidDrawing.moveSteps`: the walks.
* `GlFoam.BraidDrawing.collapsed`: the thicknesses of the long thick edge.
* `GlFoam.BraidDrawing.IsBigon.collapsed_eq`, `GlFoam.BraidDrawing.IsBigon.collapsed_eq_move`:
  they are reached by the flow round either walk.
-/

namespace GlFoam

/-- A chain round a list gives the relation between the neighbours in cyclic order. -/
theorem isChain_cyclic {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h : List.IsChain R (a :: (l ++ [a]))) (j : Fin (l.length + 1)) :
    R ((a :: l).get j) ((a :: l).get (j + 1)) := by
  have e := List.isChain_iff_getElem.1 h j.1 (by have := j.isLt; simp; omega)
  simp only [List.get_eq_getElem]
  rcases Nat.lt_or_ge j.1 l.length with hj | hj
  · simp only [Fin.val_add_one_of_lt (show j < Fin.last _ from hj)]
    convert e using 1
    all_goals simp [List.getElem_cons, List.getElem_append, hj] <;> grind
  · obtain rfl : j = Fin.last _ := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    simp only [Fin.last_add_one, Fin.val_zero, List.getElem_cons_zero, Fin.val_last]
    simp only [Fin.val_last] at e
    convert e using 1
    all_goals simp [List.getElem_cons, List.getElem_append] <;> grind

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The rows `c` and `c'` have one letter, thick in `c`; the resolution `r'` has the thick edge in
`c'` and `r` has not; they agree elsewhere, and the thick edges between are far from the letter. -/
structure IsBigon (r r' : (diagram w).State) (c c' : Fin w.length) : Prop where
  /-- The row `c` comes first. -/
  lt : c < c'
  /-- The two rows have one letter. -/
  lo_eq : lo w c' = lo w c
  /-- The two rows have one letter. -/
  hi_eq : hi w c' = hi w c
  /-- The first is thick. -/
  first : wide w r c = true
  /-- The last is smooth in `r`. -/
  last : wide w r c' = false
  /-- The last is thick in `r'`. -/
  last' : wide w r' c' = true
  /-- The resolutions agree elsewhere. -/
  agree : ∀ d, d ≠ c' → r' d = r d
  /-- The thick edges between are far. -/
  far : ∀ d, c < d → d < c' → wide w r d = true →
    (lo w c ≠ lo w d ∧ lo w c ≠ hi w d) ∧ (hi w c ≠ lo w d ∧ hi w c ≠ hi w d)

variable (c c' : Fin w.length)

/-- The pieces of a position strictly between two rows. -/
def betweenPieces (p : Fin m) : List (diagram w).Piece :=
  strandPieces w p (2 * c.1 + 1) (2 * c'.1 - (2 * c.1 + 1))

/-- The left side of the bigon, from the first thick edge to the last crossing. -/
def leftSide : List (diagram w).Piece :=
  (ladderPiece w c 7 :: betweenPieces w c c' (hi w c)) ++ [ladderPiece w c' 0]

/-- The right side, from the first thick edge to the last crossing. -/
def rightSide : List (diagram w).Piece :=
  (ladderPiece w c 6 :: betweenPieces w c c' (lo w c)) ++ [ladderPiece w c' 1]

/-- A walk round the bigon: up on the left, along the steps `mid`, down on the right, and back
across the first crossing. -/
def roundSteps (mid : List ((diagram w).Piece × Bool)) : List ((diagram w).Piece × Bool) :=
  (leftSide w c c').map (·, true) ++ mid ++ (rightSide w c c').reverse.map (·, false)

/-- The steps after the first of the walk between the two thick edges. -/
def digonSteps : List ((diagram w).Piece × Bool) :=
  roundSteps w c c' [(ladderPiece w c' 4, false)]

/-- The steps after the first of the walk round the bigon and the smoothed last crossing. -/
def moveSteps : List ((diagram w).Piece × Bool) :=
  roundSteps w c c'
    [(ladderPiece w c' 2, true), (ladderPiece w c' 5, true), (ladderPiece w c' 3, false)]

/-- The step back across the first crossing, followed by the steps `l`. -/
def walkOf (l : List ((diagram w).Piece × Bool)) :
    Fin (l.length + 1) → (diagram w).Piece × Bool :=
  ((ladderPiece w c 5, false) :: l).get

/-- The thicknesses when the bigon has collapsed to one thick edge. -/
noncomputable def collapsed (r' : (diagram w).State) (x : (diagram w).Piece) : ℕ :=
  ((diagram w).pieceThickness r' x +
    (diagram w).walkFlow (walkOf w c (digonSteps w c c')) x).toNat

open Classical in
/-- The flow of one step at a piece. -/
noncomputable def stepFlow (x : (diagram w).Piece) (s : (diagram w).Piece × Bool) : ℤ :=
  if s.1 = x then (bif s.2 then 1 else -1) else 0

open Classical in
/-- The flow of a walk is the sum over its steps. -/
theorem walkFlow_walkOf (l : List ((diagram w).Piece × Bool)) (x : (diagram w).Piece) :
    (diagram w).walkFlow (walkOf w c l) x =
      stepFlow w x (ladderPiece w c 5, false) + (l.map (stepFlow w x)).sum := by
  rw [← List.sum_cons, ← List.map_cons, ← Fin.sum_univ_fun_getElem]
  unfold DrawnDiagram.walkFlow
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [walkOf, List.get_eq_getElem, stepFlow]
  congr

variable {w c c'} {r r' : (diagram w).State}

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The two rows differ. -/
theorem ne : c ≠ c' := ne_of_lt h.lt

/-- The first row is thick in both. -/
theorem first' : wide w r' c = true := by
  simpa only [wide, h.agree c h.ne] using h.first

/-- The two positions are free between the rows, in both resolutions. -/
theorem free {s : (diagram w).State} (hs : s = r ∨ s = r') {p : Fin m}
    (hp : p = lo w c ∨ p = hi w c) :
    IsFree w s p (2 * c.1 + 1) (2 * c'.1 - (2 * c.1 + 1)) := by
  intro d h₁ h₂ hd
  have hlt : c.1 < d.1 := by omega
  have hlt' : d.1 < c'.1 := by omega
  have hd' : wide w r d = true := by
    rcases hs with rfl | rfl
    · exact hd
    · simpa only [wide, h.agree d (ne_of_lt (Fin.lt_def.2 hlt'))] using hd
  have := h.far d (Fin.lt_def.2 hlt) (Fin.lt_def.2 hlt') hd'
  rcases hp with rfl | rfl
  exacts [this.1, this.2]

/-- The strands between end at the last crossing. -/
theorem isRun_between {p : Fin m} :
    IsRun w (betweenPieces w c c' p) (.inl (rowBelow w c, p)) (.inl (row w c', p)) := by
  have hlt : c.1 < c'.1 := h.lt
  have hc' := c'.isLt
  have e := isRun_strandPieces w p (2 * c.1 + 1) (2 * c'.1 - (2 * c.1 + 1)) (by omega)
  rwa [atIndex_rowBelow, show 2 * c.1 + 1 + (2 * c'.1 - (2 * c.1 + 1)) = 2 * c'.1 by omega,
    atIndex_row] at e

/-- The left side is a run. -/
theorem isRun_left : IsRun w (leftSide w c c') (.inr (c, 3)) (.inr (c', 0)) := by
  refine IsRun.append (Q := .inl (row w c', hi w c)) ⟨rfl, ?_⟩ ⟨?_, rfl⟩
  · exact h.isRun_between
  · show ladderPt w c' 0 = _
    simp [ladderPt, h.hi_eq]

/-- The right side is a run. -/
theorem isRun_right : IsRun w (rightSide w c c') (.inr (c, 2)) (.inr (c', 1)) := by
  refine IsRun.append (Q := .inl (row w c', lo w c)) ⟨rfl, ?_⟩ ⟨?_, rfl⟩
  · exact h.isRun_between
  · show ladderPt w c' 1 = _
    simp [ladderPt, h.lo_eq]

/-- The pieces between have thickness one. -/
theorem thickness_between {s : (diagram w).State} (hs : s = r ∨ s = r') {p : Fin m}
    (hp : p = lo w c ∨ p = hi w c) {x : (diagram w).Piece} (hx : x ∈ betweenPieces w c c' p) :
    (diagram w).pieceThickness s x = 1 :=
  thickness_strandPieces w (by have := c'.isLt; have : c.1 < c'.1 := h.lt; omega) (h.free hs hp) hx

/-- The sides have thickness one in both resolutions. -/
theorem thickness_side {s : (diagram w).State} (hs : s = r ∨ s = r') {x : (diagram w).Piece}
    (hx : x ∈ leftSide w c c' ∨ x ∈ rightSide w c c') :
    (diagram w).pieceThickness s x = 1 := by
  simp only [leftSide, rightSide, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((rfl | hx) | rfl) | ((rfl | hx) | rfl)
  all_goals first
    | exact h.thickness_between hs (.inr rfl) hx
    | exact h.thickness_between hs (.inl rfl) hx
    | (rw [thickness_ladderPiece]; split_ifs <;> rfl)

/-- A piece between lies in no row of the two crossings. -/
theorem ne_of_mem_between {p : Fin m} {x : (diagram w).Piece}
    (hx : x ∈ betweenPieces w c c' p) (k : Fin 8) :
    x ≠ ladderPiece w c k ∧ x ≠ ladderPiece w c' k := by
  have hlt : c.1 < c'.1 := h.lt
  have hc' := c'.isLt
  obtain ⟨i, h₁, h₂, hi⟩ := mem_strandPieces_cases w p _ _ (by omega) x hx
  rcases rowPieces_cases w p i with ⟨d, hd, -, e⟩ | ⟨d, hd, -, e⟩ | ⟨e, -⟩ <;> rw [e] at hi <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals first
    | (rcases hi with rfl | rfl | rfl <;> constructor <;> intro e' <;>
        have := congrArg Fin.val ((ladderPiece_inj w).1 e').1 <;> omega)
    | (subst hi; exact ⟨(ladderPiece_ne_inl w _ _ _).symm, (ladderPiece_ne_inl w _ _ _).symm⟩)

/-- The two strands between share no piece. -/
theorem disjoint_between {x : (diagram w).Piece} (hx : x ∈ betweenPieces w c c' (hi w c))
    (hy : x ∈ betweenPieces w c c' (lo w c)) : False := by
  have hlt : c.1 < c'.1 := h.lt
  have hc' := c'.isLt
  obtain ⟨i, -, h₂, hi'⟩ := mem_strandPieces_cases w _ _ _ (by omega) x hx
  obtain ⟨j, -, h₄, hj⟩ := mem_strandPieces_cases w _ _ _ (by omega) x hy
  exact lo_ne_hi w c (rowPieces_inj w (by simp only [turn]; omega) (by simp only [turn]; omega)
    hi' hj).1.symm

omit h in
/-- The first piece of a walk and its middle are those of the crossings. -/
theorem mem_roundSteps {mid : List ((diagram w).Piece × Bool)} {s : (diagram w).Piece × Bool} :
    s ∈ roundSteps w c c' mid ↔ (s.2 = true ∧ s.1 ∈ leftSide w c c') ∨ s ∈ mid ∨
      (s.2 = false ∧ s.1 ∈ rightSide w c c') := by
  obtain ⟨x, b⟩ := s
  simp only [roundSteps, List.mem_append, List.mem_map, List.mem_reverse, Prod.mk.injEq]
  cases b <;> simp

omit h in
/-- The pieces of the sides. -/
theorem mem_leftSide {x : (diagram w).Piece} :
    x ∈ leftSide w c c' ↔ x = ladderPiece w c 7 ∨ x ∈ betweenPieces w c c' (hi w c) ∨
      x = ladderPiece w c' 0 := by
  simp only [leftSide, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

omit h in
/-- The pieces of the sides. -/
theorem mem_rightSide {x : (diagram w).Piece} :
    x ∈ rightSide w c c' ↔ x = ladderPiece w c 6 ∨ x ∈ betweenPieces w c c' (lo w c) ∨
      x = ladderPiece w c' 1 := by
  simp only [rightSide, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- A side has no piece twice. -/
theorem nodup_side {p : Fin m} {k k' : Fin 8} :
    ((ladderPiece w c k :: betweenPieces w c c' p : List (diagram w).Piece) ++
      [ladderPiece w c' k']).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun e => (h.ne_of_mem_between e k).1 rfl, ?_⟩,
    List.nodup_singleton _, fun x hx y hy => ?_⟩
  · exact nodup_strandPieces w p _ _ (by have := c'.isLt; have : c.1 < c'.1 := h.lt; omega)
  obtain rfl := List.mem_singleton.1 hy
  rcases List.mem_cons.1 hx with rfl | hx
  · exact fun e => h.ne ((ladderPiece_inj w).1 e).1
  · exact (h.ne_of_mem_between hx k').2

/-- The pieces of a walk are different. -/
theorem nodup_walk {mid : List ((diagram w).Piece × Bool)} {ks : List (Fin 8)}
    (hmid : mid.map Prod.fst = ks.map fun k => ladderPiece w c' k) (hks : ks.Nodup)
    (h0 : 0 ∉ ks) (h1 : 1 ∉ ks) :
    (((ladderPiece w c 5, false) :: roundSteps w c c' mid).map Prod.fst).Nodup := by
  have e : (roundSteps w c c' mid).map Prod.fst =
      leftSide w c c' ++ ks.map (fun k => ladderPiece w c' k) ++ (rightSide w c c').reverse := by
    simp [roundSteps, hmid, Function.comp_def]
  have between : ∀ {p : Fin m} {x : (diagram w).Piece}, x ∈ betweenPieces w c c' p →
      ∀ {d : Fin w.length} {k : Fin 8}, d = c ∨ d = c' → x ≠ ladderPiece w d k :=
    fun hx d k hd => by
    rcases hd with rfl | rfl
    exacts [(h.ne_of_mem_between hx k).1, (h.ne_of_mem_between hx k).2]
  have inj := @ladderPiece_inj _ w
  rw [List.map_cons, e, List.nodup_cons]
  refine ⟨fun hx => ?_, List.nodup_append.2 ⟨List.nodup_append.2
    ⟨h.nodup_side, hks.map fun _ _ e => (inj.1 e).2, fun x hx y hy => ?_⟩,
    List.nodup_reverse.2 h.nodup_side, fun x hx y hy => ?_⟩⟩
  · simp only [List.mem_append, List.mem_map, List.mem_reverse, mem_leftSide, mem_rightSide] at hx
    rcases hx with ((e | e | e) | ⟨k, -, e⟩) | e | e | e
    · exact absurd (inj.1 e).2 (by decide)
    · exact between e (.inl rfl) rfl
    · exact h.ne (inj.1 e).1
    · exact h.ne (inj.1 e).1.symm
    · exact absurd (inj.1 e).2 (by decide)
    · exact between e (.inl rfl) rfl
    · exact h.ne (inj.1 e).1
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    rcases mem_leftSide.1 hx with rfl | hx | rfl
    · exact fun e => h.ne (inj.1 e).1
    · exact between hx (.inr rfl)
    · exact fun e => h0 ((inj.1 e).2 ▸ hk)
  · rw [List.mem_reverse] at hy
    intro e
    subst e
    rcases List.mem_append.1 hx with hx | hx
    · rcases mem_leftSide.1 hx with rfl | hx | rfl <;>
        rcases mem_rightSide.1 hy with e | hy | e
      · exact absurd (inj.1 e).2 (by decide)
      · exact between hy (.inl rfl) rfl
      · exact h.ne (inj.1 e).1
      · exact between hx (.inl rfl) e
      · exact h.disjoint_between hx hy
      · exact between hx (.inr rfl) e
      · exact h.ne (inj.1 e).1.symm
      · exact between hy (.inr rfl) rfl
      · exact absurd (inj.1 e).2 (by decide)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rcases mem_rightSide.1 hy with e | hy | e
      · exact h.ne (inj.1 e).1.symm
      · exact between hy (.inr rfl) rfl
      · exact h1 ((inj.1 e).2 ▸ hk)

/-- A step of a walk is used once. -/
theorem injective_walk {mid : List ((diagram w).Piece × Bool)} {ks : List (Fin 8)}
    (hmid : mid.map Prod.fst = ks.map fun k => ladderPiece w c' k) (hks : ks.Nodup)
    (h0 : 0 ∉ ks) (h1 : 1 ∉ ks) :
    Function.Injective fun j => (walkOf w c (roundSteps w c c' mid) j).1 := by
  intro i j e
  simp only [walkOf, List.get_eq_getElem] at e
  have hn := h.nodup_walk hmid hks h0 h1
  have hi : i.1 < (((ladderPiece w c 5, false) :: roundSteps w c c' mid).map Prod.fst).length := by
    simpa using i.isLt
  have hj : j.1 < (((ladderPiece w c 5, false) :: roundSteps w c c' mid).map Prod.fst).length := by
    simpa using j.isLt
  exact Fin.ext ((hn.getElem_inj_iff (hi := hi) (hj := hj)).1
    (by rw [List.getElem_map, List.getElem_map]; exact e))

/-- A step of the walk between the thick edges is on a piece of thickness one. -/
theorem thickness_digon (j : Fin ((digonSteps w c c').length + 1)) :
    (diagram w).pieceThickness r' (walkOf w c (digonSteps w c c') j).1 = 1 := by
  have hmem := List.get_mem ((ladderPiece w c 5, false) :: digonSteps w c c') j
  replace hmem := List.mem_cons.1 hmem
  simp only [walkOf]
  rcases hmem with e | e
  · rw [e, thickness_ladderPiece, h.first']; rfl
  rcases mem_roundSteps.1 e with ⟨-, e⟩ | e | ⟨-, e⟩
  · exact h.thickness_side (.inr rfl) (.inl e)
  · simp only [List.mem_singleton] at e
    rw [e, thickness_ladderPiece, h.last']; rfl
  · exact h.thickness_side (.inr rfl) (.inr e)

/-- The collapsed thicknesses are those with both thick edges and the flow round the bigon. -/
theorem collapsed_eq (x : (diagram w).Piece) : (collapsed w c c' r' x : ℤ) =
    (diagram w).pieceThickness r' x + (diagram w).walkFlow (walkOf w c (digonSteps w c c')) x := by
  refine Int.toNat_of_nonneg ?_
  by_cases hx : ∃ j, (walkOf w c (digonSteps w c c') j).1 = x
  · obtain ⟨j, rfl⟩ := hx
    rw [h.thickness_digon j,
      (diagram w).walkFlow_apply (w := walkOf w c (digonSteps w c c'))
        (h.injective_walk (mid := [(ladderPiece w c' 4, false)]) (ks := [4]) rfl (by simp) (by simp)
          (by simp))]
    cases (walkOf w c (digonSteps w c c') j).2 <;> simp
  · rw [(diagram w).walkFlow_of_notMem (fun j e => hx ⟨j, e⟩)]
    simp

/-- They are also those with the last crossing smoothed and the flow round the longer walk. -/
theorem collapsed_eq_move (x : (diagram w).Piece) : (collapsed w c c' r' x : ℤ) =
    (diagram w).pieceThickness r x + (diagram w).walkFlow (walkOf w c (moveSteps w c c')) x := by
  rw [h.collapsed_eq, walkFlow_walkOf, walkFlow_walkOf]
  simp only [digonSteps, moveSteps, roundSteps, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  suffices e : ((diagram w).pieceThickness r' x : ℤ) + stepFlow w x (ladderPiece w c' 4, false) =
      (diagram w).pieceThickness r x + (stepFlow w x (ladderPiece w c' 2, true) +
        stepFlow w x (ladderPiece w c' 5, true) + stepFlow w x (ladderPiece w c' 3, false)) by
    linarith
  rcases x with e | ⟨d, k⟩
  · simp [stepFlow, DrawnDiagram.pieceThickness, ladderPiece_ne_inl]
  change Fin w.length at d
  rw [show (Sum.inr (d, k) : (diagram w).Piece) = ladderPiece w d k from rfl]
  rcases eq_or_ne d c' with rfl | hd
  · simp only [thickness_ladderPiece, h.last, h.last']
    unfold stepFlow
    fin_cases k <;> simp [ladderPiece_inj w]
  · have : wide w r' d = wide w r d := by simp only [wide, h.agree d hd]
    simp only [thickness_ladderPiece, this]
    simp [stepFlow, ladderPiece_inj w, Ne.symm hd]

end IsBigon

end BraidDrawing

end GlFoam
