/-
The normal form of a cabled layer between words side by side.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerForm

/-!
# The normal form of a block

Through each segment of a layer runs one word: the words on its two ends, one of them turned
around when the segment turns.  A block of crossingless words side by side, a cabled layer and
words side by side depends up to moves on these words alone, whatever the multiplicities of the
segments between their ends.  So a turnback may pass from one end of a segment to the other, and
a block closes no circle when none of its words through the segments does.

## Main definitions

* `FoamCat.sideBlock`: words side by side, a cabled layer, words side by side.
* `FoamCat.layerThrough`: the words through the segments.
* `FoamCat.layerNormal`: the normal form.

## Main results

* `FoamCat.wordMove_layerNormal`: a block moves to its normal form.
* `FoamCat.isCircleFree_layerNormal`: no circle.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The words at the ends of the segment number `t` on one side of a layer. -/
def endPieces (slots : List ℕ) (L : List (ℕ × List PlanarPiece)) (t : ℕ) :
    List (ℕ × List PlanarPiece) :=
  ((slots.zip L).filter fun z => z.1 == t).map Prod.snd

/-- The word through a segment with the words `A` at its ends below and `C` at those above. -/
def joinEnds : List (ℕ × List PlanarPiece) → List (ℕ × List PlanarPiece) → ℕ × List PlanarPiece
  | [x], [y] => (x.1, x.2 ++ y.2)
  | [], [y, y'] => (wordAfter y'.1 y'.2, turnWord y'.1 y'.2 ++ y.2)
  | [x, x'], [] => (x.1, x.2 ++ turnWord x'.1 x'.2)
  | _, _ => (0, [])

/-- The number of segments of a layer. -/
abbrev segmentCount (l : TangleLayer r) : ℕ :=
  (layerSegments l 0).length

/-- The words through the segments of a layer. -/
def layerThrough (l : TangleLayer r) (lA lC : List (ℕ × List PlanarPiece)) :
    List (ℕ × List PlanarPiece) :=
  (List.range (segmentCount l)).map fun t =>
    joinEnds (endPieces (bottomSlots l) lA t) (endPieces (topSlots l) lC t)

/-- Words side by side, a cabled layer, words side by side. -/
def sideBlock (e : ℕ → List (TangleStrand r)) (l : TangleLayer r)
    (lA lC : List (ℕ × List PlanarPiece)) : List PlanarPiece :=
  sideWord lA ++ (cableLayer e l).map PlanarPiece.ofLayer ++ sideWord lC

/-- The words of the planar part of a normal form: those through the segments, one closed by
nested cups or caps when its segment turns. -/
def normalPieces (l : TangleLayer r) (T : List (ℕ × List PlanarPiece)) :
    List (ℕ × List PlanarPiece) :=
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inl _) => T.modify l.1.length fun x =>
      (x.1 + wordAfter x.1 x.2, x.2 ++ nestedCaps (wordAfter x.1 x.2))
  | .inr (.inr (.inl _)) => T.modify l.1.length fun x => (0, nestedCups x.1 ++ x.2)
  | .inr (.inr (.inr _)) => T

/-- The crossings of a normal form. -/
def normalCrossings (l : TangleLayer r) (T : List (ℕ × List PlanarPiece)) : List PlanarPiece :=
  let p := l.1.length
  match l.2.1 with
  | .inl f => f.elim
  | .inr (.inr (.inr (_, _, o))) =>
      (grid o ((sideTops T).getD p 0) ((sideTops T).getD (p + 1) 0)).map
        (PlanarPiece.move ((sideTops T).take p).sum)
  | _ => []

/-- A block with the words `T` through its segments, in normal form. -/
def layerNormal (l : TangleLayer r) (T : List (ℕ × List PlanarPiece)) : List PlanarPiece :=
  sideWord (normalPieces l T) ++ normalCrossings l T

/-- The strands below a normal form. -/
abbrev normalBottom (l : TangleLayer r) (T : List (ℕ × List PlanarPiece)) : ℕ :=
  (sideBottoms (normalPieces l T)).sum

/-- Crossingless words side by side fit a layer with the multiplicities `μ`. -/
structure IsLayerSides (l : TangleLayer r) (μ : ℕ → ℕ) (lA lC : List (ℕ × List PlanarPiece)) :
    Prop where
  tops_eq : sideTops lA = (bottomSlots l).map μ
  bottoms_eq : sideBottoms lC = (topSlots l).map μ
  fits_below : IsSide lA
  fits_above : IsSide lC
  planar_above : ∀ p ∈ lC, wordCrossings p.2 = 0
  planar_below : ∀ p ∈ lA, wordCrossings p.2 = 0

/-! ### The words through the segments -/

theorem endPieces_append {s₁ s₂ : List ℕ} {L₁ L₂ : List (ℕ × List PlanarPiece)}
    (h : s₁.length = L₁.length) (t : ℕ) :
    endPieces (s₁ ++ s₂) (L₁ ++ L₂) t = endPieces s₁ L₁ t ++ endPieces s₂ L₂ t := by
  simp [endPieces, List.zip_append h]

theorem endPieces_range' : ∀ (L : List (ℕ × List PlanarPiece)) {c n : ℕ}, L.length = n →
    ∀ t : ℕ, endPieces (List.range' c n) L t = if c ≤ t then (L[t - c]?).toList else []
  | [], _, n, h, t => by subst h; simp [endPieces]
  | z :: L, c, n, h, t => by
    subst h
    have ih := endPieces_range' L (c := c + 1) rfl t
    simp only [endPieces, List.length_cons, List.range'_succ, List.zip_cons_cons,
      List.filter_cons] at ih ⊢
    rcases Nat.lt_trichotomy c t with h | rfl | h
    · obtain ⟨d, rfl⟩ : ∃ d, t = c + 1 + d := ⟨t - (c + 1), by omega⟩
      simp [ih, show c ≠ c + 1 + d by omega, show c + 1 + d - c = d + 1 by omega,
        show c + 1 + d - (c + 1) = d by omega, show c ≤ c + 1 + d by omega]
    · simp [ih]
    · simp [ih, show c ≠ t by omega, show ¬ c ≤ t by omega, show ¬ c + 1 ≤ t by omega]

theorem endPieces_range {L : List (ℕ × List PlanarPiece)} {n : ℕ} (h : L.length = n) (t : ℕ) :
    endPieces (List.range n) L t = (L[t]?).toList := by
  simpa [List.range_eq_range'] using endPieces_range' L (c := 0) h t

/-- Segments with one end on each side. -/
theorem map_range'_eq_stack {f : ℕ → ℕ × List PlanarPiece}
    {A C : List (ℕ × List PlanarPiece)} {c n : ℕ} (hA : A.length = n) (hC : C.length = n)
    (h : ∀ (i : ℕ) (_ : i < A.length) (_ : i < C.length), f (c + i) = joinEnds [A[i]] [C[i]]) :
    (List.range' c n).map f = stackPieces A C := by
  refine List.ext_getElem (by simp [stackPieces, hA, hC]) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_range'] at h₁
  simp [stackPieces, List.getElem_range', h i (by omega) (by omega), joinEnds]

theorem range_three (a b c : ℕ) :
    List.range (a + b + c) = List.range a ++ List.range' a b ++ List.range' (a + b) c := by
  simp [List.range_eq_range', ← List.range'_append_1]

theorem getD_cut {α : Type*} {L₁ : List α} {n : ℕ} (h : L₁.length = n) (L₃ : List α) (x d : α) :
    (L₁ ++ x :: L₃).getD n d = x := by
  subst h
  simp [List.getD_eq_getElem?_getD]

theorem getD_cut_succ {α : Type*} {L₁ : List α} {n : ℕ} (h : L₁.length = n) (L₃ : List α)
    (x y d : α) : (L₁ ++ x :: y :: L₃).getD (n + 1) d = y := by
  subst h
  simp [List.getD_eq_getElem?_getD]

theorem modify_cut {α : Type*} (f : α → α) : ∀ {L₁ : List α} {n : ℕ}, L₁.length = n →
    ∀ (L₃ : List α) (x : α), (L₁ ++ x :: L₃).modify n f = L₁ ++ f x :: L₃
  | [], _, rfl, _, _ => rfl
  | y :: L₁, _, rfl, L₃, x => congrArg (y :: ·) (modify_cut f (L₁ := L₁) rfl L₃ x)

theorem exists_three_parts {α : Type*} {L : List α} {a b c : ℕ} (h : L.length = a + b + c) :
    ∃ L₁ L₂ L₃ : List α, L = L₁ ++ L₂ ++ L₃ ∧ L₁.length = a ∧ L₂.length = b ∧ L₃.length = c :=
  ⟨L.take a, (L.drop a).take b, (L.drop a).drop b,
    by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
    by simp; omega, by simp; omega, by simp; omega⟩

variable {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
  {A₁ A₃ C₁ C₃ : List (ℕ × List PlanarPiece)} {a₁ a₂ c₁ c₂ : ℕ × List PlanarPiece}

theorem layerThrough_cross (hA₁ : A₁.length = pw.length) (hC₁ : C₁.length = pw.length)
    (hA₃ : A₃.length = qw.length) (hC₃ : C₃.length = qw.length) :
    layerThrough (pw, .inr (.inr (.inr (x, y, o))), qw) (A₁ ++ [a₁, a₂] ++ A₃)
        (C₁ ++ [c₁, c₂] ++ C₃) =
      stackPieces A₁ C₁ ++ [(a₁.1, a₁.2 ++ c₂.2), (a₂.1, a₂.2 ++ c₁.2)] ++
        stackPieces A₃ C₃ := by
  have hn : segmentCount ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) =
      pw.length + 2 + qw.length := by simp [segmentCount, layerSegments]; omega
  simp only [layerThrough, hn, bottomSlots, topSlots]
  rw [range_three, List.map_append, List.map_append]
  congr 1
  congr 1
  · refine (congrArg (List.map _) List.range_eq_range').trans
      (map_range'_eq_stack hA₁ hC₁ fun i h₁ h₂ => ?_)
    rw [Nat.zero_add, endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_range hA₁, endPieces_range hC₁, endPieces_range' _ hA₃, endPieces_range' _ hC₃,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, if_neg (by omega),
      if_neg (by omega)]
    simp [endPieces, show pw.length ≠ i by omega, show pw.length + 1 ≠ i by omega]
  · simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
    simp (disch := simp [hA₁, hC₁]) only [endPieces_append]
    simp only [endPieces_range hA₁, endPieces_range hC₁, endPieces_range' _ hA₃,
      endPieces_range' _ hC₃]
    simp [endPieces, joinEnds, hA₁, hC₁]
  · refine map_range'_eq_stack hA₃ hC₃ fun i h₁ h₂ => ?_
    rw [endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_range hA₁, endPieces_range hC₁, endPieces_range' _ hA₃, endPieces_range' _ hC₃,
      if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp [endPieces, show pw.length ≠ pw.length + 2 + i by omega,
      show pw.length + 1 ≠ pw.length + 2 + i by omega]

theorem layerThrough_cup (hA₁ : A₁.length = pw.length) (hC₁ : C₁.length = pw.length)
    (hA₃ : A₃.length = qw.length) (hC₃ : C₃.length = qw.length) :
    layerThrough (pw, .inr (.inr (.inl x)), qw) (A₁ ++ A₃) (C₁ ++ [c₁, c₂] ++ C₃) =
      stackPieces A₁ C₁ ++ [(wordAfter c₂.1 c₂.2, turnWord c₂.1 c₂.2 ++ c₁.2)] ++
        stackPieces A₃ C₃ := by
  have hn : segmentCount ((pw, .inr (.inr (.inl x)), qw) : TangleLayer r) =
      pw.length + 1 + qw.length := by simp [segmentCount, layerSegments]; omega
  simp only [layerThrough, hn, bottomSlots, topSlots]
  rw [range_three, List.map_append, List.map_append]
  congr 1
  congr 1
  · refine (congrArg (List.map _) List.range_eq_range').trans
      (map_range'_eq_stack hA₁ hC₁ fun i h₁ h₂ => ?_)
    rw [Nat.zero_add, endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_range hA₁, endPieces_range hC₁,
      endPieces_range' _ hA₃, endPieces_range' _ hC₃, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, if_neg (by omega), if_neg (by omega)]
    simp [endPieces, show pw.length ≠ i by omega]
  · simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
    simp (disch := simp [hA₁, hC₁]) only [endPieces_append]
    simp only [endPieces_range hA₁, endPieces_range hC₁, endPieces_range' _ hA₃,
      endPieces_range' _ hC₃]
    simp [endPieces, joinEnds, hA₁, hC₁]
  · refine map_range'_eq_stack hA₃ hC₃ fun i h₁ h₂ => ?_
    rw [endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_range hA₁, endPieces_range hC₁,
      endPieces_range' _ hA₃, endPieces_range' _ hC₃,
      if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp [endPieces, show pw.length ≠ pw.length + 1 + i by omega]

theorem layerThrough_cap (hA₁ : A₁.length = pw.length) (hC₁ : C₁.length = pw.length)
    (hA₃ : A₃.length = qw.length) (hC₃ : C₃.length = qw.length) :
    layerThrough (pw, .inr (.inl x), qw) (A₁ ++ [a₁, a₂] ++ A₃) (C₁ ++ C₃) =
      stackPieces A₁ C₁ ++ [(a₁.1, a₁.2 ++ turnWord a₂.1 a₂.2)] ++ stackPieces A₃ C₃ := by
  have hn : segmentCount ((pw, .inr (.inl x), qw) : TangleLayer r) =
      pw.length + 1 + qw.length := by simp [segmentCount, layerSegments]; omega
  simp only [layerThrough, hn, bottomSlots, topSlots]
  rw [range_three, List.map_append, List.map_append]
  congr 1
  congr 1
  · refine (congrArg (List.map _) List.range_eq_range').trans
      (map_range'_eq_stack hA₁ hC₁ fun i h₁ h₂ => ?_)
    rw [Nat.zero_add, endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_range hA₁, endPieces_range hC₁,
      endPieces_range' _ hA₃, endPieces_range' _ hC₃, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂, if_neg (by omega), if_neg (by omega)]
    simp [endPieces, show pw.length ≠ i by omega]
  · simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
    simp (disch := simp [hA₁, hC₁]) only [endPieces_append]
    simp only [endPieces_range hA₁, endPieces_range hC₁, endPieces_range' _ hA₃,
      endPieces_range' _ hC₃]
    simp [endPieces, joinEnds, hA₁, hC₁]
  · refine map_range'_eq_stack hA₃ hC₃ fun i h₁ h₂ => ?_
    rw [endPieces_append (by simp; omega), endPieces_append (by simp; omega),
      endPieces_append (by simp; omega), endPieces_range hA₁, endPieces_range hC₁,
      endPieces_range' _ hA₃, endPieces_range' _ hC₃,
      if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp [endPieces, show pw.length ≠ pw.length + 1 + i by omega]

/-! ### Blocks move to their normal forms -/

/-- **A cabled cup among words side by side** is one more word. -/
theorem sideWord_insert_cup {A C : List (ℕ × List PlanarPiece)} {W : List PlanarPiece}
    (hA : IsSide A) (hC : IsSide C) (hW : Fits 0 W) :
    WordMove (sideBottoms (A ++ C)).sum
      (sideWord (A ++ C) ++ W.map (PlanarPiece.move (sideTops A).sum))
      (sideWord (A ++ (0, W) :: C)) := by
  obtain ⟨f, f'⟩ := fits_sideWord hA
  obtain ⟨g, -⟩ := fits_sideWord hC
  rw [sideWord_append, sideWord_append, sideWord, List.append_assoc, sideBottoms, List.map_append,
    List.sum_append, ← List.map_append]
  refine WordMove.append_left (f.pad _) ?_
  rw [f.wordAfter_pad, f']
  refine WordMove.move _ ?_
  have h := WordMove.interchange hW g
  simp only [Nat.zero_add, map_move_zero] at h
  exact h.symm

/-- **A cabled cap among words side by side** is one more word. -/
theorem sideWord_insert_cap {m : ℕ} {A C : List (ℕ × List PlanarPiece)} {W : List PlanarPiece}
    (hA : IsSide A) (hW : Fits m W) (hW' : wordAfter m W = 0) :
    WordMove ((sideBottoms A).sum + m + (sideBottoms C).sum)
      (W.map (PlanarPiece.move (sideBottoms A).sum) ++ sideWord (A ++ C))
      (sideWord (A ++ (m, W) :: C)) := by
  obtain ⟨f, f'⟩ := fits_sideWord hA
  rw [sideWord_append, sideWord_append, sideWord, hW', map_move_zero, ← List.append_assoc,
    List.map_append, ← List.append_assoc]
  refine WordMove.append _ ?_
  rw [← f']
  exact ((WordMove.interchange f hW).symm).pad _

theorem IsSide.append_iff {L L' : List (ℕ × List PlanarPiece)} :
    IsSide (L ++ L') ↔ IsSide L ∧ IsSide L' :=
  List.forall_mem_append

theorem leftCount_eq {e : ℕ → List (TangleStrand r)} {μ : ℕ → ℕ} {p n : ℕ} (hp : p ≤ n)
    (he : ∀ t < n, (e t).length = μ t) : leftCount e p = ((List.range p).map μ).sum := by
  refine congrArg List.sum (List.map_congr_left fun t ht => he t ?_)
  have := List.mem_range.1 ht
  omega

/-- Lengths are equal along equal rows. -/
theorem length_eq_of_tops {L : List (ℕ × List PlanarPiece)} {M : List ℕ} (h : sideTops L = M) :
    L.length = M.length := by
  simpa [sideTops] using congrArg List.length h

theorem length_eq_of_bottoms {L : List (ℕ × List PlanarPiece)} {M : List ℕ}
    (h : sideBottoms L = M) : L.length = M.length := by
  simpa [sideBottoms] using congrArg List.length h

variable {e : ℕ → List (TangleStrand r)} {μ : ℕ → ℕ} {l : TangleLayer r}
  {lA lC : List (ℕ × List PlanarPiece)}

/-- **A block moves to its normal form.** -/
theorem wordMove_layerNormal (h : IsLayerSides l μ lA lC)
    (he : ∀ t < segmentCount l, (e t).length = μ t) :
    WordMove (sideBottoms lA).sum (sideBlock e l lA lC) (layerNormal l (layerThrough l lA lC)) ∧
      IsSide (layerThrough l lA lC) ∧
      normalBottom l (layerThrough l lA lC) = (sideBottoms lA).sum := by
  obtain ⟨hT, hB, fA, fC, hcC, hcA⟩ := h
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · have hn : segmentCount ((pw, .inr (.inl x), qw) : TangleLayer r) =
        pw.length + 1 + qw.length := by simp [segmentCount, layerSegments]; omega
    simp only [bottomSlots, topSlots] at hT hB
    obtain ⟨A₁, A₂, A₃, rfl, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := lA) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_tops hT]; simp; omega)
    obtain ⟨C₁, C₂, C₃, rfl, hC₁, hC₂, hC₃⟩ := exists_three_parts (L := lC) (a := pw.length)
      (b := 0) (c := qw.length) (by rw [length_eq_of_bottoms hB]; simp)
    obtain rfl := List.length_eq_zero_iff.1 hC₂
    obtain ⟨⟨a, u⟩, ⟨b, v⟩, rfl⟩ := List.length_eq_two.1 hA₂
    rw [List.append_nil] at hB fC hcC ⊢
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, sideTops, sideBottoms] at hT hB
    obtain ⟨hT₁, hT₂⟩ := List.append_inj hT (by simp [hA₁])
    simp only [List.cons.injEq] at hT₂
    obtain ⟨hu', hv', hT₃⟩ := hT₂
    obtain ⟨hB₁, hB₃⟩ := List.append_inj hB (by simp [hC₁])
    obtain ⟨fA₁, fA₃⟩ := IsSide.append_iff.1 fA
    obtain ⟨fA₁, fA₂⟩ := IsSide.append_iff.1 fA₁
    obtain ⟨fC₁, fC₃⟩ := IsSide.append_iff.1 fC
    have hu : Fits a u := fA₂ (a, u) (by simp)
    have hv : Fits b v := fA₂ (b, v) (by simp)
    have hcv : wordCrossings v = 0 := hcA (b, v) (by simp)
    have e₁ : sideBottoms C₁ = sideTops A₁ := hB₁.trans hT₁.symm
    have e₃ : sideBottoms C₃ = sideTops A₃ := hB₃.trans hT₃.symm
    obtain ⟨s₁, s₁'⟩ := sideBottoms_stack e₁
    obtain ⟨f, f', -⟩ := fits_turnWord hv
    have hb : wordAfter a (u ++ turnWord b v) = b := by rw [wordAfter_append, hu', ← hv', f']
    have hc : leftCount e pw.length = (sideTops A₁).sum := by
      rw [leftCount_eq (n := segmentCount ((pw, .inr (.inl x), qw) : TangleLayer r)) (by omega) he]
      exact congrArg List.sum hT₁.symm
    have hmid : (e pw.length).length = μ pw.length := he _ (by omega)
    have hlen : (stackPieces A₁ C₁).length = pw.length := by simp [stackPieces, hA₁, hC₁]
    refine ⟨?_, ?_, ?_⟩
    · rw [layerThrough_cap hA₁ hC₁ hA₃ hC₃, sideBlock, map_ofLayer_cableLayer_cap, hc, hmid]
      refine (cap_form fC fA₁ fA₃ hu hv hu' hv'
        (by simp only [sideBottoms, sideTops, List.map_append]
            exact congrArg₂ (· ++ ·) e₁ e₃)).trans ?_
      have hst : stackPieces (A₁ ++ A₃) (C₁ ++ C₃) = stackPieces A₁ C₁ ++ stackPieces A₃ C₃ :=
        List.zipWith_append (by omega)
      obtain ⟨c, c'⟩ := fits_nestedCaps b
      have fu : Fits a (u ++ turnWord b v) := fits_append.2 ⟨hu, by rw [hu', ← hv']; exact f⟩
      have hW : Fits (a + b) (u ++ turnWord b v ++ nestedCaps b) :=
        fits_append.2 ⟨fu.pad _, by rwa [fu.wordAfter_pad, hb, ← Nat.two_mul]⟩
      have hW' : wordAfter (a + b) (u ++ turnWord b v ++ nestedCaps b) = 0 := by
        rw [wordAfter_append, fu.wordAfter_pad, hb, ← Nat.two_mul, c']
      simp only [layerNormal, normalPieces, normalCrossings, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append, modify_cut _ hlen, hb]
      rw [hst, ← List.append_assoc u, show (sideBottoms (A₁ ++ (a, u) :: (b, v) :: A₃)).sum =
        (sideBottoms A₁).sum + (a + b) + (sideBottoms A₃).sum by simp [Nat.add_assoc], ← s₁,
        ← (sideBottoms_stack e₃).1]
      exact ((((sidePair_nestedCaps hu hv hu' hv' hcv).move _).pad _).append _).trans
        (sideWord_insert_cap (isSide_stack fA₁ fC₁ e₁) hW hW')
    · rw [layerThrough_cap hA₁ hC₁ hA₃ hC₃]
      exact IsSide.append_iff.2 ⟨IsSide.append_iff.2 ⟨isSide_stack fA₁ fC₁ e₁,
        fun p hp => List.mem_singleton.1 hp ▸ fits_append.2 ⟨hu, by rw [hu', ← hv']; exact f⟩⟩,
        isSide_stack fA₃ fC₃ e₃⟩
    · rw [layerThrough_cap hA₁ hC₁ hA₃ hC₃]
      simp only [normalBottom, normalPieces, List.append_assoc, List.cons_append, List.nil_append,
        modify_cut _ hlen, hb]
      simp only [sideBottoms, List.map_append, List.map_cons] at s₁ ⊢
      rw [s₁, show (stackPieces A₃ C₃).map Prod.fst = A₃.map Prod.fst from (sideBottoms_stack e₃).1]
      simp [Nat.add_assoc]
  · have hn : segmentCount ((pw, .inr (.inr (.inl x)), qw) : TangleLayer r) =
        pw.length + 1 + qw.length := by simp [segmentCount, layerSegments]; omega
    simp only [bottomSlots, topSlots] at hT hB
    obtain ⟨A₁, A₂, A₃, rfl, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := lA) (a := pw.length)
      (b := 0) (c := qw.length) (by rw [length_eq_of_tops hT]; simp)
    obtain ⟨C₁, C₂, C₃, rfl, hC₁, hC₂, hC₃⟩ := exists_three_parts (L := lC) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_bottoms hB]; simp; omega)
    obtain rfl := List.length_eq_zero_iff.1 hA₂
    obtain ⟨⟨μ₁, u⟩, ⟨μ₂, v⟩, rfl⟩ := List.length_eq_two.1 hC₂
    rw [List.append_nil] at hT fA hcA ⊢
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, sideTops, sideBottoms] at hT hB
    obtain ⟨hT₁, hT₃⟩ := List.append_inj hT (by simp [hA₁])
    obtain ⟨hB₁, hB₂⟩ := List.append_inj hB (by simp [hC₁])
    simp only [List.cons.injEq] at hB₂
    obtain ⟨rfl, rfl, hB₃⟩ := hB₂
    obtain ⟨fA₁, fA₃⟩ := IsSide.append_iff.1 fA
    obtain ⟨fC₁, fC₃⟩ := IsSide.append_iff.1 fC
    obtain ⟨fC₁, fC₂⟩ := IsSide.append_iff.1 fC₁
    have hu : Fits (μ pw.length) u := fC₂ (_, u) (by simp)
    have hv : Fits (μ pw.length) v := fC₂ (_, v) (by simp)
    have hcv : wordCrossings v = 0 := hcC (μ pw.length, v) (by simp)
    have e₁ : sideBottoms C₁ = sideTops A₁ := hB₁.trans hT₁.symm
    have e₃ : sideBottoms C₃ = sideTops A₃ := hB₃.trans hT₃.symm
    obtain ⟨s₁, s₁'⟩ := sideBottoms_stack e₁
    obtain ⟨s₃, s₃'⟩ := sideBottoms_stack e₃
    obtain ⟨f, f', -⟩ := fits_turnWord hv
    have hc : leftCount e pw.length = (sideBottoms C₁).sum := by
      rw [leftCount_eq (n := segmentCount ((pw, .inr (.inr (.inl x)), qw) : TangleLayer r))
        (by omega) he]
      exact congrArg List.sum hB₁.symm
    have hmid : (e pw.length).length = μ pw.length := he _ (by omega)
    have hlen : (stackPieces A₁ C₁).length = pw.length := by simp [stackPieces, hA₁, hC₁]
    refine ⟨?_, ?_, ?_⟩
    · rw [layerThrough_cup hA₁ hC₁ hA₃ hC₃, sideBlock, map_ofLayer_cableLayer_cup, hc, hmid]
      have e₁₃ : sideBottoms (C₁ ++ C₃) = sideTops (A₁ ++ A₃) := by
        simp only [sideBottoms, sideTops, List.map_append]
        exact congrArg₂ (· ++ ·) e₁ e₃
      refine (cup_form fA fC₁ fC₃ hu hv e₁₃).trans ?_
      have hst : stackPieces (A₁ ++ A₃) (C₁ ++ C₃) = stackPieces A₁ C₁ ++ stackPieces A₃ C₃ :=
        List.zipWith_append (by omega)
      obtain ⟨c, c'⟩ := fits_nestedCups (wordAfter (μ pw.length) v)
      simp only [layerNormal, normalPieces, normalCrossings, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append, modify_cut _ hlen]
      have hside : IsSide (stackPieces A₁ C₁ ++ stackPieces A₃ C₃) :=
        IsSide.append_iff.2 ⟨isSide_stack fA₁ fC₁ e₁, isSide_stack fA₃ fC₃ e₃⟩
      rw [hst, show (sideBottoms (A₁ ++ A₃)).sum =
        (sideBottoms (stackPieces A₁ C₁ ++ stackPieces A₃ C₃)).sum by
          rw [← hst, (sideBottoms_stack e₁₃).1], ← s₁']
      refine (WordMove.append_left (fits_sideWord hside).1 ?_).trans
        (sideWord_insert_cup (isSide_stack fA₁ fC₁ e₁) (isSide_stack fA₃ fC₃ e₃) ?_)
      · rw [(fits_sideWord hside).2, show (sideTops (stackPieces A₁ C₁ ++ stackPieces A₃ C₃)).sum =
          (sideTops (stackPieces A₁ C₁)).sum + 0 + (sideTops (stackPieces A₃ C₃)).sum by simp]
        exact ((nestedCups_sidePair hu hv hcv).move _).pad _
      · exact fits_append.2 ⟨c, by
          rw [c', Nat.two_mul]
          exact (fits_append.2 ⟨f, by rw [f']; exact hu⟩).pad _⟩
    · rw [layerThrough_cup hA₁ hC₁ hA₃ hC₃]
      exact IsSide.append_iff.2 ⟨IsSide.append_iff.2 ⟨isSide_stack fA₁ fC₁ e₁,
        fun p hp => List.mem_singleton.1 hp ▸ fits_append.2 ⟨f, by rw [f']; exact hu⟩⟩,
        isSide_stack fA₃ fC₃ e₃⟩
    · rw [layerThrough_cup hA₁ hC₁ hA₃ hC₃]
      simp only [normalBottom, normalPieces, List.append_assoc, List.cons_append, List.nil_append,
        modify_cut _ hlen]
      simp only [sideBottoms, List.map_append, List.map_cons] at s₁ s₃ ⊢
      rw [s₁, s₃]
      simp
  · have hn : segmentCount ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) =
        pw.length + 2 + qw.length := by simp [segmentCount, layerSegments]; omega
    simp only [bottomSlots, topSlots] at hT hB
    obtain ⟨A₁, A₂, A₃, rfl, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := lA) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_tops hT]; simp; omega)
    obtain ⟨C₁, C₂, C₃, rfl, hC₁, hC₂, hC₃⟩ := exists_three_parts (L := lC) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_bottoms hB]; simp; omega)
    obtain ⟨⟨a, w⟩, ⟨b, w'⟩, rfl⟩ := List.length_eq_two.1 hA₂
    obtain ⟨⟨β, v⟩, ⟨α, u⟩, rfl⟩ := List.length_eq_two.1 hC₂
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, sideTops, sideBottoms] at hT hB
    obtain ⟨hT₁, hT₂⟩ := List.append_inj hT (by simp [hA₁])
    simp only [List.cons.injEq] at hT₂
    obtain ⟨hw, hw', hT₃⟩ := hT₂
    obtain ⟨hB₁, hB₂⟩ := List.append_inj hB (by simp [hC₁])
    simp only [List.cons.injEq] at hB₂
    obtain ⟨rfl, rfl, hB₃⟩ := hB₂
    obtain ⟨fA₁, fA₃⟩ := IsSide.append_iff.1 fA
    obtain ⟨fA₁, fA₂⟩ := IsSide.append_iff.1 fA₁
    obtain ⟨fC₁, fC₃⟩ := IsSide.append_iff.1 fC
    obtain ⟨fC₁, fC₂⟩ := IsSide.append_iff.1 fC₁
    have hu : Fits (μ pw.length) u := fC₂ (_, u) (by simp)
    have hv : Fits (μ (pw.length + 1)) v := fC₂ (_, v) (by simp)
    have hcu : wordCrossings u = 0 := hcC (μ pw.length, u) (by simp)
    have hcv : wordCrossings v = 0 := hcC (μ (pw.length + 1), v) (by simp)
    have e₁ : sideBottoms C₁ = sideTops A₁ := hB₁.trans hT₁.symm
    have e₃ : sideBottoms C₃ = sideTops A₃ := hB₃.trans hT₃.symm
    obtain ⟨s₁, s₁'⟩ := sideBottoms_stack e₁
    obtain ⟨s₃, s₃'⟩ := sideBottoms_stack e₃
    have e₂ : sideBottoms (C₁ ++ [(μ pw.length, u), (μ (pw.length + 1), v)] ++ C₃) =
        sideTops (A₁ ++ [(a, w), (b, w')] ++ A₃) := by
      simp only [sideBottoms, sideTops, List.map_append, List.map_cons, List.map_nil, hw, hw']
        at e₁ e₃ ⊢
      rw [e₁, e₃]
    have hc : leftCount e pw.length = (sideBottoms C₁).sum := by
      rw [leftCount_eq (n := segmentCount ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r))
        (by omega) he]
      exact congrArg List.sum hB₁.symm
    have hmid : (e pw.length).length = μ pw.length := he _ (by omega)
    have hmid' : (e (pw.length + 1)).length = μ (pw.length + 1) := he _ (by omega)
    have hlen : (stackPieces A₁ C₁).length = pw.length := by simp [stackPieces, hA₁, hC₁]
    have hst : stackPieces (A₁ ++ [(a, w), (b, w')] ++ A₃)
        (C₁ ++ [(μ pw.length, u), (μ (pw.length + 1), v)] ++ C₃) =
        stackPieces A₁ C₁ ++ [(a, w ++ u), (b, w' ++ v)] ++ stackPieces A₃ C₃ := by
      simp only [stackPieces]
      rw [List.zipWith_append (by simp [hA₁, hC₁]), List.zipWith_append (by omega)]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [layerThrough_cross hA₁ hC₁ hA₃ hC₃, sideBlock, map_ofLayer_cableLayer_cross, hc, hmid,
        hmid']
      refine (cross_form o fA fC₁ fC₃ hu hv hcu hcv e₂).trans (WordMove.of_eq ?_)
      rw [hst]
      have hlen' : (sideTops (stackPieces A₁ C₁)).length = pw.length := by simpa using hlen
      simp only [layerNormal, normalPieces, normalCrossings, List.append_assoc, List.cons_append,
        List.nil_append]
      simp only [sideTops, List.map_append, List.map_cons] at hlen' ⊢
      rw [List.take_left' hlen', getD_cut hlen', getD_cut_succ hlen']
      simp only [sideTops] at s₁'
      rw [s₁', wordAfter_append, wordAfter_append, hw, hw']
    · rw [layerThrough_cross hA₁ hC₁ hA₃ hC₃, ← hst]
      exact isSide_stack fA (IsSide.append_iff.2 ⟨IsSide.append_iff.2
        ⟨fC₁, isSide_pair hu hv⟩, fC₃⟩) e₂
    · rw [layerThrough_cross hA₁ hC₁ hA₃ hC₃, ← hst]
      exact congrArg List.sum (sideBottoms_stack e₂).1

/-- The words of the planar part have room. -/
theorem isSide_normalPieces {T : List (ℕ × List PlanarPiece)} (hT : IsSide T) :
    IsSide (normalPieces l T) := by
  have key : ∀ (f : ℕ × List PlanarPiece → ℕ × List PlanarPiece) (_ : ∀ z, Fits z.1 z.2 →
      Fits (f z).1 (f z).2) (p : ℕ), IsSide (T.modify p f) := fun f hf p q hq => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    rw [List.getElem?_modify] at hi
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hi
    have fz := hT z (List.mem_of_getElem? hz)
    split
    exacts [hf z fz, fz]
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · refine key _ (fun z hz => fits_append.2 ⟨hz.pad _, ?_⟩) _
    rw [hz.wordAfter_pad, ← Nat.two_mul]
    exact (fits_nestedCaps _).1
  · refine key _ (fun z hz => fits_append.2 ⟨(fits_nestedCups _).1, ?_⟩) _
    rw [(fits_nestedCups _).2, Nat.two_mul]
    exact hz.pad _
  · exact hT

/-- The planar part closes no circle when no word through a segment does, and the crossings
are crossings only. -/
theorem normalPieces_spec {T : List (ℕ × List PlanarPiece)}
    (hl : T.length = segmentCount l) (hfree : ∀ p ∈ T, IsCapsCups p.1 p.2) (hT : IsSide T) :
    IsCapsCups (normalBottom l T) (sideWord (normalPieces l T)) ∧
      IsCrossingWord (wordAfter (normalBottom l T) (sideWord (normalPieces l T)))
        (normalCrossings l T) := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  all_goals simp only [segmentCount, layerSegments, List.length_append, List.length_mapIdx,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hl
  all_goals obtain ⟨T₁, T₂, T₃, rfl, h₁, h₂, h₃⟩ := exists_three_parts (L := T) hl
  · obtain ⟨⟨n, w⟩, rfl⟩ := List.length_eq_one_iff.1 h₂
    refine ⟨isCapsCups_sideWord fun p hp => ?_, isCrossingWord_nil _⟩
    simp only [normalPieces, List.append_assoc, List.cons_append, List.nil_append,
      modify_cut _ h₁, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [hfree p (by simp [hp]), (movesToCaps_nestedCaps (hfree (n, w) (by simp))).isCapsCups,
      hfree p (by simp [hp])]
  · obtain ⟨⟨n, w⟩, rfl⟩ := List.length_eq_one_iff.1 h₂
    refine ⟨isCapsCups_sideWord fun p hp => ?_, isCrossingWord_nil _⟩
    simp only [normalPieces, List.append_assoc, List.cons_append, List.nil_append,
      modify_cut _ h₁, List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [hfree p (by simp [hp]), (movesToCups_nestedCups (hfree (n, w) (by simp))).isCapsCups,
      hfree p (by simp [hp])]
  · obtain ⟨⟨n, w⟩, ⟨n', w'⟩, rfl⟩ := List.length_eq_two.1 h₂
    refine ⟨isCapsCups_sideWord hfree, ?_⟩
    simp only [normalBottom, normalPieces, normalCrossings]
    rw [(fits_sideWord hT).2]
    simp only [sideTops, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    have h₁' : (List.map (fun p => wordAfter p.1 p.2) T₁).length = pw.length := by simpa using h₁
    rw [getD_cut h₁', getD_cut_succ h₁', List.take_left' h₁',
      show (List.map (fun p => wordAfter p.1 p.2) T₁ ++ wordAfter n w :: wordAfter n' w' ::
          List.map (fun p => wordAfter p.1 p.2) T₃).sum =
        (List.map (fun p => wordAfter p.1 p.2) T₁).sum + (wordAfter n w + wordAfter n' w') +
          (List.map (fun p => wordAfter p.1 p.2) T₃).sum by simp [Nat.add_assoc]]
    exact (isCrossingWord_grid o _ _).move _ _

/-- **No circle**, when there is none through any segment. -/
theorem isCircleFree_layerNormal {T : List (ℕ × List PlanarPiece)}
    (hl : T.length = segmentCount l) (hT : IsSide T) (hfree : ∀ p ∈ T, IsCapsCups p.1 p.2) :
    IsCircleFree (normalBottom l T) (layerNormal l T) :=
  let ⟨h₁, h₂⟩ := normalPieces_spec hl hfree hT
  ⟨_, _, h₁, h₂, WordMove.refl _ _⟩

end FoamCat
