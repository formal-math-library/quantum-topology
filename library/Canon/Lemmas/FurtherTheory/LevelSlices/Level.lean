/-
The slice of elementary tangles drawn by a level of a parenthesised diagram.
-/
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.StrandChord.CombinatorialKontsevich

/-!
# Levels as slices

A level of a decomposed parenthesised diagram is a bracketed tensor product of elementary oriented
tangles: a slice of the combinatorial Kontsevich integral.  The brackets of the slice are those of
the cut below the level, with the two ends of a maximum, a minimum or a crossing taken as one
letter.  On the strands through the cut above the level, the factor of the combinatorial Kontsevich
integral is the element of the level with the Knizhnik–Zamolodchikov associator.

## Main definitions and results

* `FurtherTheory.LevelSlices.slice`: a level as a slice.
* `FurtherTheory.LevelSlices.IsUpward`: the crossing of the level joins upward strands.
* `FurtherTheory.LevelSlices.glue_level`: the element of the level is the factor of its slice.
-/

namespace FurtherTheory.LevelSlices

open StrandChord Kontsevich Diagram StrandChord.combinatorialKontsevich

/-- The elementary tangles of a row of pieces, with the directions `t` of the strands at the upper
ends of the row and `b` at the lower ones. -/
def pieces : List Elementary → List Bool → List Bool → List ElementaryFactor
  | .id :: s, x :: t, _ :: b => .strand x :: pieces s t b
  | .crossPos :: s, _ :: _ :: t, _ :: _ :: b => .cross true :: pieces s t b
  | .crossNeg :: s, _ :: _ :: t, _ :: _ :: b => .cross false :: pieces s t b
  | .max :: s, t, y :: _ :: b => .cap y :: pieces s t b
  | .min :: s, x :: _ :: t, b => .cup (!x) :: pieces s t b
  | _, _, _ => []

/-- The word with one letter for each piece of a level. -/
def pieceWord : Level.Shape → NonAssocWord Unit
  | .crossing _ t _ => (t : WithOne (FreeMagma Unit))
  | .cap t _ => (t : WithOne (FreeMagma Unit))
  | .cup t _ => (t : WithOne (FreeMagma Unit))
  | l@(.move ..) => l.below

/-- A tree of elementary tangles: the leaf number `q` from the left is `e q`. -/
def label (e : ℕ → ElementaryFactor) : FreeMagma Unit → FreeMagma ElementaryFactor
  | .of _ => .of (e 0)
  | .mul x y => label e x * label (fun q => e (x.length + q)) y

/-- A word of elementary tangles: the letter number `q` from the left is `e q`. -/
def wordLabel (e : ℕ → ElementaryFactor) (w : NonAssocWord Unit) : BracketedSlice :=
  WithOne.recOneCoe 1 (fun t => (label e t : NonAssocWord ElementaryFactor)) w

/-- A level as a slice. -/
def slice (l : Level) : BracketedSlice :=
  wordLabel (fun q => (pieces l.shape.row (Level.signList l.top) (Level.signList l.bottom)).getD q
    (.strand true)) (pieceWord l.shape)

/-- The letters of a labelled tree. -/
theorem factors_label (e : ℕ → ElementaryFactor) (t : FreeMagma Unit) :
    BracketedSlice.factors ((label e t : FreeMagma ElementaryFactor) : WithOne _) =
      (List.range t.length).map e := by
  induction t generalizing e with
  | ih1 a => rfl
  | ih2 x y ihx ihy =>
    have h : BracketedSlice.factors ((label e (x * y) : FreeMagma ElementaryFactor) : WithOne _) =
        BracketedSlice.factors ((label e x : FreeMagma ElementaryFactor) : WithOne _) ++
        BracketedSlice.factors ((label (fun q => e (x.length + q)) y :
          FreeMagma ElementaryFactor) : WithOne (FreeMagma ElementaryFactor)) := by
      show FreeMonoid.toList (NonAssocWord.toFreeMonoid
        (((label e x : FreeMagma ElementaryFactor) : NonAssocWord ElementaryFactor) *
          ((label (fun q => e (x.length + q)) y : FreeMagma ElementaryFactor) :
            NonAssocWord ElementaryFactor))) = _
      rw [map_mul, FreeMonoid.toList_mul]
      rfl
    rw [h, ihx, ihy, show (x * y).length = x.length + y.length from rfl, List.range_add,
      List.map_append, List.map_map]
    rfl

/-- The letters of a labelled word. -/
theorem factors_wordLabel (e : ℕ → ElementaryFactor) (w : NonAssocWord Unit) :
    BracketedSlice.factors (wordLabel e w) = (List.range w.length).map e := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact factors_label e t

/-- The number of pieces of a row. -/
theorem length_pieces {s : List Elementary} {t b : List Bool}
    (h : Diagram.Sliced.orientedRow s t b = true) : (pieces s t b).length = s.length := by
  induction s, t, b using Diagram.Sliced.orientedRow.induct <;>
    simp_all [Diagram.Sliced.orientedRow, pieces]

/-- The pieces of a row without their directions. -/
def forget : ElementaryFactor → Elementary
  | .strand _ => .id
  | .cross true => .crossPos
  | .cross false => .crossNeg
  | .cap _ => .max
  | .cup _ => .min

/-- The elementary tangles of a row are its pieces. -/
theorem map_forget_pieces {s : List Elementary} {t b : List Bool}
    (h : Diagram.Sliced.orientedRow s t b = true) : (pieces s t b).map forget = s := by
  induction s, t, b using Diagram.Sliced.orientedRow.induct <;>
    simp_all [Diagram.Sliced.orientedRow, pieces, forget]

/-- A slice has the pieces of its level. -/
theorem factors_slice (l : Level) : (slice l).factors =
    pieces l.shape.row (Level.signList l.top) (Level.signList l.bottom) := by
  have hlen := length_pieces l.oriented
  have hw : (pieceWord l.shape).length = l.shape.row.length := by
    generalize l.shape = s
    cases s with
    | @crossing pos t i hi =>
      have hi' : i < t.length := hi
      show t.length = _
      simp [Level.Shape.row]; omega
    | @cap t i hi =>
      have hi' : i < t.length := hi
      show t.length = _
      simp [Level.Shape.row]; omega
    | @cup t i hi =>
      have hi' : i < t.length := hi
      show t.length = _
      simp [Level.Shape.row]; omega
    | @move rev t i A B C hi =>
      obtain ⟨h1, h2⟩ := Level.Shape.width_move rev t i A B C hi
      rw [Level.Shape.row_move, List.length_replicate, Level.Shape.width]
      show (Level.Shape.move rev t i A B C (hi := hi)).below.length = _
      omega
  rw [slice, factors_wordLabel, hw, ← hlen]
  refine List.ext_getElem (by simp) fun q h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h2]

/-- All crossings of a row join upward strands. -/
def UpCrossings : List Elementary → List Bool → Prop
  | .crossPos :: s, x :: y :: t => x = true ∧ y = true ∧ UpCrossings s t
  | .crossNeg :: s, x :: y :: t => x = true ∧ y = true ∧ UpCrossings s t
  | .id :: s, _ :: t => UpCrossings s t
  | .min :: s, _ :: _ :: t => UpCrossings s t
  | .max :: s, t => UpCrossings s t
  | _, _ => True

/-- A row without crossings has no crossing of a downward strand. -/
theorem upCrossings_of_forall {s : List Elementary} (h : ∀ e ∈ s, e.isCross = false)
    (t : List Bool) : UpCrossings s t := by
  induction s generalizing t with
  | nil => trivial
  | cons e s ih =>
    have hs := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e List.mem_cons_self
    cases e <;> rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> first | trivial | exact hs _

/-- The crossing of a level, if it has one, joins two upward strands. -/
def IsUpward (l : Level) : Prop :=
  ∀ pos t i hi, l.shape = .crossing pos t i (hi := hi) →
    (Level.signList l.top).getD i false = true ∧ (Level.signList l.top).getD (i + 1) false = true

/-- A level whose crossing joins upward strands has a row of upward crossings. -/
theorem IsUpward.upCrossings {l : Level} (hl : IsUpward l) :
    UpCrossings l.shape.row (Level.signList l.top) := by
  unfold IsUpward at hl
  revert hl
  generalize l.shape = s
  generalize Level.signList l.top = t
  intro hl
  have hid : ∀ r, ∀ e ∈ List.replicate r Elementary.id, e.isCross = false := fun r e he => by
    rw [List.eq_of_mem_replicate he]
    rfl
  cases s with
  | @crossing pos tr i hi =>
    obtain ⟨h1, h2⟩ := hl pos tr i hi rfl
    simp only [Level.Shape.row, List.append_assoc, List.singleton_append]
    generalize tr.length - 1 - i = r
    clear hi hl
    induction i generalizing t with
    | zero =>
      rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp at h1
      · simp at h2
      · cases pos <;> exact ⟨h1, h2, upCrossings_of_forall (hid r) t⟩
    | succ i ih =>
      rcases t with _ | ⟨x, t⟩
      · simp at h1
      · exact ih t h1 h2
  | @cap tr i hi =>
    refine upCrossings_of_forall (fun e he => ?_) t
    simp only [Level.Shape.row, List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    exacts [hid _ e he, rfl, hid _ e he]
  | @cup tr i hi =>
    refine upCrossings_of_forall (fun e he => ?_) t
    simp only [Level.Shape.row, List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    exacts [hid _ e he, rfl, hid _ e he]
  | @move rev tr i A B C hi =>
    exact upCrossings_of_forall (fun e he => hid _ e (Level.Shape.row_move .. ▸ he)) t

/-- The directions at the ends of the elementary tangles of a row. -/
theorem flatMap_dirs_pieces {s : List Elementary} {t b : List Bool}
    (h : Diagram.Sliced.orientedRow s t b = true) (hu : UpCrossings s t) :
    (pieces s t b).flatMap ElementaryFactor.topDirs = t ∧
      (pieces s t b).flatMap ElementaryFactor.bottomDirs = b := by
  induction s, t, b using Diagram.Sliced.orientedRow.induct <;>
    simp_all [Diagram.Sliced.orientedRow, pieces, UpCrossings, ElementaryFactor.topDirs,
      ElementaryFactor.bottomDirs, Bool.eq_not]

/-- An end point of a slice as an end of a row. -/
def rowEnd : ℕ ⊕ ℕ → Bool × ℕ := Sum.elim (fun p => (true, p)) fun p => (false, p)

/-- An elementary tangle has as many end points on each side as its piece. -/
theorem ends_forget (g : ElementaryFactor) :
    (forget g).ends true = g.topDirs.length ∧ (forget g).ends false = g.bottomDirs.length := by
  rcases g with _ | (_ | _) | _ | _ <;> exact ⟨rfl, rfl⟩

/-- The arcs of a slice are the strands of its row. -/
theorem rowEnd_arcEnd (l : List ElementaryFactor) (e : ℕ ⊕ ℕ) :
    rowEnd (arcEnd l e) = simpleThrough (l.map forget) (rowEnd e) := by
  induction l generalizing e with
  | nil => rcases e with p | p <;> rfl
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ends_forget g
    have hc : arcEnd (g :: l) e =
        if Sum.elim (fun p => decide (p < g.topDirs.length))
          (fun p => decide (p < g.bottomDirs.length)) e then g.arc e
        else Sum.map (· + g.topDirs.length) (· + g.bottomDirs.length)
          (arcEnd l (Sum.map (· - g.topDirs.length) (· - g.bottomDirs.length) e)) := rfl
    have harc : ∀ e : ℕ ⊕ ℕ, Sum.elim (fun p => decide (p < g.topDirs.length))
        (fun p => decide (p < g.bottomDirs.length)) e = true →
        rowEnd (g.arc e) = (forget g).through (rowEnd e) := by
      rcases g with _ | (_ | _) | _ | _ <;> rintro (p | p) hp <;>
        simp [ElementaryFactor.topDirs, ElementaryFactor.bottomDirs] at hp <;>
        simp [ElementaryFactor.arc, rowEnd, forget, Elementary.through, hp]
    have hrest : ∀ e : ℕ ⊕ ℕ, rowEnd (Sum.map (· + g.topDirs.length) (· + g.bottomDirs.length) e) =
        ((rowEnd e).1, (rowEnd e).2 + (forget g).ends (rowEnd e).1) := by
      rintro (p | p)
      · exact congrArg (fun n => (true, p + n)) h1.symm
      · exact congrArg (fun n => (false, p + n)) h2.symm
    have hdec : ∀ e : ℕ ⊕ ℕ, Sum.elim (fun p => decide (p < g.topDirs.length))
        (fun p => decide (p < g.bottomDirs.length)) e = true ↔
          (rowEnd e).2 < (forget g).ends (rowEnd e).1 := by
      rintro (p | p)
      · exact decide_eq_true_iff.trans (by rw [← h1]; rfl)
      · exact decide_eq_true_iff.trans (by rw [← h2]; rfl)
    have hsub : ∀ e : ℕ ⊕ ℕ, rowEnd (Sum.map (· - g.topDirs.length) (· - g.bottomDirs.length) e) =
        ((rowEnd e).1, (rowEnd e).2 - (forget g).ends (rowEnd e).1) := by
      rintro (p | p)
      · exact congrArg (fun n => (true, p - n)) h1.symm
      · exact congrArg (fun n => (false, p - n)) h2.symm
    rw [hc, List.map_cons, simpleThrough]
    by_cases he : (rowEnd e).2 < (forget g).ends (rowEnd e).1
    · rw [if_pos ((hdec e).2 he), if_pos he, harc e ((hdec e).2 he)]
    · rw [if_neg (fun h => he ((hdec e).1 h)), if_neg he, hrest, ih, hsub]

/-- The word of end points of a labelled tree whose letters all have one end point. -/
theorem lift_label_one {f : BracketedSlice →* NonAssocWord Unit} {e : ℕ → ElementaryFactor}
    {t : FreeMagma Unit} (he : ∀ q < t.length, f (NonAssocWord.of (e q)) = NonAssocWord.of ()) :
    f ((label e t : FreeMagma ElementaryFactor) : WithOne (FreeMagma ElementaryFactor)) =
      (t : WithOne (FreeMagma Unit)) := by
  induction t generalizing e with
  | ih1 a => exact he 0 Nat.zero_lt_one
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    have h : f ((label e (x * y) : FreeMagma ElementaryFactor) :
        WithOne (FreeMagma ElementaryFactor)) =
        f ((label e x : FreeMagma ElementaryFactor) : WithOne (FreeMagma ElementaryFactor)) *
        f ((label (fun q => e (x.length + q)) y : FreeMagma ElementaryFactor) :
          WithOne (FreeMagma ElementaryFactor)) :=
      map_mul f ((label e x : FreeMagma ElementaryFactor) : NonAssocWord ElementaryFactor)
        ((label (fun q => e (x.length + q)) y : FreeMagma ElementaryFactor) :
          NonAssocWord ElementaryFactor)
    rw [h, ihx fun q hq => he q (by omega), ihy fun q hq => he _ (by omega)]
    rfl

/-- The word of end points of a labelled tree all of whose letters but one have one end point. -/
theorem lift_label {f : BracketedSlice →* NonAssocWord Unit} {e : ℕ → ElementaryFactor}
    {t : FreeMagma Unit} {i : ℕ} (hi : i < t.length)
    (he : ∀ q < t.length, q ≠ i → f (NonAssocWord.of (e q)) = NonAssocWord.of ()) :
    f ((label e t : FreeMagma ElementaryFactor) : WithOne (FreeMagma ElementaryFactor)) =
      NonAssocWord.substAt (f (NonAssocWord.of (e i))) t i := by
  induction t generalizing e i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rfl
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    have h : f ((label e (x * y) : FreeMagma ElementaryFactor) :
        WithOne (FreeMagma ElementaryFactor)) =
        f ((label e x : FreeMagma ElementaryFactor) : WithOne (FreeMagma ElementaryFactor)) *
        f ((label (fun q => e (x.length + q)) y : FreeMagma ElementaryFactor) :
          WithOne (FreeMagma ElementaryFactor)) :=
      map_mul f ((label e x : FreeMagma ElementaryFactor) : NonAssocWord ElementaryFactor)
        ((label (fun q => e (x.length + q)) y : FreeMagma ElementaryFactor) :
          NonAssocWord ElementaryFactor)
    rw [h]
    show _ = if i < x.length then NonAssocWord.substAt _ x i * (y : NonAssocWord Unit)
        else (x : NonAssocWord Unit) * NonAssocWord.substAt _ y (i - x.length)
    split_ifs with hx
    · rw [ihx hx fun q hq hne => he q (by omega) hne, lift_label_one fun q hq => he _ (by omega)
        (by omega)]
    · rw [lift_label_one fun q hq => he q (by omega) (by omega), ihy (i := i - x.length) (by omega)
        fun q hq hne => he _ (by omega) (by omega), show x.length + (i - x.length) = i by omega]

/-- The piece of a row at a place. -/
theorem forget_getD_pieces {s : List Elementary} {t b : List Bool}
    (h : Diagram.Sliced.orientedRow s t b = true) (q : ℕ) :
    forget ((pieces s t b).getD q (.strand true)) = s.getD q .id := by
  conv_rhs => rw [← map_forget_pieces h]
  exact (List.getD_map (f := forget) (d := .strand true) ..).symm

/-- A vertical strand of a row is a vertical strand of the slice. -/
theorem getD_pieces_of_id {s : List Elementary} {t b : List Bool}
    (h : Diagram.Sliced.orientedRow s t b = true) {q : ℕ} (hq : s.getD q .id = .id) :
    ∃ up, (pieces s t b).getD q (.strand true) = .strand up := by
  have h2 := (forget_getD_pieces h q).trans hq
  revert h2
  generalize (pieces s t b).getD q (.strand true) = g
  rcases g with up | (_ | _) | _ | _ <;> intro h2 <;>
    first | exact ⟨_, rfl⟩ | simp [forget] at h2

/-- The row of a level with one piece has this piece at its place and vertical strands elsewhere. -/
theorem getD_replicate_append (i r : ℕ) (g : Elementary) (q : ℕ) :
    (List.replicate i Elementary.id ++ [g] ++ List.replicate r Elementary.id).getD q Elementary.id =
      if q = i then g else Elementary.id := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy q i with h | rfl | h
  · rw [if_neg (by omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simpa using h)]
    simp [h]
  · simp
  · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.getElem?_replicate]
    split_ifs <;> rfl

/-- The word of end points of a labelled word whose letters all have one end point. -/
theorem lift_wordLabel_one {f : BracketedSlice →* NonAssocWord Unit} {e : ℕ → ElementaryFactor}
    {w : NonAssocWord Unit}
    (he : ∀ q < w.length, f (NonAssocWord.of (e q)) = NonAssocWord.of ()) :
    f (wordLabel e w) = w := by
  induction w using WithOne.recOneCoe with
  | one => exact map_one f
  | coe t => exact lift_label_one he

/-- The words of the end points of the slice of a level. -/
theorem words_slice (s : Level.Shape) (t b : List Bool)
    (h : Diagram.Sliced.orientedRow s.row t b = true) :
    BracketedSlice.bottomWord (wordLabel (fun q => (pieces s.row t b).getD q (.strand true))
        (pieceWord s)) = s.below ∧
      BracketedSlice.topWord (wordLabel (fun q => (pieces s.row t b).getD q (.strand true))
        (pieceWord s)) = match s with
        | .move .. => s.below
        | _ => s.above := by
  have hone : ∀ q, s.row.getD q .id = .id →
      BracketedSlice.topWord (NonAssocWord.of ((pieces s.row t b).getD q (.strand true))) =
        NonAssocWord.of () ∧
      BracketedSlice.bottomWord (NonAssocWord.of ((pieces s.row t b).getD q (.strand true))) =
        NonAssocWord.of () := fun q hq => by
    obtain ⟨up, hup⟩ := getD_pieces_of_id h hq
    rw [hup]
    exact ⟨rfl, rfl⟩
  have hi := fun q => forget_getD_pieces h q
  cases s with
  | @crossing pos tr i hp =>
    have hrow := getD_replicate_append i (tr.length - 1 - i) (if pos then .crossPos else .crossNeg)
    have hc : ∃ p, (pieces (Level.Shape.crossing pos tr i (hi := hp)).row t b).getD i
        (.strand true) = .cross p := by
      have h1 := (hi i).trans ((hrow i).trans (if_pos rfl))
      revert h1
      generalize (pieces _ t b).getD i (.strand true) = g
      rcases g with up | p | _ | _ <;> intro h1 <;>
        first | exact ⟨_, rfl⟩ | (cases pos <;> simp [forget] at h1)
    obtain ⟨p, hp'⟩ := hc
    refine ⟨(lift_label (f := BracketedSlice.bottomWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).2).trans ?_,
      (lift_label (f := BracketedSlice.topWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).1).trans ?_⟩ <;> rw [hp'] <;> rfl
  | @cap tr i hp =>
    have hrow := getD_replicate_append i (tr.length - 1 - i) .max
    obtain ⟨p, hp'⟩ : ∃ p, (pieces (Level.Shape.cap tr i (hi := hp)).row t b).getD i
        (.strand true) = .cap p := by
      have h1 := (hi i).trans ((hrow i).trans (if_pos rfl))
      revert h1
      generalize (pieces _ t b).getD i (.strand true) = g
      rcases g with up | (_ | _) | _ | _ <;> intro h1 <;>
        first | exact ⟨_, rfl⟩ | simp [forget] at h1
    refine ⟨(lift_label (f := BracketedSlice.bottomWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).2).trans ?_,
      (lift_label (f := BracketedSlice.topWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).1).trans ?_⟩ <;> rw [hp'] <;> rfl
  | @cup tr i hp =>
    have hrow := getD_replicate_append i (tr.length - 1 - i) .min
    obtain ⟨p, hp'⟩ : ∃ p, (pieces (Level.Shape.cup tr i (hi := hp)).row t b).getD i
        (.strand true) = .cup p := by
      have h1 := (hi i).trans ((hrow i).trans (if_pos rfl))
      revert h1
      generalize (pieces _ t b).getD i (.strand true) = g
      rcases g with up | (_ | _) | _ | _ <;> intro h1 <;>
        first | exact ⟨_, rfl⟩ | simp [forget] at h1
    refine ⟨(lift_label (f := BracketedSlice.bottomWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).2).trans ?_,
      (lift_label (f := BracketedSlice.topWord) hp fun q _ hne =>
      (hone q ((hrow q).trans (if_neg hne))).1).trans ?_⟩ <;> rw [hp'] <;> rfl
  | @move rev tr i A B C hp =>
    have hrow : ∀ q, (Level.Shape.move rev tr i A B C (hi := hp)).row.getD q .id = .id := by
      intro q
      rw [Level.Shape.row_move, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    exact ⟨lift_wordLabel_one fun q _ => (hone q (hrow q)).2,
      lift_wordLabel_one fun q _ => (hone q (hrow q)).1⟩

/-- A row without crossings has the value without chords. -/
theorem tensorValue_of_forget (m : ℕ) (l : List ElementaryFactor)
    (hl : ∀ g ∈ l, (forget g).isCross = false) (a : ℕ) : tensorValue m l a = 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    have hg : factorValue m g a = 1 := by
      have := hl g List.mem_cons_self
      rcases g with _ | (_ | _) | _ | _ <;> first | rfl | simp [forget, Elementary.isCross] at this
    show factorValue m g a * tensorValue m l (a + g.topDirs.length) = 1
    rw [hg, one_mul, ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]

/-- Vertical strands to the left of a slice move it to the right. -/
theorem tensorValue_append_of_id (m : ℕ) (l l' : List ElementaryFactor)
    (hl : ∀ g ∈ l, forget g = .id) (a : ℕ) :
    tensorValue m (l ++ l') a = tensorValue m l' (a + l.length) := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    have hg := hl g List.mem_cons_self
    obtain ⟨up, rfl⟩ : ∃ up, g = .strand up := by
      rcases g with _ | (_ | _) | _ | _ <;> first | exact ⟨_, rfl⟩ | simp [forget] at hg
    show 1 * tensorValue m (l ++ l') (a + 1) = _
    rw [one_mul, ih fun g hg => hl g (List.mem_cons_of_mem _ hg), List.length_cons]
    congr 1
    omega

/-- The tensor product of the elementary tangles of a level. -/
theorem tensorValue_pieces (m : ℕ) (s : Level.Shape) (t b : List Bool)
    (h : Diagram.Sliced.orientedRow s.row t b = true) :
    tensorValue m (pieces s.row t b) 0 = match s with
      | .crossing pos _ i => factorValue m (.cross pos) i
      | _ => 1 := by
  have hmap := map_forget_pieces h
  have hno : (∀ e ∈ s.row, e.isCross = false) → tensorValue m (pieces s.row t b) 0 = 1 := fun hs =>
    tensorValue_of_forget m _ (fun g hg => hs _ (hmap ▸ List.mem_map_of_mem hg)) 0
  cases s with
  | @crossing pos tr i hp =>
    obtain ⟨l₁, l₂, hl, h1, h2⟩ := List.map_eq_append_iff.1 (hmap.trans (List.append_assoc ..))
    obtain ⟨g, l₃, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2
    have hg : g = .cross pos := by
      rcases g with _ | (_ | _) | _ | _ <;> cases pos <;> simp [forget] at h3 <;> rfl
    have hid : ∀ n, ∀ l : List ElementaryFactor, l.map forget = List.replicate n Elementary.id →
        ∀ g ∈ l, forget g = .id := fun n l hl g hg =>
      List.eq_of_mem_replicate (hl ▸ List.mem_map_of_mem hg)
    have hlen : l₁.length = i := by
      rw [← List.length_map (f := forget), h1, List.length_replicate]
    rw [hl, tensorValue_append_of_id m l₁ _ (hid _ _ h1), hlen, hg]
    show factorValue m _ (0 + i) * tensorValue m l₃ _ = _
    rw [tensorValue_of_forget m l₃ fun g hg => by rw [hid _ _ h4 g hg]; rfl, mul_one, Nat.zero_add]
  | @cap tr i hp =>
    refine hno fun e he => ?_
    simp only [Level.Shape.row, List.mem_append, List.mem_replicate, List.mem_singleton] at he
    rcases he with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩ <;> rfl
  | @cup tr i hp =>
    refine hno fun e he => ?_
    simp only [Level.Shape.row, List.mem_append, List.mem_replicate, List.mem_singleton] at he
    rcases he with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩ <;> rfl
  | @move rev tr i A B C hp =>
    refine hno fun e he => ?_
    rw [Level.Shape.row_move] at he
    rw [List.eq_of_mem_replicate he]
    rfl

open MonomialCoherence in
/-- The associator element of two words of equal length is a quotient of products of cabled
associators. -/
theorem boundaryAssociator_eq {m : ℕ} {u v : NonAssocWord Unit} (hu : u.length = m)
    (hv : v.length = m) : boundaryAssociator m u v =
      (combWord kzAssociator_isAssociator m 0 u 0 *
        (combWord kzAssociator_isAssociator m 0 v 0)⁻¹).val := by
  induction u using WithOne.recOneCoe with
  | one =>
    obtain rfl : v = 1 := NonAssocWord.length_eq_zero_iff.mp (hv.trans hu.symm)
    rw [combWord_one, inv_one, mul_one]
    rfl
  | coe u =>
    induction v using WithOne.recOneCoe with
    | one =>
      have := FreeMagma.length_pos u
      rw [NonAssocWord.length_coe] at hu
      rw [NonAssocWord.length_one] at hv
      omega
    | coe v =>
      obtain ⟨h0, h1, -, h2, h3, -⟩ := Classical.choose_spec monomialAssociator.exists_isFamily
      rw [combWord_coe, combWord_coe, ← toCompleted_family hu hv]
      exact congrArg (CompletedHorizontalAlgebra.toCompleted ℂ (Fin m))
        (eq_family monomialAssociator (fun n hn u v hu hv => h0 n u v hn hu hv) h1 h2 h3 hu hv)

open MonomialCoherence in
/-- The associator element of a move of brackets is the associator, cabled over the three words. -/
theorem boundaryAssociator_move {m : ℕ} (rev : Bool) (t : FreeMagma Unit) (i : ℕ)
    (A B C : FreeMagma Unit) (hi : i < t.length)
    (hm : (Level.Shape.move rev t i A B C (hi := hi)).width = m) :
    boundaryAssociator m (Level.Shape.move rev t i A B C (hi := hi)).above
        (Level.Shape.move rev t i A B C (hi := hi)).below =
      CompletedChordAlgebra.pull ℂ (Level.Shape.cabling i A.length B.length C.length)
        (if rev then Ring.inverse kzAssociator else kzAssociator) := by
  obtain ⟨h1, h2⟩ := Level.Shape.width_move rev t i A B C hi
  have hm' : (Level.Shape.move rev t i A B C (hi := hi)).above.length = m := hm
  rw [boundaryAssociator_eq hm' (by omega)]
  have key := combWord_substAt_move kzAssociator_isAssociator (N := m) 0 t i A B C hi (by omega)
  have hc : (Level.Shape.cabling i A.length B.length C.length : Fin m → Option (Fin 3)) =
      cable m (0 + i) (0 + i + A.length) (0 + i + A.length + B.length)
        (0 + i + A.length + B.length + C.length) := by
    funext c
    simp only [Level.Shape.cabling, cable, Nat.zero_add]
  have hr : Level.Shape.rightWord A B C = ((A * (B * C) : FreeMagma Unit) : NonAssocWord Unit) :=
    rfl
  have hl : Level.Shape.leftWord A B C = ((A * B * C : FreeMagma Unit) : NonAssocWord Unit) := rfl
  cases rev with
  | false =>
    show (combWord _ m 0 (NonAssocWord.substAt (Level.Shape.rightWord A B C) t i) 0 *
      (combWord _ m 0 (NonAssocWord.substAt (Level.Shape.leftWord A B C) t i) 0)⁻¹).val = _
    rw [hr, hl, key, mul_inv_cancel_right, hc, assocAt, val_pullU]
    rfl
  | true =>
    show (combWord _ m 0 (NonAssocWord.substAt (Level.Shape.leftWord A B C) t i) 0 *
      (combWord _ m 0 (NonAssocWord.substAt (Level.Shape.rightWord A B C) t i) 0)⁻¹).val = _
    rw [hr, hl, key, mul_inv_rev, mul_inv_cancel_left, hc, assocAt, ← map_inv,
      val_pullU, if_pos rfl, ← Ring.inverse_unit, IsAssociator.val_unit]

/-- The unit `R` of two neighbouring strands, or its inverse, is supported on these strands. -/
theorem supportedOn_factorValue (m i : ℕ) (pos : Bool) :
    CompletedChordAlgebra.SupportedOn ℂ {p : Fin m | p.val = i ∨ p.val = i + 1}
      (factorValue m (.cross pos) i) := by
  have hone : CompletedChordAlgebra.SupportedOn ℂ {p : Fin m | p.val = i ∨ p.val = i + 1} 1 := by
    have h1 := CompletedChordAlgebra.supportedOn_pull (R := ℂ)
      (fun _ : Fin m => (none : Option (Fin 1))) 1
    rw [map_one] at h1
    exact h1.mono fun s hs => absurd rfl hs
  have hr : ∀ h : i + 1 < m, pullU ℂ (BraidRep.pair m i)
      (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 2) 1) =
        CompletedChordAlgebra.rMatrix ℂ (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ := fun h => by
    refine pullU_rMatrix_of_filter ℂ _ (by decide) ?_ ?_ <;>
      refine Finset.ext fun c => ?_ <;>
      rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] <;>
      simp only [Finset.mem_univ, true_and, BraidRep.pair] <;>
      split_ifs <;> simp <;> omega
  have hsub : {p : Fin m | BraidRep.pair m i p ≠ none} ⊆ {p : Fin m | p.val = i ∨ p.val = i + 1} :=
    fun p hp => by
      by_contra hne
      rw [Set.mem_ofPred_eq, not_or] at hne
      exact hp (by rw [BraidRep.pair, if_neg hne.1, if_neg hne.2])
  show CompletedChordAlgebra.SupportedOn ℂ _ (if h : i + 1 < m then
    (if pos then CompletedChordAlgebra.rMatrix ℂ (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩
      else (CompletedChordAlgebra.rMatrix ℂ (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩)⁻¹).val else 1)
  split_ifs with h hp
  · rw [← hr h]
    exact (CompletedChordAlgebra.supportedOn_pull _ _).mono hsub
  · rw [← hr h, ← map_inv]
    exact (CompletedChordAlgebra.supportedOn_pull _ _).mono hsub
  · exact hone

/-- The factor of the integral at the cut above a level. -/
theorem glue_level {ι : Type} [DecidableEq ι] (s : Level.Shape) (t b : List Bool)
    (h : Diagram.Sliced.orientedRow s.row t b = true) {m : ℕ} (hm : m = s.width) (d : Fin m → Bool)
    (hup : ∀ pos tr i hi, s = .crossing pos tr i (hi := hi) →
      ∀ p : Fin m, p.val = i ∨ p.val = i + 1 → d p = true)
    {e : Fin m → ι} (he : Function.Injective e) :
    CompletedChordAlgebra.glue ℂ (fun p => (e p, 0)) (fun _ => true)
        (CompletedChordAlgebra.glue ℂ (fun p => (p, 0)) (fun p => !d p)
          (boundaryAssociator m s.above (BracketedSlice.topWord
            (wordLabel (fun q => (pieces s.row t b).getD q (.strand true)) (pieceWord s)))) *
        tensorValue m (pieces s.row t b) 0) =
      CompletedChordAlgebra.glue ℂ (fun p => (e (p.cast hm.symm), 0)) (fun p => d (p.cast hm.symm))
        (Level.Shape.value kzAssociator s) := by
  subst hm
  have hp0 : Function.Injective fun p : Fin s.width => (p, 0) := fun p q h => (Prod.mk.inj h).1
  have he0 : Function.Injective fun p : Fin s.width => (e p, 0) := fun p q h =>
    he (Prod.mk.inj h).1
  have hself : boundaryAssociator s.width s.above s.above = 1 := by
    rw [boundaryAssociator_eq (m := s.width) rfl rfl, mul_inv_cancel, Units.val_one]
  rw [(words_slice s t b h).2, tensorValue_pieces _ s t b h]
  cases s with
  | @crossing pos tr i hi =>
    show CompletedChordAlgebra.glue ℂ _ _ (CompletedChordAlgebra.glue ℂ _ _
      (boundaryAssociator _ (Level.Shape.crossing pos tr i (hi := hi)).above
        (Level.Shape.crossing pos tr i (hi := hi)).above) * factorValue _ (.cross pos) i) = _
    rw [hself, CompletedChordAlgebra.glue_one hp0, one_mul]
    exact CompletedChordAlgebra.glue_congr_of_supportedOn he0 he0 (fun _ _ => rfl)
      (fun _ _ _ _ _ h => h) (fun p hp => (hup pos tr i hi rfl p hp).symm)
      (supportedOn_factorValue _ i pos)
  | @cap tr i hi =>
    show CompletedChordAlgebra.glue ℂ _ _ (CompletedChordAlgebra.glue ℂ _ _
      (boundaryAssociator _ (Level.Shape.cap tr i (hi := hi)).above
        (Level.Shape.cap tr i (hi := hi)).above) * 1) = CompletedChordAlgebra.glue ℂ _ _ 1
    rw [hself, CompletedChordAlgebra.glue_one hp0, one_mul, CompletedChordAlgebra.glue_one he0]
    exact (CompletedChordAlgebra.glue_one he0 _).symm
  | @cup tr i hi =>
    show CompletedChordAlgebra.glue ℂ _ _ (CompletedChordAlgebra.glue ℂ _ _
      (boundaryAssociator _ (Level.Shape.cup tr i (hi := hi)).above
        (Level.Shape.cup tr i (hi := hi)).above) * 1) = CompletedChordAlgebra.glue ℂ _ _ 1
    rw [hself, CompletedChordAlgebra.glue_one hp0, one_mul, CompletedChordAlgebra.glue_one he0]
    exact (CompletedChordAlgebra.glue_one he0 _).symm
  | @move rev tr i A B C hi =>
    show CompletedChordAlgebra.glue ℂ _ _ (CompletedChordAlgebra.glue ℂ _ _
      (boundaryAssociator _ (Level.Shape.move rev tr i A B C (hi := hi)).above
        (Level.Shape.move rev tr i A B C (hi := hi)).below) * 1) = _
    rw [mul_one, boundaryAssociator_move rev tr i A B C hi rfl]
    exact CompletedChordAlgebra.glue_glue ℂ hp0 he0 _ _ he0 (fun _ => rfl)
      (fun a b h1 h2 => absurd h2 (lt_irrefl _)) (fun a => by simp) _

/-- The directions at the end points of the slice of a level whose crossing, if any, joins upward
strands. -/
theorem dirs_slice (l : Level) (hu : IsUpward l) :
    (slice l).topDirs = Level.signList l.top ∧ (slice l).bottomDirs = Level.signList l.bottom := by
  unfold BracketedSlice.topDirs BracketedSlice.bottomDirs
  rw [factors_slice]
  exact flatMap_dirs_pieces l.oriented hu.upCrossings

end FurtherTheory.LevelSlices
