/-
The levels of colourings at the six-valent frame.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixData
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidPrefixLevel

/-!
# Levels at a six-valent frame

Four neighbouring letters `a`, `a + 1`, `a`, `a + 1` of a drawn braid closure are a six-valent
frame between the resolution with thick edges at three of them and the one with thick edges at the
three others.  With three roles for the colours above the first crossing, the levels and the
pieces of a colouring at the frame are those of the tables, and its word and choices are those
outside with the three letters and choices in between.

* `GlFoam.BraidDrawing.IsSixFrame`: the frame, with `GlFoam.BraidDrawing.IsSixFrame.roles` and
  `GlFoam.BraidDrawing.sixChoice` of a colouring.
* `GlFoam.BraidDrawing.IsSixFrame.level_window`, `IsSixFrame.pieceColour_inr`: the tables.
* `GlFoam.BraidDrawing.IsSixFrame.wideWord_eq`, `IsSixFrame.choicesOf_eq`: the words.
* `GlFoam.BraidDrawing.IsSixFrame.matched_iff`: colourings that agree outside.
-/

namespace GlFoam

namespace Vinyl

variable {k n : ℕ} {K : Type*} [DecidableEq K] {pos : Fin n → ℕ} {wd : Fin n → Bool}
  {a : Fin (n + 1) → Fin k → K}

/-- A step is the crossing by the change of the levels, at a smooth letter none. -/
theorem IsStep.eq_crossLevel_change {c : Fin n} {y y' : Fin k → K}
    (h : IsStep pos wd c y y') (hp : pos c + 1 < k) :
    y' = crossLevel (pos c) (decide (y' ≠ y)) y ∧ (wd c = false → decide (y' ≠ y) = false) := by
  cases hw : wd c
  · rw [IsStep, hw] at h
    obtain rfl : y' = y := by simpa using h
    simp [crossLevel]
  · exact ⟨h.eq_crossLevel hp hw, fun h => absurd h (by simp)⟩

omit [DecidableEq K] in
/-- In a window of positions a crossing is the crossing there. -/
theorem crossLevel_comp_window {k' a x : ℕ} {win : Fin k' → Fin k}
    (hwin : ∀ q, (win q : ℕ) = a + q) (hx : x + 1 < k') (b : Bool) (y : Fin k → K) :
    crossLevel (a + x) b y ∘ win = crossLevel x b (y ∘ win) := by
  have hlt : a + x + 1 < k := by
    have := (win ⟨x + 1, hx⟩).isLt
    rw [hwin] at this
    simp only at this
    omega
  cases b
  · simp [crossLevel]
  funext q
  have hinj : Function.Injective win := fun q q' e => Fin.ext (by
    have := congrArg Fin.val e
    rw [hwin, hwin] at this
    omega)
  simp only [crossLevel, dif_pos hlt, dif_pos hx, if_true, Function.comp_apply,
    ← hinj.swap_apply]
  refine congrArg y ?_
  rw [show win ⟨x, by omega⟩ = ⟨a + x, by omega⟩ from Fin.ext (hwin _),
    show win ⟨x + 1, hx⟩ = ⟨a + x + 1, hlt⟩ from Fin.ext (hwin _)]

omit [DecidableEq K] in
/-- Off the two positions of a letter a crossing changes nothing. -/
theorem crossLevel_apply_of_ne {a : ℕ} {q : Fin k} (h₁ : (q : ℕ) ≠ a) (h₂ : (q : ℕ) ≠ a + 1)
    (b : Bool) (y : Fin k → K) : crossLevel a b y q = y q := by
  unfold crossLevel
  split_ifs with ha hb
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
      fun e => h₂ (congrArg Fin.val e)]
  all_goals rfl

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool}

/-- Four neighbouring letters `a`, `a + 1`, `a`, `a + 1` with three thick edges at the two
ends. -/
structure IsSixFrame (w : List (Fin (m - 1) × Bool)) (c : Fin 4 → Fin w.length) (a p : ℕ)
    (back : Bool) (r r' : (diagram w).State) : Prop where
  /-- The letters are neighbours. -/
  index : ∀ x, (c x : ℕ) = p + x
  /-- The letters. -/
  letter : ∀ x, ((w.get (c x)).1 : ℕ) = a + BraidSix.position x
  /-- The thick edges at the start. -/
  start : ∀ x, wide w r (c x) = BraidSix.wideAt back x
  /-- The thick edges at the end. -/
  finish : ∀ x, wide w r' (c x) = BraidSix.wideAt (!back) x
  /-- Outside the two resolutions agree. -/
  outside : ∀ d, (∀ x, c x ≠ d) → wide w r' d = wide w r d

/-- The choices at the thick edges of a frame. -/
def sixChoice (c : Fin 4 → Fin w.length) (back : Bool) (α : LevelColouring w N r) (k : Fin 3) :
    Bool :=
  decide (α.1 (c (if back then k.succ else k.castSucc)).succ ≠
    α.1 (c (if back then k.succ else k.castSucc)).castSucc)

namespace IsSixFrame

variable (h : IsSixFrame w c a p back r r')

include h

/-- Backwards it is a frame as well. -/
theorem symm : IsSixFrame w c a p (!back) r' r :=
  ⟨h.index, h.letter, h.finish, fun x => by rw [Bool.not_not]; exact h.start x,
    fun d hd => (h.outside d hd).symm⟩

/-- The three positions are strands. -/
theorem lt : a + 2 < m := by
  have := letter_lt w (c 1)
  rw [h.letter 1] at this
  exact this

/-- The letters fit in the word. -/
theorem le_length : p + 4 ≤ w.length := by
  have := (c 3).isLt
  rw [h.index 3] at this
  exact this

/-- A position of the window. -/
def strand (q : Fin 3) : Fin m :=
  ⟨a + q, by have := h.lt; have := q.isLt; omega⟩

/-- The colours above the first crossing, by roles. -/
def roles (α : LevelColouring w N r) (q : Fin 3) : Fin N :=
  α.1 (c 0).castSucc (h.strand q)

/-- The choices at all four crossings are the changes. -/
theorem choiceAt_eq (α : LevelColouring w N r) (x : Fin 4) :
    BraidSix.choiceAt back (sixChoice c back α) x =
      decide (α.1 (c x).succ ≠ α.1 (c x).castSucc) := by
  obtain ⟨-, hsmooth⟩ := ((isStep_iff w N r (c x) _ _).2 (α.2.2 (c x))).eq_crossLevel_change
    (letter_lt w (c x))
  rw [h.start] at hsmooth
  cases back <;> fin_cases x <;>
    simp [BraidSix.choiceAt, sixChoice, BraidSix.wideAt] at hsmooth ⊢ <;> simp [hsmooth]

/-- **The levels in the frame**: in the window the roles moved by the choices, outside unchanged. -/
theorem level_window (α : LevelColouring w N r) : ∀ n, n ≤ 4 → ∀ l : Fin (w.length + 1),
    (l : ℕ) = p + n →
      α.1 l ∘ h.strand = h.roles α ∘ BraidSix.levelAt back (sixChoice c back α) n ∧
      ∀ q, (∀ k, h.strand k ≠ q) → α.1 l q = α.1 (c 0).castSucc q
  | 0, _, l, hl => by
    obtain rfl : l = (c 0).castSucc := Fin.ext (by simp [hl, h.index])
    exact ⟨funext fun q => rfl, fun q _ => rfl⟩
  | n + 1, hn, l, hl => by
    set x : Fin 4 := ⟨n, hn⟩ with hx
    obtain rfl : l = (c x).succ := Fin.ext (by simp [hl, h.index, hx]; omega)
    obtain ⟨ih, ih'⟩ := level_window α n (Nat.le_of_succ_le hn) (c x).castSucc
      (by simp [h.index, hx])
    have e := ((isStep_iff w N r (c x) _ _).2 (α.2.2 (c x))).eq_crossLevel_change
      (letter_lt w (c x))
    have key : ∀ top e (x : Fin 4), BraidSix.levelAt top e ((x : ℕ) + 1) =
        crossLevel (BraidSix.position x : ℕ) (BraidSix.choiceAt top e x)
          (BraidSix.levelAt top e x) := by
      decide +kernel
    have hxp := (BraidSix.position x).isLt
    rw [e.1, ← h.choiceAt_eq α x, h.letter x]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [crossLevel_comp_window (fun _ => rfl) (by omega), ih, comp_crossLevel]
      exact congrArg _ (key back _ x).symm
    · rw [← ih' q hq]
      refine crossLevel_apply_of_ne (fun e => hq ⟨BraidSix.position x, by omega⟩ (Fin.ext e.symm))
        (fun e => hq ⟨BraidSix.position x + 1, by omega⟩ (Fin.ext ?_)) _ _
      simp only [strand]
      omega

/-- The colours at the two positions of a crossing, above and below. -/
theorem level_position (α : LevelColouring w N r) (x : Fin 4) :
    α.1 (c x).castSucc (lo w (c x)) =
        h.roles α (BraidSix.levelAt back (sixChoice c back α) x (BraidSix.position x).castSucc) ∧
      α.1 (c x).castSucc (hi w (c x)) =
        h.roles α (BraidSix.levelAt back (sixChoice c back α) x (BraidSix.position x).succ) ∧
      α.1 (c x).succ (lo w (c x)) = h.roles α
        (BraidSix.levelAt back (sixChoice c back α) (x + 1 : ℕ) (BraidSix.position x).castSucc) ∧
      α.1 (c x).succ (hi w (c x)) = h.roles α
        (BraidSix.levelAt back (sixChoice c back α) (x + 1 : ℕ) (BraidSix.position x).succ) := by
  have hx := x.isLt
  obtain ⟨e₀, -⟩ := h.level_window α x hx.le (c x).castSucc (by simp [h.index])
  obtain ⟨e₁, -⟩ := h.level_window α (x + 1) hx (c x).succ (by simp [h.index]; omega)
  have hlo : lo w (c x) = h.strand (BraidSix.position x).castSucc :=
    Fin.ext (h.letter x)
  have hhi : hi w (c x) = h.strand (BraidSix.position x).succ :=
    Fin.ext ((congrArg (· + 1) (h.letter x)).trans (Nat.add_assoc _ _ _))
  rw [hlo, hhi]
  exact ⟨congrFun e₀ _, congrFun e₀ _, congrFun e₁ _, congrFun e₁ _⟩

/-- **The pieces of the frame have the colours of the tables.** -/
theorem pieceColour_inr (α : LevelColouring w N r) (x : Fin 4) (k : Fin 8) :
    pieceColour w N r α.1 (.inr (c x, k)) =
      (BraidSix.table back (sixChoice c back α) x k).image (h.roles α) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.level_position α x
  show ladderColour w N r α.1 (c x) k = _
  unfold ladderColour BraidSix.table BraidSix.ladderTable
  simp only [h.start, e₁, e₂, e₃, e₄]
  cases BraidSix.wideAt back x <;> fin_cases k <;> simp

/-- The colours at a thick edge of the frame differ. -/
theorem roles_ne (α : LevelColouring w N r) (x : Fin 4) (hx : BraidSix.wideAt back x = true) :
    h.roles α (BraidSix.levelAt back (sixChoice c back α) x (BraidSix.position x).castSucc) ≠
      h.roles α (BraidSix.levelAt back (sixChoice c back α) x (BraidSix.position x).succ) := by
  obtain ⟨e₁, e₂, -, -⟩ := h.level_position α x
  have := α.2.2 (c x)
  rw [if_pos (by rw [h.start, hx])] at this
  rw [← e₁, ← e₂]
  exact this.1

/-- The letters of the word in order. -/
theorem finRange_eq : List.finRange w.length =
    (List.finRange w.length).take p ++ (List.ofFn c ++ (List.finRange w.length).drop (p + 4)) := by
  have hle := h.le_length
  have e : List.ofFn c = ((List.finRange w.length).drop p).take 4 := by
    refine List.ext_getElem (by simp; omega) fun n h₁ h₂ => Fin.ext ?_
    rw [List.getElem_ofFn]
    simp [h.index]
  rw [e, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The thick edges in order: those before, the three of the frame, those after. -/
theorem filter_wide_eq : (List.finRange w.length).filter (wide w r) =
    ((List.finRange w.length).take p).filter (wide w r) ++
      (((List.finRange 4).filter fun x => BraidSix.wideAt back x).map c ++
        ((List.finRange w.length).drop (p + 4)).filter (wide w r)) := by
  conv_lhs => rw [h.finRange_eq]
  rw [List.filter_append, List.filter_append, List.ofFn_eq_map, List.filter_map]
  congr 3
  exact List.filter_congr fun x _ => h.start x

/-- Before and after the frame the two resolutions have the same thick edges. -/
theorem filter_outside :
    ((List.finRange w.length).take p).filter (wide w r') =
        ((List.finRange w.length).take p).filter (wide w r) ∧
      ((List.finRange w.length).drop (p + 4)).filter (wide w r') =
        ((List.finRange w.length).drop (p + 4)).filter (wide w r) := by
  constructor <;> refine List.filter_congr fun d hd => h.outside d fun x e => ?_ <;>
    subst e <;> have := x.isLt <;>
    obtain ⟨n, hn, hd⟩ := List.getElem_of_mem hd <;>
    simp [Fin.ext_iff, h.index] at hd <;> simp at hn <;> omega

omit h in
/-- The letters before the frame. -/
def before (w : List (Fin (m - 1) × Bool)) (r : (diagram w).State) (p : ℕ) :
    List (Fin w.length) :=
  ((List.finRange w.length).take p).filter (wide w r)

omit h in
/-- The letters after the frame. -/
def after (w : List (Fin (m - 1) × Bool)) (r : (diagram w).State) (p : ℕ) :
    List (Fin w.length) :=
  ((List.finRange w.length).drop (p + 4)).filter (wide w r)

/-- The two resolutions have the same letters before and after. -/
theorem before_after :
    before w r' p = before w r p ∧ after w r' p = after w r p :=
  h.filter_outside

/-- **The labelled word.** -/
theorem labelledWord_eq : labelledWord w r =
    (before w r p).map (fun d => ((w.get d).1.1, d)) ++
      (((BraidSix.labelled back).map fun x => (a + x.1, c x.2)) ++
        (after w r p).map fun d => ((w.get d).1.1, d)) := by
  rw [labelledWord, h.filter_wide_eq, List.map_append, List.map_append, List.map_map,
    BraidSix.labelled, List.map_map]
  congr 2
  exact List.map_congr_left fun x _ => Prod.ext (h.letter x) rfl

/-- **The word.** -/
theorem wideWord_eq : wideWord w r = (before w r p).map (fun d => (w.get d).1.1) ++
    (((BraidSix.labelled back).map fun x => a + x.1) ++
      (after w r p).map fun d => (w.get d).1.1) := by
  rw [← map_fst_labelledWord, h.labelledWord_eq]
  simp [Function.comp_def]

/-- **The choices.** -/
theorem choicesOf_eq (α : LevelColouring w N r) : choicesOf (wide w r) α.1 =
    (before w r p).map (fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) ++
      (List.ofFn (sixChoice c back α) ++
        (after w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) := by
  rw [choicesOf, h.filter_wide_eq, List.map_append, List.map_append, List.map_map]
  congr 2
  rw [show ((List.finRange 4).filter fun x => BraidSix.wideAt back x) =
    List.ofFn (fun k : Fin 3 => if back then k.succ else k.castSucc) by cases back <;> decide,
    List.map_ofFn]
  rfl

/-- The level above the frame follows from the top and the choices before it. -/
theorem bottomLevel_before (α : LevelColouring w N r) :
    bottomLevel ((before w r p).map fun d => (w.get d).1.1) (α.1 0)
      ((before w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) =
        α.1 (c 0).castSucc := by
  have e := bottomLevel_take (a := α.1) (letter_lt w)
    (fun d => (isStep_iff w N r d _ _).2 (α.2.2 d)) p (by have := h.le_length; omega)
  rw [before, e]
  exact congrArg α.1 (Fin.ext (by simp [h.index]))

omit h in
/-- Colourings of two resolutions that agree outside the frame. -/
def IsMatched (p : ℕ) (α : LevelColouring w N r) (β : LevelColouring w N r') : Prop :=
  ∀ l : Fin (w.length + 1), (l : ℕ) ≤ p ∨ p + 4 ≤ (l : ℕ) → α.1 l = β.1 l

/-- **Colourings agree outside if their tops and their choices outside do.** -/
theorem matched_iff (α : LevelColouring w N r) (β : LevelColouring w N r') :
    IsMatched p α β ↔ α.1 0 = β.1 0 ∧
      (before w r p).map (fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) =
        (before w r p).map (fun d => decide (β.1 d.succ ≠ β.1 d.castSucc)) ∧
      (after w r p).map (fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) =
        (after w r p).map (fun d => decide (β.1 d.succ ≠ β.1 d.castSucc)) := by
  have hle := h.le_length
  constructor
  · intro hm
    refine ⟨hm 0 (Or.inl (Nat.zero_le _)), List.map_congr_left fun d hd => ?_,
      List.map_congr_left fun d hd => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_filter.1 hd).1
      simp only [List.getElem_take, List.getElem_finRange]
      simp at hn
      rw [hm _ (Or.inl (by simp; omega)), hm _ (Or.inl (by simp; omega))]
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (List.mem_filter.1 hd).1
      simp only [List.getElem_drop, List.getElem_finRange]
      rw [hm _ (Or.inr (by simp; omega)), hm _ (Or.inr (by simp))]
  rintro ⟨h₀, hA, hB⟩
  have step : ∀ d : Fin w.length, ((d : ℕ) < p ∨ p + 4 ≤ (d : ℕ)) →
      decide (α.1 d.succ ≠ α.1 d.castSucc) = decide (β.1 d.succ ≠ β.1 d.castSucc) := by
    intro d hd
    have hc : ∀ x, c x ≠ d := fun x e => by
      have := x.isLt
      rw [← e, h.index] at hd
      omega
    cases hw : wide w r d
    · have hw' : wide w r' d = false := by rw [h.outside d hc, hw]
      have e₁ := α.2.2 d
      have e₂ := β.2.2 d
      rw [if_neg (by simp [hw])] at e₁
      rw [if_neg (by simp [hw'])] at e₂
      simp [e₁, e₂]
    · rcases hd with hd | hd
      · refine List.map_inj_left.1 hA d (List.mem_filter.2 ⟨?_, hw⟩)
        exact List.mem_iff_getElem.2 ⟨d, by simp; omega, by simp⟩
      · refine List.map_inj_left.1 hB d (List.mem_filter.2 ⟨?_, hw⟩)
        exact List.mem_iff_getElem.2 ⟨d - (p + 4), by simp; omega, by simp [Fin.ext_iff]; omega⟩
  have ea := fun d => ((isStep_iff w N r d _ _).2 (α.2.2 d)).eq_crossLevel_change (letter_lt w d)
  have eb := fun d => ((isStep_iff w N r' d _ _).2 (β.2.2 d)).eq_crossLevel_change (letter_lt w d)
  have up : ∀ n (hn : n ≤ w.length), n ≤ p →
      α.1 ⟨n, Nat.lt_succ_of_le hn⟩ = β.1 ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero => exact fun _ _ => h₀
    | succ n ih =>
      intro hn hnp
      have e₁ := (ea ⟨n, hn⟩).1
      have e₂ := (eb ⟨n, hn⟩).1
      rw [step ⟨n, hn⟩ (Or.inl hnp), show (⟨n, hn⟩ : Fin w.length).castSucc =
        ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ from rfl,
        ih (Nat.le_of_succ_le hn) (Nat.le_of_succ_le hnp)] at e₁
      exact e₁.trans e₂.symm
  have down : ∀ j n (hn : n ≤ w.length), n + j = w.length → p + 4 ≤ n →
      α.1 ⟨n, Nat.lt_succ_of_le hn⟩ = β.1 ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro j
    induction j with
    | zero =>
      intro n hn hj _
      obtain rfl : n = w.length := hj
      exact α.2.1.trans (h₀.trans β.2.1.symm)
    | succ j ih =>
      intro n hn hj hnp
      have hlt : n < w.length := by omega
      have e₁ := (ea ⟨n, hlt⟩).1
      have e₂ := (eb ⟨n, hlt⟩).1
      rw [step ⟨n, hlt⟩ (Or.inr hnp), show (⟨n, hlt⟩ : Fin w.length).succ =
        ⟨n + 1, Nat.succ_lt_succ hlt⟩ from rfl, ih (n + 1) hlt (by omega) (by omega)] at e₁
      exact Function.LeftInverse.injective (crossLevel_crossLevel _ _) (e₁.symm.trans e₂)
  intro l hl
  rcases hl with hl | hl
  · exact up l (Nat.le_of_lt_succ l.isLt) hl
  · exact down (w.length - l) l (Nat.le_of_lt_succ l.isLt)
      (by have := l.isLt; omega) hl

/-- Colourings that agree outside have the same roles. -/
theorem IsMatched.roles_eq {α : LevelColouring w N r} {β : LevelColouring w N r'}
    (hm : IsMatched p α β) : h.symm.roles β = h.roles α := by
  funext q
  exact (congrFun (hm (c 0).castSucc (Or.inl (by simp [h.index]))) _).symm

/-- Colourings that agree outside have the same levels below the frame, in roles. -/
theorem IsMatched.levelAt_eq {α : LevelColouring w N r} {β : LevelColouring w N r'}
    (hm : IsMatched p α β) : h.roles α ∘ BraidSix.levelAt back (sixChoice c back α) 4 =
      h.roles α ∘ BraidSix.levelAt (!back) (sixChoice c (!back) β) 4 := by
  have hl : p + 4 < w.length + 1 := Nat.lt_succ_of_le h.le_length
  rw [← (h.level_window α 4 le_rfl ⟨p + 4, hl⟩ rfl).1,
    hm ⟨p + 4, hl⟩ (Or.inr le_rfl), ← hm.roles_eq h]
  exact (h.symm.level_window β 4 le_rfl ⟨p + 4, hl⟩ rfl).1

end IsSixFrame

end BraidDrawing

end GlFoam
