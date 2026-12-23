/-
Circles of one and two colours in the coloured resolutions of a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BichromeParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvents
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Circles of colours at the levels

The strands of one colour of a coloured closed web of a word make as many circles as the
permutation of the choices has cycles through the positions of that colour.  The circles of two
colours have the parity of those of either and of the thick edges with both.  Both numbers depend
on the word and the choices alone.

* `GlFoam.Vinyl.strandPerm`, `GlFoam.Vinyl.strandCircles`, `GlFoam.Vinyl.pairLetters`.
* `GlFoam.BraidDrawing.circlesOf_colour`: the circles of one colour.
* `GlFoam.BraidDrawing.card_double`: the segments with two colours.
* `GlFoam.BraidDrawing.even_circlesOf_bichrome`: the parity of the circles of two colours.
-/

namespace GlFoam

open Equiv

namespace Vinyl

variable {k : ℕ} {C : Type*}

/-- The position at the top of the strand that a choice brings to a position at the bottom. -/
noncomputable def strandPerm (w : List ℕ) (bs : List Bool) : Perm (Fin k) :=
  Equiv.ofBijective (bottomLevel w id bs) <| Finite.injective_iff_bijective.1 <| by
    induction w generalizing bs with
    | nil => exact Function.injective_id
    | cons a w ih =>
      rw [bottomLevel, ← Function.comp_id (crossLevel a _ _), comp_bottomLevel]
      refine Function.Injective.comp ?_ (ih bs.tail)
      unfold crossLevel
      split_ifs <;> simp [Function.injective_id, Equiv.injective]

/-- The strand permutation carries the top values to the bottom level. -/
theorem comp_strandPerm (w : List ℕ) (y : Fin k → C) (bs : List Bool) :
    y ∘ strandPerm w bs = bottomLevel w y bs :=
  (comp_bottomLevel y w id bs).symm

open Classical in
/-- The number of circles of the strands of colour `i` in the closed web of a choice. -/
noncomputable def strandCircles (i : C) (w : List ℕ) (y : Fin k → C) (bs : List Bool) : ℕ :=
  ((Finset.univ.filter fun p => y p = i).image
    (Quotient.mk (Perm.SameCycle.setoid (strandPerm w bs)))).card

variable [DecidableEq C]

/-- The number of letters at which the colours are `i` and `j`. -/
def pairLetters (i j : C) : List ℕ → (Fin k → C) → List Bool → ℕ
  | [], _, _ => 0
  | a :: w, y, bs => (if IsPositiveAt i j a y ∨ IsPositiveAt j i a y then 1 else 0) +
      pairLetters i j w (crossLevel a (bs.headD false) y) bs.tail

/-- The letters with two colours, counted at the levels. -/
theorem pairLetters_choicesOf (i j : C) : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool),
    (∀ c, pos c + 1 < k) → ∀ a : Fin (n + 1) → Fin k → C,
    (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) →
    pairLetters i j (presentLetters pos wd) (a 0) (choicesOf wd a) =
      (Finset.univ.filter fun c => wd c = true ∧
        (IsPositiveAt i j (pos c) (a c.castSucc) ∨ IsPositiveAt j i (pos c) (a c.castSucc))).card
  | 0, _, _, _, _, _ => by simp [presentLetters, pairLetters]
  | n + 1, pos, wd, hp, a, ha => by
    have ih := pairLetters_choicesOf i j (fun c => pos c.succ) (fun c => wd c.succ)
      (fun c => hp c.succ) (fun l => a l.succ) fun c => ha c.succ
    have h0 := ha 0
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, presentLetters_succ,
      choicesOf_succ, Fin.castSucc_zero]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    simp only [Fin.succ_zero_eq_one] at ih
    cases hw : wd 0
    · simp [IsStep, hw] at h0
      simp only [Bool.false_eq_true, if_false, false_and, zero_add, ← h0]
      exact ih
    · simp only [if_true, true_and, pairLetters, List.headD_cons, List.tail_cons]
      rw [← h0.eq_crossLevel (hp 0) hw]
      exact congrArg _ ih

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r : (diagram w).State}

/-- Along a closed sequence of colours the strands start at given positions of the first level. -/
theorem exists_origins (a : LevelColouring w N r) :
    ∃ σ : Fin (w.length + 1) → Fin m → Fin m, σ 0 = id ∧
      σ (Fin.last w.length) = strandPerm (wideWord w r) (choicesOf (wide w r) a.1) ∧
      ∀ c : Fin w.length,
        a.1 c.succ = a.1 c.castSucc ∧ σ c.succ = σ c.castSucc ∨
        wide w r c = true ∧ a.1 c.succ = a.1 c.castSucc ∘ Equiv.swap (lo w c) (hi w c) ∧
          σ c.succ = σ c.castSucc ∘ Equiv.swap (lo w c) (hi w c) := by
  obtain ⟨h₁, -⟩ := (toChoice w N r a).2
  have hne : ∀ (v : List ℕ) (y : Fin m → Fin m) (bs : List Bool), Function.Injective y →
      ¬ HasEqualLetter v y bs := by
    intro v
    induction v with
    | nil => exact fun _ _ _ => id
    | cons b v ih =>
      intro y bs hy
      refine not_or.2 ⟨fun ⟨h, e⟩ => by simpa [Fin.ext_iff] using hy e, ih _ _ ?_⟩
      unfold crossLevel
      split_ifs <;> first | exact hy | exact hy.comp (Equiv.injective _)
  obtain ⟨σ, σ0, hσ, hch⟩ := exists_levels (fun c => (w.get c).1.1) (wide w r) (letter_lt w) id
    (choicesOf (wide w r) a.1) h₁ (hne _ _ _ Function.injective_id)
  refine ⟨σ, σ0, ?_, fun c => ?_⟩
  · have hb := (bottomLevel_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w) σ hσ).1
    rw [σ0, hch] at hb
    exact hb.symm
  · have hs := hσ c
    have ha := a.2.2 c
    unfold IsStep at hs
    cases hw : wide w r c
    · simp only [hw, Bool.false_eq_true, if_false] at hs ha
      exact Or.inl ⟨ha, hs⟩
    · simp only [hw, if_true] at hs ha
      have hc : decide (σ c.succ ≠ σ c.castSucc) = decide (a.1 c.succ ≠ a.1 c.castSucc) :=
        List.map_inj_left.1 hch c (List.mem_filter.2 ⟨List.mem_finRange c, hw⟩)
      have hlo : (⟨(w.get c).1.1, by have := letter_lt w c; omega⟩ : Fin m) = lo w c := rfl
      have hhi : (⟨(w.get c).1.1 + 1, letter_lt w c⟩ : Fin m) = hi w c := rfl
      simp only [crossLevel, dif_pos (letter_lt w c), Bool.false_eq_true, if_false, if_true, hlo,
        hhi, forall_prop_of_true (letter_lt w c)] at hs
      by_cases hkeep : a.1 c.succ = a.1 c.castSucc
      · refine Or.inl ⟨hkeep, ?_⟩
        by_contra h
        simp [hkeep, h] at hc
      · refine Or.inr ⟨rfl, ha.2.resolve_left hkeep, hs.2.resolve_left fun h => ?_⟩
        simp [hkeep, h] at hc

/-- **The circles of one colour.** -/
theorem circlesOf_colour (a : LevelColouring w N r) (i : Fin N) :
    ((diagram w).resolution r).circlesOf
        (Finset.univ.filter fun e => i ∈ (levelColouringEquiv w N r a).1 e) =
      strandCircles i (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) := by
  classical
  obtain ⟨σ, σ0, σlast, hσ⟩ := exists_origins a
  set π := strandPerm (k := m) (wideWord w r) (choicesOf (wide w r) a.1)
  set Γ := (diagram w).resolution r
  set S := Finset.univ.filter fun e => i ∈ (levelColouringEquiv w N r a).1 e
  have hπ : ∀ q, a.1 0 (π q) = a.1 0 q := fun q => by
    refine congrFun ((comp_strandPerm _ _ _).trans ?_) q
    exact (toChoice w N r a).2.2.1
  have hoff : ∀ (c : Fin w.length) p, p ≠ lo w c → p ≠ hi w c →
      σ c.succ p = σ c.castSucc p := fun c p hl hh => by
    rcases hσ c with ⟨-, h⟩ | ⟨-, -, h⟩ <;> simp [h, Equiv.swap_apply_of_ne_of_ne hl hh]
  -- the pieces with the colour and their ends
  let f := pieceColour w N r a.1
  have hf : IsPieceColouring (r := r) f := isPieceColouring_pieceColour a.2
  let tp : S → Pt w := fun e => tailPt w ((diagram w).pieceAt r e.1)
  let hp : S → Pt w := fun e => headPt w ((diagram w).pieceAt r e.1)
  have hcol : ∀ e : S, i ∈ f ((diagram w).pieceAt r e.1) := fun e => (Finset.mem_filter.1 e.2).2
  have hedge : ∀ x, i ∈ f x → ∃ e : S, (diagram w).pieceAt r e.1 = x := fun x hx => by
    obtain ⟨l, rfl⟩ := exists_pieceAt (thickness_ne_zero_of_mem hf.card hx)
    exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩, rfl⟩
  have hmeet : ∀ (e : S) (p : ℝ × ℝ), (Γ.tail e.1 = p ∨ Γ.head e.1 = p) →
      ∃ P, p = ptPos w P ∧ (tp e = P ∨ hp e = P) := by
    rintro e p (h | h)
    · exact ⟨tp e, h.symm.trans (pieceTail_eq w _), Or.inl rfl⟩
    · exact ⟨hp e, h.symm.trans (pieceHead_eq w _), Or.inr rfl⟩
  let R : S → S → Prop := fun e e' =>
    ∃ p, (Γ.tail e.1 = p ∨ Γ.head e.1 = p) ∧ (Γ.tail e'.1 = p ∨ Γ.head e'.1 = p)
  have hsucc : ∀ e : S, ∃ e' : S, tp e' = hp e ∧ Quot.mk R e = Quot.mk R e' := fun e => by
    obtain ⟨x, hx, hxi⟩ := (hf.flow (hp e) i).1 ⟨_, rfl, hcol e⟩
    obtain ⟨e', rfl⟩ := hedge x hxi
    refine ⟨e', hx, Quot.sound ⟨ptPos w (hp e), Or.inr (pieceHead_eq w _), Or.inl ?_⟩⟩
    exact (pieceTail_eq w _).trans (congrArg _ hx)
  -- the position at the top of the strand at a point
  let Q : Pt w → Fin m := Sum.elim (fun e => σ (levelIndex w e.1) e.2) fun x =>
    σ x.1.castSucc (if wide w r x.1 then (if a.1 x.1.castSucc (lo w x.1) = i then lo w x.1
      else hi w x.1) else if x.2 = 1 ∨ x.2 = 2 then lo w x.1 else hi w x.1)
  let height : Pt w → ℕ := Sum.elim (fun e => 6 * e.1.1) fun x => 12 * x.1.1 + ![2, 1, 4, 3] x.2
  let top : Fin (turn w) := ⟨0, by simp [turn]⟩
  have hQ : ∀ e : S,
      height (tp e) < height (hp e) ∧ Q (hp e) = Q (tp e) ∨
      ∃ p, hp e = .inl (top, p) ∧ Q (tp e) = π p ∧ a.1 0 p = i := by
    intro e
    have hi' := hcol e
    have hne := thickness_ne_zero_of_mem hf.card hi'
    simp only [tp, hp]
    generalize (diagram w).pieceAt r e.1 = x at hi' hne
    rcases x with g | ⟨c, k⟩
    · obtain ⟨j, p, rfl⟩ := exists_seg w g
      have hpl := (thickness_seg w r _).1 hne
      have hps := shift_of_isPlain w hpl
      rw [show f _ = _ from pieceColour_tail (tailPt_seg w j p) hne, Finset.mem_singleton] at hi'
      rw [tailPt_seg, headPt_seg, succ, hps]
      have hjt : j.1 < 2 * w.length + 5 := j.isLt
      by_cases hend : j.1 = 2 * w.length + 4
      · refine Or.inr ⟨p, ?_, ?_, ?_⟩
        · exact congrArg (fun j => Sum.inl (j, p)) (Fin.ext (next_last w hend))
        · rw [show Q (.inl (j, p)) = σ (levelIndex w j) p from rfl,
            show levelIndex w j = Fin.last _ from Fin.ext (by simp [levelIndex]; omega), σlast]
        · rw [hi', pointColour,
            show levelIndex w j = Fin.last _ from Fin.ext (by simp [levelIndex]; omega), a.2.1]
      · have hn := next_val w (j := j) (by omega)
        refine Or.inl ⟨?_, ?_⟩
        · simp only [height, Sum.elim_inl, hn]
          omega
        show σ (levelIndex w (next w j)) p = σ (levelIndex w j) p
        by_cases hj : ∃ c, j = row w c
        · obtain ⟨c, rfl⟩ := hj
          rw [next_row, levelIndex_row, levelIndex_rowBelow]
          have hnot := mt (not_isPlain_seg_iff w (row w c) p).2 (not_not.2 hpl)
          exact hoff c p (fun h => hnot ⟨c, rfl, .inl h⟩) fun h => hnot ⟨c, rfl, .inr h⟩
        · refine congrFun (congrArg σ (Fin.ext ?_)) p
          simp only [levelIndex, hn]
          rcases Nat.lt_or_ge j.1 (2 * w.length) with h | h
          · have : j.1 % 2 = 1 := by
              by_contra h2
              exact hj ⟨⟨j.1 / 2, by omega⟩, Fin.ext (by simp only [row]; omega)⟩
            omega
          · omega
    · change Fin w.length at c
      replace hi' : i ∈ ladderColour w N r a.1 c k := hi'
      unfold ladderColour at hi'
      refine Or.inl ⟨?_, ?_⟩
      · cases hw : wide w r c <;> simp only [hw, Bool.false_eq_true, if_false, if_true] at hi' <;>
          fin_cases k <;>
          simp [tailPt, headPt, ladderPt, ladderSource, ladderTarget, height, row, rowBelow]
            at hi' ⊢ <;> omega
      · rcases hσ c with ⟨ea, es⟩ | ⟨hw, ea, es⟩
        · cases hw : wide w r c <;>
            simp only [hw, Bool.false_eq_true, if_false, if_true] at hi' <;>
            fin_cases k <;>
            simp [tailPt, headPt, ladderPt, ladderSource, ladderTarget, Q, levelIndex_row,
              levelIndex_rowBelow, hw, ea, es] at hi' ⊢
          all_goals
            have hd := (a.2.2 c)
            rw [if_pos hw] at hd
            simp [hi', hd.1]
        · have hd := (a.2.2 c)
          rw [if_pos hw] at hd
          simp only [hw, if_true] at hi'
          fin_cases k <;>
            simp [tailPt, headPt, ladderPt, ladderSource, ladderTarget, Q, levelIndex_row,
              levelIndex_rowBelow, hw, ea, es] at hi' ⊢ <;>
            simp [hi', hd.1]
  -- the piece that starts at a position of the colour at the top
  have hstart : ∀ q, a.1 0 q = i → ∃ e : S, tp e = .inl (top, q) := by
    intro q hq
    obtain ⟨x, ⟨hx, hn⟩, -⟩ := existsUnique_tail w r (top, q)
    have hxi : i ∈ f x := by
      rw [show f x = _ from pieceColour_tail hx hn, Finset.mem_singleton, pointColour,
        show levelIndex w top = 0 from Fin.ext (by simp [levelIndex, top])]
      exact hq.symm
    obtain ⟨e, rfl⟩ := hedge x hxi
    exact ⟨e, hx⟩
  choose start hstart using hstart
  have huniq : ∀ (e : S) q (hq : a.1 0 q = i), tp e = .inl (top, q) → e = start q hq := by
    intro e q hq he
    exact Subtype.ext ((diagram w).pieceAt_injective r ((existsUnique_tail w r (top, q)).unique
      ⟨he, thickness_ne_zero_of_mem hf.card (hcol e)⟩
      ⟨hstart q hq, thickness_ne_zero_of_mem hf.card (hcol _)⟩))
  have hdown : ∀ e : S, ∃ hq : a.1 0 (π.symm (Q (tp e))) = i,
      Quot.mk R e = Quot.mk R (start _ hq) := by
    suffices key : ∀ d (e : S), 12 * w.length + 30 - height (tp e) ≤ d →
        ∃ hq : a.1 0 (π.symm (Q (tp e))) = i, Quot.mk R e = Quot.mk R (start _ hq) from
      fun e => key _ e le_rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro e hd
      obtain ⟨e', he', hee⟩ := hsucc e
      rcases hQ e with ⟨hlt, hQe⟩ | ⟨p, hpe, hQe, hpi⟩
      · have hbound : ∀ P, height P < 12 * w.length + 30 := by
          rintro (⟨j, q⟩ | ⟨c, t⟩) <;> simp only [height, Sum.elim_inl, Sum.elim_inr]
          · have : j.1 < 2 * w.length + 5 := j.isLt
            omega
          · have := c.isLt
            fin_cases t <;> simp <;> omega
        have := hbound (hp e)
        obtain ⟨hq, h⟩ := ih (12 * w.length + 30 - height (tp e')) (by rw [he']; omega) e' le_rfl
        simp only [he', hQe] at hq h
        exact ⟨hq, hee.trans h⟩
      · have hsym : π.symm (Q (tp e)) = p := by rw [hQe, Equiv.symm_apply_apply]
        refine ⟨by rw [hsym]; exact hpi, ?_⟩
        simp only [hsym]
        rw [← huniq e' p hpi (he'.trans hpe)]
        exact hee
  let cls : Fin m → Quotient (Perm.SameCycle.setoid π) := Quotient.mk _
  have hcls : ∀ e : S, cls (Q (hp e)) = cls (Q (tp e)) := fun e => by
    rcases hQ e with ⟨-, h⟩ | ⟨p, hpe, h, -⟩
    · rw [h]
    · rw [hpe, h, show Q (.inl (top, p)) = σ (levelIndex w top) p from rfl,
        show levelIndex w top = 0 from Fin.ext (by simp [levelIndex, top]), σ0]
      exact Quotient.sound (Perm.sameCycle_apply_right.2 (.refl _ _))
  have hsym : ∀ q, cls (π.symm q) = cls q := fun q => by
    refine Quotient.sound ?_
    show π.SameCycle _ _
    simpa using (Perm.sameCycle_apply_right (f := π) (x := π.symm q) (y := π.symm q)).2 (.refl _ _)
  let T := (Finset.univ.filter fun q => a.1 0 q = i).image cls
  let φ : Quot R → T := Quot.lift
    (fun e => ⟨cls (Q (tp e)), Finset.mem_image.2 ⟨π.symm (Q (tp e)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdown e).1⟩, hsym _⟩⟩)
    fun e e' ⟨p, he, he'⟩ => by
      obtain ⟨P, rfl, hP⟩ := hmeet e p he
      obtain ⟨P', hPP, hP'⟩ := hmeet e' _ he'
      obtain rfl := ptPos_injective w hPP
      refine Subtype.ext ?_
      show cls (Q (tp e)) = cls (Q (tp e'))
      rcases hP with h | h <;> rcases hP' with h' | h'
      all_goals try rw [← hcls e]
      all_goals try rw [← hcls e']
      all_goals simp only [h, h', hcls]
  have hQstart : ∀ q (hq : a.1 0 q = i), Q (tp (start q hq)) = q := fun q hq => by
    rw [hstart, show Q (.inl (top, q)) = σ (levelIndex w top) q from rfl,
      show levelIndex w top = 0 from Fin.ext (by simp [levelIndex, top]), σ0]
    rfl
  have hinv : ∀ q q', π.SameCycle q q' → (a.1 0 q = i ↔ a.1 0 q' = i) ∧
      ∀ hq hq', Quot.mk R (start q hq) = Quot.mk R (start q' hq') := by
    intro q q' h
    refine Perm.SameCycle.rel_of_forall_rel_apply (r := fun q q' => (a.1 0 q = i ↔ a.1 0 q' = i) ∧
      ∀ hq hq', Quot.mk R (start q hq) = Quot.mk R (start q' hq'))
      ⟨fun q => ⟨Iff.rfl, fun _ _ => rfl⟩, fun h => ⟨h.1.symm, fun hq hq' => (h.2 hq' hq).symm⟩,
        fun h h' => ⟨h.1.trans h'.1, fun hq hq' =>
          (h.2 hq (h.1.1 hq)).trans (h'.2 (h.1.1 hq) hq')⟩⟩
      (fun q => ⟨by rw [hπ], fun hq hq' => ?_⟩) h
    obtain ⟨hq'', hd⟩ := hdown (start (π q) hq')
    simp only [hQstart, Equiv.symm_apply_apply] at hq'' hd
    exact hd.symm
  have hφ : Function.Bijective φ := by
    constructor
    · intro x x' h
      induction x using Quot.inductionOn with | _ e => ?_
      induction x' using Quot.inductionOn with | _ e' => ?_
      have hc : cls (Q (tp e)) = cls (Q (tp e')) := congrArg Subtype.val h
      rw [← hsym, ← hsym (Q (tp e'))] at hc
      rw [(hdown e).2, (hdown e').2]
      exact (hinv _ _ (Quotient.exact hc)).2 _ _
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨Quot.mk R (start q (Finset.mem_filter.1 hq).2),
        Subtype.ext (congrArg cls (hQstart _ _))⟩
  refine (Nat.card_eq_of_bijective φ hφ).trans ?_
  rw [Nat.card_eq_finsetCard]
  unfold strandCircles
  congr!

/-- A piece with two colours is the thick edge of a letter. -/
theorem eq_thick_of_mem {a : Fin (w.length + 1) → Fin m → Fin N} {x : (diagram w).Piece}
    {i j : Fin N} (hij : i ≠ j) (hi' : i ∈ pieceColour w N r a x)
    (hj : j ∈ pieceColour w N r a x) :
    ∃ c, x = .inr (c, 2) ∧ wide w r c = true ∧
      (IsPositiveAt i j (w.get c).1.1 (a c.castSucc) ∨
        IsPositiveAt j i (w.get c).1.1 (a c.castSucc)) := by
  rcases x with e | ⟨c, k⟩
  · simp only [pieceColour, Sum.elim_inl] at hi' hj
    split_ifs at hi' hj <;> simp_all
  change Fin w.length at c
  replace hi' : i ∈ ladderColour w N r a c k := hi'
  replace hj : j ∈ ladderColour w N r a c k := hj
  unfold ladderColour at hi' hj
  by_cases h : wide w r c = true
  swap
  · rw [if_neg h] at hi' hj
    fin_cases k <;> simp_all
  rw [if_pos h] at hi' hj
  by_cases hk : k = 2
  · subst hk
    refine ⟨c, rfl, h, ?_⟩
    simp at hi' hj
    rcases hi' with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first
        | exact absurd rfl hij
        | exact Or.inl ⟨letter_lt w c, rfl, rfl⟩
        | exact Or.inr ⟨letter_lt w c, rfl, rfl⟩
  · fin_cases k <;> simp_all

/-- The segments with two colours. -/
theorem card_double (a : LevelColouring w N r) {i j : Fin N} (hij : i ≠ j) :
    (Finset.univ.filter fun e => i ∈ (levelColouringEquiv w N r a).1 e ∧
        j ∈ (levelColouringEquiv w N r a).1 e).card =
      pairLetters i j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) := by
  classical
  rw [wideWord, pairLetters_choicesOf i j _ _ (letter_lt w) _ fun c =>
    (isStep_iff w N r c _ _).2 (a.2.2 c)]
  refine Finset.card_bij (fun e he =>
    (eq_thick_of_mem hij (Finset.mem_filter.1 he).2.1 (Finset.mem_filter.1 he).2.2).choose)
    (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (eq_thick_of_mem hij (Finset.mem_filter.1 he).2.1
        (Finset.mem_filter.1 he).2.2).choose_spec.2⟩)
    (fun e he e' he' h => (diagram w).pieceAt_injective r ?_) fun c hc => ?_
  · rw [(eq_thick_of_mem hij (Finset.mem_filter.1 he).2.1
        (Finset.mem_filter.1 he).2.2).choose_spec.1,
      (eq_thick_of_mem hij (Finset.mem_filter.1 he').2.1
        (Finset.mem_filter.1 he').2.2).choose_spec.1, h]
  · obtain ⟨hw, hc⟩ := (Finset.mem_filter.1 hc).2
    have hcol : i ∈ pieceColour w N r a.1 (.inr (c, 2)) ∧
        j ∈ pieceColour w N r a.1 (.inr (c, 2)) := by
      rcases hc with ⟨_, h₁, h₂⟩ | ⟨_, h₁, h₂⟩ <;>
        simp [pieceColour, ladderColour, hw, ← h₁, ← h₂, lo, hi]
    obtain ⟨e, he⟩ := exists_pieceAt (thickness_ne_zero_of_mem
      (isPieceColouring_pieceColour a.2).card hcol.1)
    have hme : i ∈ pieceColour w N r a.1 ((diagram w).pieceAt r e) ∧
        j ∈ pieceColour w N r a.1 ((diagram w).pieceAt r e) := by rwa [he]
    refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hme⟩, ?_⟩
    have hs := (eq_thick_of_mem hij hme.1 hme.2).choose_spec.1
    have := Sum.inr_injective (hs.symm.trans he)
    exact congrArg Prod.fst this

/-- **The circles of two colours.** -/
theorem even_circlesOf_bichrome (a : LevelColouring w N r) {i j : Fin N} (hij : i ≠ j) :
    Even (strandCircles i (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) +
      strandCircles j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) +
      ((diagram w).resolution r).circlesOf (Finset.univ.filter fun e =>
        ¬ (i ∈ (levelColouringEquiv w N r a).1 e ↔ j ∈ (levelColouringEquiv w N r a).1 e)) +
      pairLetters i j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1)) := by
  rw [← circlesOf_colour, ← circlesOf_colour, ← card_double a hij]
  have hc : ((diagram w).resolution r).IsColouring (levelColouringEquiv w N r a).1 :=
    (isPieceColouring_pieceColour a.2).isColouring
  refine hc.even_circlesOf_add i j fun d d' h₁ h₂ h₃ h₄ he => ?_
  obtain ⟨c, hc, -⟩ := eq_thick_of_mem hij h₁ h₂
  obtain ⟨c', hc', -⟩ := eq_thick_of_mem hij h₃ h₄
  have he' : headPt w ((diagram w).pieceAt r d) = tailPt w ((diagram w).pieceAt r d') :=
    ptPos_injective w ((pieceHead_eq w _).symm.trans (he.trans (pieceTail_eq w _)))
  rw [hc, hc'] at he'
  simp [headPt, tailPt, ladderPt, ladderSource, ladderTarget] at he'
  have h30 : (3 : Fin 4) = 0 := congrArg Prod.snd he'
  simp at h30

end BraidDrawing

end GlFoam
