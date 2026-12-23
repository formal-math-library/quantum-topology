/-
Colourings of the resolutions of a drawn braid closure as choices along a word.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebColourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylLevels

/-!
# Colourings as choices at the thick edges

The word of the thick edges of a resolution of a drawn closure and, for colours at the levels,
the choices at its letters: to cross where the colours change.  The colourings are exactly the
closed choices with two different values at every letter.

## Main results

* `GlFoam.BraidDrawing.wideWord`: the word of the thick edges.
* `GlFoam.BraidDrawing.toChoice`: the choices of colours at the levels.
* `GlFoam.BraidDrawing.toChoice_bijective`: they are all the closed choices without equal letters.
-/

namespace GlFoam

namespace Vinyl

variable {k n : ℕ} {K : Type*} [DecidableEq K] (pos : Fin n → ℕ) (wd : Fin n → Bool)

/-- The letters that are present, in order. -/
def presentLetters : List ℕ := ((List.finRange n).filter wd).map pos

/-- The step from a level to the next: nothing changes at an absent letter; at a present one the
two values differ and are kept or exchanged. -/
def IsStep (c : Fin n) (y y' : Fin k → K) : Prop :=
  if wd c then (∀ h : pos c + 1 < k, y ⟨pos c, by omega⟩ ≠ y ⟨pos c + 1, h⟩) ∧
    (y' = crossLevel (pos c) false y ∨ y' = crossLevel (pos c) true y)
  else y' = y

/-- The choices of a sequence of levels at the present letters. -/
def choicesOf (a : Fin (n + 1) → Fin k → K) : List Bool :=
  ((List.finRange n).filter wd).map fun c => decide (a c.succ ≠ a c.castSucc)

/-- The filtered list of positions starts with the first one if it is kept. -/
theorem filter_finRange_succ {n : ℕ} (wd : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).filter wd =
      if wd 0 then 0 :: ((List.finRange n).filter fun c => wd c.succ).map Fin.succ
      else ((List.finRange n).filter fun c => wd c.succ).map Fin.succ := by
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  rfl

/-- The present letters start with the first one if it is present. -/
theorem presentLetters_succ {n : ℕ} (pos : Fin (n + 1) → ℕ) (wd : Fin (n + 1) → Bool) :
    presentLetters pos wd =
      if wd 0 then pos 0 :: presentLetters (fun c => pos c.succ) fun c => wd c.succ
      else presentLetters (fun c => pos c.succ) fun c => wd c.succ := by
  rw [presentLetters, filter_finRange_succ]
  split_ifs <;> simp [presentLetters, Function.comp_def]

/-- The choices start with that at the first letter if it is present. -/
theorem choicesOf_succ {n : ℕ} (wd : Fin (n + 1) → Bool) (a : Fin (n + 2) → Fin k → K) :
    choicesOf wd a =
      if wd 0 then
        decide (a 1 ≠ a 0) ::
          choicesOf (fun c => wd c.succ) fun l => a l.succ
      else choicesOf (fun c => wd c.succ) fun l => a l.succ := by
  rw [choicesOf, filter_finRange_succ]
  split_ifs with h
  · simp only [List.map_cons, List.map_map]
    rfl
  · simp only [List.map_map]
    rfl

/-- The next level is the choice applied to the level. -/
theorem IsStep.eq_crossLevel {n : ℕ} {pos : Fin n → ℕ} {wd : Fin n → Bool} {c : Fin n}
    (hp : pos c + 1 < k) (hc : wd c = true) {y y' : Fin k → K} (h : IsStep pos wd c y y')
    : y' = crossLevel (pos c) (decide (y' ≠ y)) y := by
  rw [IsStep, if_pos hc] at h
  have hf : crossLevel (pos c) false y = y := by simp [crossLevel, hp]
  rcases h.2 with rfl | rfl
  · simp [hf]
  · have : crossLevel (pos c) true y ≠ y := fun e =>
      h.1 hp ((crossLevel_eq_iff_of_lt hp y).1 (e.trans hf.symm))
    simp [this]

/-- The levels follow the choices, none of which meets equal values. -/
theorem bottomLevel_choicesOf : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool),
    (∀ c, pos c + 1 < k) → ∀ a : Fin (n + 1) → Fin k → K,
    (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) →
    bottomLevel (presentLetters pos wd) (a 0) (choicesOf wd a) = a (Fin.last n) ∧
      ¬ HasEqualLetter (presentLetters pos wd) (a 0) (choicesOf wd a)
  | 0, _, _, _, _, _ => ⟨rfl, id⟩
  | n + 1, pos, wd, hp, a, ha => by
    obtain ⟨ih, ih'⟩ := bottomLevel_choicesOf (fun c => pos c.succ) (fun c => wd c.succ)
      (fun c => hp c.succ) (fun l => a l.succ) fun c => ha c.succ
    rw [presentLetters_succ, choicesOf_succ]
    cases hw : wd 0
    · simp only [Bool.false_eq_true, if_false]
      have h0 := ha 0
      simp [IsStep, hw] at h0
      simp only [Fin.succ_zero_eq_one, h0] at ih ih'
      exact ⟨ih.trans (congrArg a (Fin.succ_last n)), ih'⟩
    · simp only [if_true, bottomLevel, List.headD_cons, List.tail_cons]
      have h0 := ha 0
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
      have e := h0.eq_crossLevel (hp 0) hw
      simp only [Fin.succ_zero_eq_one] at ih ih'
      refine ⟨by rw [← e]; exact ih.trans (congrArg a (Fin.succ_last n)), ?_⟩
      rintro (⟨h, he⟩ | h)
      · rw [IsStep, if_pos hw] at h0
        exact h0.1 h he
      · exact ih' (by rw [e]; exact h)

/-- The choices and the first level determine all levels. -/
theorem eq_of_choicesOf : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool),
    (∀ c, pos c + 1 < k) → ∀ a b : Fin (n + 1) → Fin k → K,
    (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) →
    (∀ c, IsStep pos wd c (b c.castSucc) (b c.succ)) →
    a 0 = b 0 → choicesOf wd a = choicesOf wd b → a = b
  | 0, _, _, _, a, b, _, _, h, _ => funext fun l => by rw [Fin.fin_one_eq_zero l]; exact h
  | n + 1, pos, wd, hp, a, b, ha, hb, h, hch => by
    rw [choicesOf_succ, choicesOf_succ] at hch
    have key : a 1 = b 1 ∧
        choicesOf (fun c => wd c.succ) (fun l => a l.succ) =
          choicesOf (fun c => wd c.succ) fun l => b l.succ := by
      have a0 := ha 0
      have b0 := hb 0
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at a0 b0
      cases hw : wd 0
      · simp only [hw, Bool.false_eq_true, if_false] at hch
        simp [IsStep, hw] at a0 b0
        exact ⟨by rw [a0, b0, h], hch⟩
      · simp only [hw, if_true, List.cons.injEq] at hch
        refine ⟨?_, hch.2⟩
        rw [a0.eq_crossLevel (hp 0) hw, b0.eq_crossLevel (hp 0) hw, hch.1, h]
    have := eq_of_choicesOf (fun c => pos c.succ) (fun c => wd c.succ) (fun c => hp c.succ)
      (fun l => a l.succ) (fun l => b l.succ) (fun c => ha c.succ) (fun c => hb c.succ)
      key.1 key.2
    funext l
    refine Fin.cases h (fun l => congrFun this l) l

/-- Every choice without equal letters comes from levels. -/
theorem exists_levels : ∀ {n : ℕ} (pos : Fin n → ℕ) (wd : Fin n → Bool),
    (∀ c, pos c + 1 < k) → ∀ (y : Fin k → K) (bs : List Bool),
    bs.length = (presentLetters pos wd).length →
    ¬ HasEqualLetter (presentLetters pos wd) y bs →
    ∃ a : Fin (n + 1) → Fin k → K, a 0 = y ∧
      (∀ c, IsStep pos wd c (a c.castSucc) (a c.succ)) ∧ choicesOf wd a = bs
  | 0, _, _, _, y, bs, hl, _ =>
    ⟨fun _ => y, rfl, fun c => c.elim0, (List.length_eq_zero_iff.1 hl).symm⟩
  | n + 1, pos, wd, hp, y, bs, hl, hne => by
    rw [presentLetters_succ] at hl hne
    cases hw : wd 0
    · simp only [hw, Bool.false_eq_true, if_false] at hl hne
      obtain ⟨a, a0, ha, hch⟩ := exists_levels (fun c => pos c.succ) (fun c => wd c.succ)
        (fun c => hp c.succ) y bs hl hne
      have h₀ : IsStep pos wd 0 y (a 0) := by simp [IsStep, hw, a0]
      refine ⟨Fin.cons y a, rfl, Fin.cases (by simpa using h₀) fun c => by
        simpa [IsStep] using ha c, ?_⟩
      rw [choicesOf_succ, if_neg (by simp [hw])]
      simpa using hch
    · simp only [hw, if_true] at hl hne
      obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' :=
        List.exists_cons_of_length_eq_add_one hl
      replace hne := not_or.1 hne
      obtain ⟨a, a0, ha, hch⟩ := exists_levels (fun c => pos c.succ) (fun c => wd c.succ)
        (fun c => hp c.succ) (crossLevel (pos 0) b y) bs (by simpa using hl) hne.2
      have hy : ∀ h : pos 0 + 1 < k, y ⟨pos 0, by omega⟩ ≠ y ⟨pos 0 + 1, h⟩ :=
        fun h e => hne.1 ⟨h, e⟩
      have h₀ : IsStep pos wd 0 y (a 0) := by
        rw [IsStep, if_pos hw, a0]
        exact ⟨hy, by cases b <;> simp⟩
      refine ⟨Fin.cons y a, rfl, Fin.cases (by simpa using h₀) fun c => by
        simpa [IsStep] using ha c, ?_⟩
      have hb : decide ((Fin.cons y a : Fin (n + 2) → Fin k → K) 1 ≠ y) = b := by
        rw [Fin.cons_one, a0]
        have hf : crossLevel (pos 0) false y = y := by simp [crossLevel, hp 0]
        cases b
        · simp [hf]
        · simpa using fun e => hy (hp 0) ((crossLevel_eq_iff_of_lt (hp 0) y).1
            (e.trans hf.symm))
      rw [choicesOf_succ, if_pos hw]
      simp only [Fin.cons_zero, Fin.cons_succ, hb]
      exact congrArg _ hch

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State)

/-- The word of the thick edges of a resolution. -/
def wideWord : List ℕ := presentLetters (fun c => (w.get c).1.1) (wide w r)

/-- The choices at the thick edges that close up and meet no equal values. -/
abbrev ClosedChoice : Type :=
  {p : (Fin m → Fin N) × List Bool // p.2.length = (wideWord w r).length ∧
    bottomLevel (wideWord w r) p.1 p.2 = p.1 ∧ ¬ HasEqualLetter (wideWord w r) p.1 p.2}

/-- A letter of the word exchanges two strands that exist. -/
theorem letter_lt (c : Fin w.length) : (w.get c).1.1 + 1 < m := by
  have := (w.get c).1.isLt
  omega

/-- Colours at the levels change by steps. -/
theorem isStep_iff (c : Fin w.length) (y y' : Fin m → Fin N) :
    IsStep (fun c => (w.get c).1.1) (wide w r) c y y' ↔
      if wide w r c then
        y (lo w c) ≠ y (hi w c) ∧ (y' = y ∨ y' = y ∘ Equiv.swap (lo w c) (hi w c))
      else y' = y := by
  unfold IsStep
  split_ifs
  · have hp := letter_lt w c
    simp only [crossLevel, Bool.false_eq_true, if_false, if_true, hp, forall_true_left]
    rfl
  · rfl

/-- The first level and the choices of colours at the levels. -/
def toChoice (a : LevelColouring w N r) : ClosedChoice w N r :=
  ⟨(a.1 0, choicesOf (wide w r) a.1), by simp [choicesOf, wideWord, presentLetters], by
    obtain ⟨h₁, h₂⟩ := bottomLevel_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w)
      a.1 fun c => (isStep_iff w N r c _ _).2 (a.2.2 c)
    exact ⟨h₁.trans a.2.1, h₂⟩⟩

/-- **Colourings are choices.**  The colours at the levels are the closed choices at the thick
edges with two different values at each. -/
theorem toChoice_bijective : Function.Bijective (toChoice w N r) := by
  constructor
  · intro a b h
    have h' := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w) a.1 b.1
      (fun c => (isStep_iff w N r c _ _).2 (a.2.2 c))
      (fun c => (isStep_iff w N r c _ _).2 (b.2.2 c)) h'.1 h'.2)
  · rintro ⟨⟨y, bs⟩, hl, hc, hne⟩
    obtain ⟨a, a0, ha, hch⟩ := exists_levels (fun c => (w.get c).1.1) (wide w r) (letter_lt w) y
      bs hl hne
    have h := (bottomLevel_choicesOf (fun c => (w.get c).1.1) (wide w r) (letter_lt w) a ha).1
    rw [a0, hch] at h
    exact ⟨⟨a, (h.symm.trans hc).trans a0.symm, fun c => (isStep_iff w N r c _ _).1 (ha c)⟩,
      Subtype.ext (Prod.ext a0 hch)⟩

end BraidDrawing

end GlFoam
