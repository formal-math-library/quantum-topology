/-
A level between two changes in neighbouring layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# A level split between two changes

Four configurations differ at a segment in each of two neighbouring layers.  At a point where the
segments meet, the change of the earlier one puts a fixed word first.  Then the words at the
level between split in a part that follows the lower change and one that follows the upper, and
the words through the two halves are those of the configurations with the other change undone,
with that fixed word where the earlier segment ends.

## Main definitions

* `FoamCat.IsSplitSquare`: the four configurations.
* `FoamCat.midMultiplicities`, `FoamCat.lowerWords`, `FoamCat.upperWords`: the split.
* `FoamCat.IsCircleChange`: one word through a layer gains circles up to moves.

## Main results

* `FoamCat.IsSplitSquare.isLevel_lower`, `FoamCat.IsSplitSquare.isLevel_upper`.
* `FoamCat.IsSplitSquare.sideMove_level`: the split.
* `FoamCat.IsSplitSquare.isCircleChange_lower`, `FoamCat.IsSplitSquare.isCircleChange_upper`.
* `FoamCat.IsSplitSquare.pieces_lower`, `FoamCat.IsSplitSquare.pieces_upper`: the outer levels.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The words through a layer change in one, a word along a segment that gains `d` circles up to
moves. -/
def IsCircleChange (d : ℕ) (T T' : List (ℕ × List PlanarPiece)) : Prop :=
  ∃ (T₁ T₃ : List (ℕ × List PlanarPiece)) (fwd : Bool) (n : ℕ) (w w' x : List PlanarPiece),
    Fits n w ∧ T = T₁ ++ orientWord fwd n w :: T₃ ∧ T' = T₁ ++ orientWord fwd n w' :: T₃ ∧
      WordMove n w' x ∧ CirclesIn n w x d

variable (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- Four configurations that differ at the segment `t` of the layer `j` in the first index and at
the segment `t'` of the layer above it in the second.  Where they meet, the earlier change puts
`cu` first, going up, or `cd`, going down. -/
structure IsSplitSquare (ν : Bool → Bool → ℕ × ℕ → ℕ)
    (W : Bool → Bool → ℕ × ℕ → List PlanarPiece) (j t t' : ℕ) (σ σ' : Segment r)
    (cu cd : List PlanarPiece) : Prop where
  config : ∀ a b, IsConfig u ls base (ν a b) (W a b)
  lower : segmentAt ls (j, t) = some σ
  upper : segmentAt ls (j + 1, t') = some σ'
  words_lower : ∀ b P, P ≠ σ.tail → P ≠ σ.head → W false b P = W true b P
  words_upper : ∀ a P, P ≠ σ'.tail → P ≠ σ'.head → W a false P = W a true P
  mult_lower : ∀ b s, s ≠ (j, t) → ν false b s = ν true b s
  mult_upper : ∀ a s, s ≠ (j + 1, t') → ν a false s = ν a true s
  cut_up : σ.head = σ'.tail → Fits (ν true false (j, t)) cu ∧
    wordAfter (ν true false (j, t)) cu = ν false false (j, t) ∧ wordCrossings cu = 0 ∧
    ∀ b, WordMove (ν true false (j, t)) (W true b σ.head) (cu ++ W false b σ.head)
  cut_down : σ.tail = σ'.head → Fits (ν false true (j + 1, t')) cd ∧
    wordAfter (ν false true (j + 1, t')) cd = ν false false (j + 1, t') ∧ wordCrossings cd = 0 ∧
    ∀ a, WordMove (ν false true (j + 1, t')) (W a true σ.tail) (cd ++ W a false σ.tail)

variable (ν : Bool → Bool → ℕ × ℕ → ℕ) (W : Bool → Bool → ℕ × ℕ → List PlanarPiece) (j : ℕ)
  (l l' : TangleLayer r) (σ σ' : Segment r) (cu cd : List PlanarPiece)

/-- The lower part of the words at the level between, after the change `a` below. -/
def lowerWords (a : Bool) (Q : ℕ × ℕ) : List PlanarPiece :=
  if Q.1 = j + 1 ∧ (σ'.tail = Q ∨ σ'.head = Q) ∧ ¬(σ.tail = Q ∨ σ.head = Q) then []
  else if Q.1 = j + 1 ∧ σ.head = Q ∧ σ'.tail = Q then (if a then cu else []) else W a false Q

/-- The upper part of the words at the level between, after the change `b` above. -/
def upperWords (b : Bool) (Q : ℕ × ℕ) : List PlanarPiece :=
  if Q.1 = j + 1 ∧ ¬(σ'.tail = Q ∨ σ'.head = Q) then []
  else if Q.1 = j + 1 ∧ σ.tail = Q ∧ σ'.head = Q then (if b then cd else []) else W false b Q

/-- The multiplicities between the two parts. -/
def midMultiplicities : List ℕ :=
  (List.range (topSlots l).length).map fun P =>
    if (σ'.tail = (j + 1, P) ∨ σ'.head = (j + 1, P)) ∧
        (¬(σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) ∨ σ.head = (j + 1, P)) then
      ν false false (j, (topSlots l).getD P 0)
    else ν false false (j + 1, (bottomSlots l').getD P 0)

variable {u ls base ν W j l l' σ σ' cu cd} {v : List Bool} {t t' : ℕ}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  (h : IsSplitSquare u ls base ν W j t t' σ σ' cu cd) (hl : ls[j]? = some l)
  (hl' : ls[j + 1]? = some l')

include h hl in
theorem IsSplitSquare.isEnd_lower (Q : ℕ × ℕ) (hQ : Q.1 = j + 1) :
    (σ.tail = Q ∨ σ.head = Q) ↔ (topSlots l)[Q.2]? = some t := by
  obtain ⟨l₁, hl₁, hσ⟩ := segmentAt_eq_some.1 h.lower
  obtain rfl : l₁ = l := Option.some_injective _ (hl₁.symm.trans hl)
  rw [(isEnd_layerSegments hσ).1 Q]
  simp [hQ]

include h hl' in
theorem IsSplitSquare.isEnd_upper (Q : ℕ × ℕ) (hQ : Q.1 = j + 1) :
    (σ'.tail = Q ∨ σ'.head = Q) ↔ (bottomSlots l')[Q.2]? = some t' := by
  obtain ⟨l₁, hl₁, hσ⟩ := segmentAt_eq_some.1 h.upper
  obtain rfl : l₁ = l' := Option.some_injective _ (hl₁.symm.trans hl')
  rw [(isEnd_layerSegments hσ).1 Q]
  simp [hQ]

include hp h hl hl'

/-- One point of the level between. -/
theorem IsSplitSquare.point {P : ℕ} {x : TangleStrand r}
    (hx : (levelWord u ls (j + 1))[P]? = some x) :
    ∃ t₀ t₁, (topSlots l)[P]? = some t₀ ∧ (bottomSlots l')[P]? = some t₁ ∧
      (∀ a b, (belowMultiplicities u ls base (ν a b) (j + 1))[P]? = some (ν a b (j, t₀)) ∧
        (aboveMultiplicities u ls base (ν a b) (j + 1))[P]? = some (ν a b (j + 1, t₁)) ∧
        IsPointWord x.2 (ν a b (j, t₀)) (ν a b (j + 1, t₁)) (W a b (j + 1, P))) ∧
      (t₀ = t → t₁ = t' → (x.2 = true ∧ σ.head = (j + 1, P) ∧ σ'.tail = (j + 1, P) ∧
          σ.tail ≠ (j + 1, P) ∧ σ'.head ≠ (j + 1, P)) ∨
        (x.2 = false ∧ σ.tail = (j + 1, P) ∧ σ'.head = (j + 1, P) ∧
          σ.head ≠ (j + 1, P) ∧ σ'.tail ≠ (j + 1, P))) := by
  have hj := (List.getElem?_eq_some_iff.1 hl').1
  have hc := h.config false false (j + 1) hj.le
  obtain ⟨hP, -⟩ := List.getElem?_eq_some_iff.1 hx
  have e₀ : P < (topSlots l).length := by
    simpa [← hc.1, belowMultiplicities, hl] using hP
  have e₁ : P < (bottomSlots l').length := by
    simpa [← hc.2.1, aboveMultiplicities, hl'] using hP
  obtain ⟨t₀, h₀⟩ : ∃ t₀, (topSlots l)[P]? = some t₀ := ⟨_, List.getElem?_eq_getElem e₀⟩
  obtain ⟨t₁, h₁⟩ : ∃ t₁, (bottomSlots l')[P]? = some t₁ := ⟨_, List.getElem?_eq_getElem e₁⟩
  refine ⟨t₀, t₁, h₀, h₁, fun a b => ?_, ?_⟩
  · have ha : (belowMultiplicities u ls base (ν a b) (j + 1))[P]? = some (ν a b (j, t₀)) := by
      simp [belowMultiplicities, hl, h₀]
    have hb : (aboveMultiplicities u ls base (ν a b) (j + 1))[P]? = some (ν a b (j + 1, t₁)) := by
      simp [aboveMultiplicities, hl', h₁]
    exact ⟨ha, hb, (h.config a b (j + 1) hj.le).2.2 P x _ _ hx ha hb⟩
  · rintro rfl rfl
    have hσ := (h.isEnd_lower hl (j + 1, P) rfl).2 h₀
    have hσ' := (h.isEnd_upper hl' (j + 1, P) rfl).2 h₁
    have u₁ := Option.some.inj (hx.symm.trans (strand_of_end hp h.lower hσ))
    have u₂ := Option.some.inj (hx.symm.trans (strand_of_end hp h.upper hσ'))
    simp only [show j + 1 ≠ j by omega, if_false, if_true] at u₁ u₂
    obtain ⟨c, up⟩ := x
    simp only [Prod.mk.injEq] at u₁ u₂
    obtain ⟨l₁, -, hseg⟩ := segmentAt_eq_some.1 h.lower
    obtain ⟨l₂, -, hseg'⟩ := segmentAt_eq_some.1 h.upper
    have n₁ := (isEnd_layerSegments hseg).2
    have n₂ := (isEnd_layerSegments hseg').2
    cases up
    · have g₁ : σ.head ≠ (j + 1, P) := fun e => by simp [e] at u₁
      have g₂ : σ'.tail ≠ (j + 1, P) := fun e => by simp [e] at u₂
      exact Or.inr ⟨rfl, hσ.resolve_right g₁, hσ'.resolve_left g₂, g₁, g₂⟩
    · have g₁ : σ.head = (j + 1, P) := of_decide_eq_true u₁.2.symm
      have g₂ : σ'.tail = (j + 1, P) := of_decide_eq_true u₂.2.symm
      exact Or.inl ⟨rfl, g₁, g₂, fun e => n₁ (e.trans g₁.symm), fun e => n₂ (g₂.trans e.symm)⟩

/-- The multiplicities and words at a point, in one place for the two parts. -/
theorem IsSplitSquare.split_point {P : ℕ} {x : TangleStrand r}
    (hx : (levelWord u ls (j + 1))[P]? = some x) :
    ∃ c, (midMultiplicities ν j l l' σ σ')[P]? = some c ∧ ∀ a b,
      ∃ A B, (belowMultiplicities u ls base (ν a b) (j + 1))[P]? = some A ∧
        (aboveMultiplicities u ls base (ν a b) (j + 1))[P]? = some B ∧
        (belowMultiplicities u ls base (ν a false) (j + 1))[P]? = some A ∧
        (aboveMultiplicities u ls base (ν false b) (j + 1))[P]? = some B ∧
        IsPointWord x.2 A c (lowerWords W j σ σ' cu a (j + 1, P)) ∧
        IsPointWord x.2 c B (upperWords W j σ σ' cd b (j + 1, P)) ∧
        (pointPiece x.2 A B (splitPointWord x.2 (lowerWords W j σ σ' cu a (j + 1, P))
            (upperWords W j σ σ' cd b (j + 1, P)))).1 = (pointPiece x.2 A B (W a b (j + 1, P))).1 ∧
        WordMove A (pointPiece x.2 A B (W a b (j + 1, P))).2 (pointPiece x.2 A B
          (splitPointWord x.2 (lowerWords W j σ σ' cu a (j + 1, P))
            (upperWords W j σ σ' cd b (j + 1, P)))).2 := by
  obtain ⟨t₀, t₁, h₀, h₁, hpt, hsh⟩ := h.point hp hl hl' hx
  have eσ := h.isEnd_lower hl (j + 1, P) rfl
  have eσ' := h.isEnd_upper hl' (j + 1, P) rfl
  simp only [h₀, h₁, Option.some.injEq] at eσ eσ'
  have νa : ∀ a b, ν a b (j, t₀) = ν a false (j, t₀) := fun a b => by
    cases b
    · rfl
    · exact (h.mult_upper a _ (by simp)).symm
  have νb : ∀ a b, ν a b (j + 1, t₁) = ν false b (j + 1, t₁) := fun a b => by
    cases a
    · rfl
    · exact (h.mult_lower b _ (by simp)).symm
  have hC : (midMultiplicities ν j l l' σ σ')[P]? = some (if (σ'.tail = (j + 1, P) ∨
      σ'.head = (j + 1, P)) ∧ (¬(σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) ∨
        σ.head = (j + 1, P)) then ν false false (j, t₀) else ν false false (j + 1, t₁)) := by
    obtain ⟨eP, e₀⟩ := List.getElem?_eq_some_iff.1 h₀
    simp [midMultiplicities, eP, e₀, List.getD, h₁]
  refine ⟨_, hC, fun a b => ?_⟩
  obtain ⟨hA, hB, hw⟩ := hpt a b
  refine ⟨_, _, hA, hB, by rw [νa a b]; exact (hpt a false).1,
    by rw [νb a b]; exact (hpt false b).2.1, ?_⟩
  rw [νa a b, νb a b]
  rw [νa a b, νb a b] at hw
  -- the move of the word along is turned for a point going down
  suffices H : IsPointWord x.2 (ν a false (j, t₀)) _ (lowerWords W j σ σ' cu a (j + 1, P)) ∧
      IsPointWord x.2 _ (ν false b (j + 1, t₁)) (upperWords W j σ σ' cd b (j + 1, P)) ∧
      WordMove (if x.2 then ν a false (j, t₀) else ν false b (j + 1, t₁)) (W a b (j + 1, P))
        (splitPointWord x.2 (lowerWords W j σ σ' cu a (j + 1, P))
          (upperWords W j σ σ' cd b (j + 1, P))) by
    obtain ⟨g₁, g₂, g₃⟩ := H
    refine ⟨g₁, g₂, rfl, ?_⟩
    obtain ⟨c, up⟩ := x
    obtain ⟨f, f', -⟩ := hw
    cases up
    · simp only [Bool.false_eq_true, if_false] at f f' g₃ ⊢
      have := g₃.turn f
      rw [f'] at this
      simpa [pointPiece] using this
    · simpa [pointPiece] using g₃
  by_cases k₀ : t₀ = t <;> by_cases k₁ : t₁ = t'
  · obtain ⟨hu, g₁, g₂, g₃, g₄⟩ | ⟨hu, g₁, g₂, g₃, g₄⟩ := hsh k₀ k₁
    · -- going up, the lower change comes first
      subst k₀ k₁
      obtain ⟨f, f', fc, hm⟩ := h.cut_up (g₁.trans g₂.symm)
      rw [g₁] at hm
      have w₀ := (hpt false b).2.2
      rw [νa false b, hu] at w₀
      simp only [hu, lowerWords, upperWords, g₁, g₂, g₃, g₄, if_true, and_self, or_true,
        not_true_eq_false, and_false, if_false, true_or]
      refine ⟨?_, w₀, ?_⟩
      · cases a
        · exact ⟨trivial, rfl, rfl⟩
        · exact ⟨f, f', fc⟩
      · cases a
        · simpa [splitPointWord] using WordMove.refl _ _
        · simpa [splitPointWord] using hm b
    · -- going down, the upper change comes first
      subst k₀ k₁
      obtain ⟨f, f', fc, hm⟩ := h.cut_down (g₁.trans g₂.symm)
      rw [g₁] at hm
      have w₀ := (hpt a false).2.2
      rw [νb a false, hu] at w₀
      simp only [hu, lowerWords, upperWords, g₁, g₂, g₃, g₄, if_true, and_self, or_true,
        or_false, not_true_eq_false, and_false, if_false, Bool.false_eq_true]
      refine ⟨w₀, ?_, ?_⟩
      · cases b
        · exact ⟨trivial, rfl, rfl⟩
        · exact ⟨f, f', fc⟩
      · cases b
        · simpa [splitPointWord] using WordMove.refl _ _
        · simpa [splitPointWord] using hm a
  · have n₁ : ¬(σ'.tail = (j + 1, P) ∨ σ'.head = (j + 1, P)) := fun e => k₁ (eσ'.1 e)
    have hWb : W a b (j + 1, P) = W a false (j + 1, P) := by
      cases b
      · rfl
      · exact (h.words_upper a _ (fun e => n₁ (Or.inl e.symm))
          fun e => n₁ (Or.inr e.symm)).symm
    have hνb : ν false b (j + 1, t₁) = ν false false (j + 1, t₁) := by
      cases b
      · rfl
      · exact (h.mult_upper false _ (by simp [k₁])).symm
    obtain ⟨nt, nh⟩ := not_or.1 n₁
    simp only [lowerWords, upperWords, nt, nh, or_self, false_and, and_false, if_false,
      not_false_eq_true, and_true, if_true]
    rw [hWb, hνb] at hw
    rw [hWb, hνb]
    refine ⟨hw, ?_, ?_⟩
    · cases x.2 <;> exact ⟨trivial, rfl, rfl⟩
    · cases x.2 <;> simpa [splitPointWord] using WordMove.refl _ _
  · have n₀ : ¬(σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) := fun e => k₀ (eσ.1 e)
    have m₁ := eσ'.2 k₁
    have hWa : W a b (j + 1, P) = W false b (j + 1, P) := by
      cases a
      · rfl
      · exact (h.words_lower b _ (fun e => n₀ (Or.inl e.symm))
          fun e => n₀ (Or.inr e.symm)).symm
    have hνa : ν a false (j, t₀) = ν false false (j, t₀) := by
      cases a
      · rfl
      · exact (h.mult_lower false _ (by simp [k₀])).symm
    obtain ⟨nt, nh⟩ := not_or.1 n₀
    simp only [lowerWords, upperWords, m₁, nt, nh, or_self, not_false_eq_true, and_self, true_or,
      if_true, not_true_eq_false, and_false, false_and, if_false]
    rw [hWa, hνa] at hw
    rw [hWa, hνa]
    refine ⟨?_, hw, ?_⟩
    · cases x.2 <;> exact ⟨trivial, rfl, rfl⟩
    · cases x.2 <;> simpa [splitPointWord] using WordMove.refl _ _
  · have n₀ : ¬(σ.tail = (j + 1, P) ∨ σ.head = (j + 1, P)) := fun e => k₀ (eσ.1 e)
    have n₁ : ¬(σ'.tail = (j + 1, P) ∨ σ'.head = (j + 1, P)) := fun e => k₁ (eσ'.1 e)
    have hWc : ∀ a b, W a b (j + 1, P) = W a false (j + 1, P) := fun a b => by
      cases b
      · rfl
      · exact (h.words_upper a _ (fun e => n₁ (Or.inl e.symm))
          fun e => n₁ (Or.inr e.symm)).symm
    have hνc : ν false b (j + 1, t₁) = ν false false (j + 1, t₁) := by
      cases b
      · rfl
      · exact (h.mult_upper false _ (by simp [k₁])).symm
    obtain ⟨nt, nh⟩ := not_or.1 n₁
    simp only [lowerWords, upperWords, nt, nh, or_self, false_and, and_false, if_false,
      not_false_eq_true, and_true, if_true]
    rw [hWc a b, hνc] at hw
    rw [hWc a b, hνc]
    refine ⟨hw, ?_, ?_⟩
    · cases x.2 <;> exact ⟨trivial, rfl, rfl⟩
    · cases x.2 <;> simpa [splitPointWord] using WordMove.refl _ _

omit hp in
theorem IsSplitSquare.length_midMultiplicities :
    (midMultiplicities ν j l l' σ σ').length = (levelWord u ls (j + 1)).length := by
  simpa [midMultiplicities, belowMultiplicities, hl] using
    (h.config false false (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).1

/-- **The lower part** is a level. -/
theorem IsSplitSquare.isLevel_lower (a : Bool) :
    IsLevel (levelWord u ls (j + 1)) (belowMultiplicities u ls base (ν a false) (j + 1))
      (midMultiplicities ν j l l' σ σ') (lowerWords W j σ σ' cu a) (j + 1) := by
  refine ⟨(h.config a false (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).1,
    h.length_midMultiplicities hl hl', fun P x A c hx hA hc => ?_⟩
  obtain ⟨c', hc', hs⟩ := h.split_point hp hl hl' hx
  obtain ⟨A', B', -, -, e₁, -, g, -⟩ := hs a false
  obtain rfl := Option.some_injective _ (hA.symm.trans e₁)
  obtain rfl := Option.some_injective _ (hc.symm.trans hc')
  exact g

/-- **The upper part** is a level. -/
theorem IsSplitSquare.isLevel_upper (b : Bool) :
    IsLevel (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
      (aboveMultiplicities u ls base (ν false b) (j + 1)) (upperWords W j σ σ' cd b) (j + 1) := by
  refine ⟨h.length_midMultiplicities hl hl',
    (h.config false b (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).2.1,
    fun P x c B hx hc hB => ?_⟩
  obtain ⟨c', hc', hs⟩ := h.split_point hp hl hl' hx
  obtain ⟨A', B', -, -, -, e₁, -, g, -⟩ := hs false b
  obtain rfl := Option.some_injective _ (hB.symm.trans e₁)
  obtain rfl := Option.some_injective _ (hc.symm.trans hc')
  exact g

/-- **The level splits.** -/
theorem IsSplitSquare.sideMove_level (a b : Bool) :
    SideMove (configPieces u ls base (ν a b) (W a b) (j + 1))
      (stackPieces
        (levelPieces (levelWord u ls (j + 1)) (belowMultiplicities u ls base (ν a false) (j + 1))
          (midMultiplicities ν j l l' σ σ') (lowerWords W j σ σ' cu a) (j + 1))
        (levelPieces (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
          (aboveMultiplicities u ls base (ν false b) (j + 1))
          (upperWords W j σ σ' cd b) (j + 1))) := by
  have hj := (List.getElem?_eq_some_iff.1 hl').1.le
  have hLo := h.isLevel_lower hp hl hl' a
  have hHi := h.isLevel_upper hp hl hl' b
  have hW := h.config a b (j + 1) hj
  have hlen : (configPieces u ls base (ν a b) (W a b) (j + 1)).length =
      (levelWord u ls (j + 1)).length := hW.length_levelPieces
  refine List.forall₂_iff_get.2 ⟨?_, fun P h₁ h₂ => ?_⟩
  · rw [hlen]
    simp [stackPieces, hLo.length_levelPieces, hHi.length_levelPieces]
  obtain ⟨x, A, B, hx, hA, hB, e, -⟩ := hW.getElem (P := P) (hlen ▸ h₁)
  obtain ⟨c, hc, hs⟩ := h.split_point hp hl hl' hx
  obtain ⟨A', B', hA', hB', hA'', hB'', gLo, gHi, -, g⟩ := hs a b
  obtain rfl := Option.some_injective _ (hA.symm.trans hA')
  obtain rfl := Option.some_injective _ (hB.symm.trans hB')
  obtain ⟨-, hsplit⟩ := gLo.split gHi
  have eT : (stackPieces
      (levelPieces (levelWord u ls (j + 1)) (belowMultiplicities u ls base (ν a false) (j + 1))
        (midMultiplicities ν j l l' σ σ') (lowerWords W j σ σ' cu a) (j + 1))
      (levelPieces (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
        (aboveMultiplicities u ls base (ν false b) (j + 1))
        (upperWords W j σ σ' cd b) (j + 1)))[P]? =
      some (pointPiece x.2 A B (splitPointWord x.2 (lowerWords W j σ σ' cu a (j + 1, P))
        (upperWords W j σ σ' cd b (j + 1, P)))) := by
    simp only [stackPieces, List.getElem?_zipWith, getElem?_levelPieces, hx, hA'', hB'', hc,
      Option.bind_some, Option.map_some, hsplit]
    rfl
  simp only [List.get_eq_getElem]
  obtain ⟨_, e₁⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨_, e₂⟩ := List.getElem?_eq_some_iff.1 eT
  simp only [configPieces] at h₁ ⊢
  rw [e₁, e₂]
  exact ⟨rfl, g⟩

omit hp hl hl' in
/-- The level below does not see the upper change. -/
theorem IsSplitSquare.pieces_lower (a b : Bool) :
    configPieces u ls base (ν a b) (W a b) j =
      configPieces u ls base (ν a false) (W a false) j := by
  cases b
  · rfl
  obtain ⟨l₁, hl₁, hσ⟩ := segmentAt_eq_some.1 h.upper
  have hend : ∀ {Q : ℕ × ℕ}, σ'.tail = Q ∨ σ'.head = Q → Q.1 ≠ j := fun hQ => by
    rcases ((isEnd_layerSegments hσ).1 _).1 hQ with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only at e <;> omega
  refine configPieces_congr (fun P => (h.words_upper a _ (fun e => hend (Or.inl e.symm) rfl)
    fun e => hend (Or.inr e.symm) rfl).symm) fun i s hi => (h.mult_upper a _ fun e => ?_).symm
  have := congrArg Prod.fst e
  simp only at this
  omega

omit hp hl hl' in
/-- The level above does not see the lower change. -/
theorem IsSplitSquare.pieces_upper (a b : Bool) :
    configPieces u ls base (ν a b) (W a b) (j + 2) =
      configPieces u ls base (ν false b) (W false b) (j + 2) := by
  cases a
  · rfl
  obtain ⟨l₁, hl₁, hσ⟩ := segmentAt_eq_some.1 h.lower
  have hend : ∀ {Q : ℕ × ℕ}, σ.tail = Q ∨ σ.head = Q → Q.1 ≠ j + 2 := fun hQ => by
    rcases ((isEnd_layerSegments hσ).1 _).1 hQ with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only at e <;> omega
  refine configPieces_congr (fun P => (h.words_lower b _ (fun e => hend (Or.inl e.symm) rfl)
    fun e => hend (Or.inr e.symm) rfl).symm) fun i s hi => (h.mult_lower b _ fun e => ?_).symm
  have := congrArg Prod.fst e
  simp only at this
  omega

/-- The words along the lower segment in the lower half. -/
theorem IsSplitSquare.isCircleChange_lower {d : ℕ} {x : List PlanarPiece}
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
      (W true false σ.tail ++ if σ.head = σ'.tail then cu else W true false σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
      (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head) x d) :
    let T := fun a => layerThrough l (configPieces u ls base (ν a false) (W a false) j)
      (levelPieces (levelWord u ls (j + 1)) (belowMultiplicities u ls base (ν a false) (j + 1))
        (midMultiplicities ν j l l' σ σ') (lowerWords W j σ σ' cu a) (j + 1))
    (∀ a, IsLayerSides l (fun s => ν a false (j, s))
        (configPieces u ls base (ν a false) (W a false) j)
        (levelPieces (levelWord u ls (j + 1)) (belowMultiplicities u ls base (ν a false) (j + 1))
          (midMultiplicities ν j l l' σ σ') (lowerWords W j σ σ' cu a) (j + 1))) ∧
      IsCircleChange d (T false) (T true) := by
  intro T
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨l₀, hl₀, hσ⟩ := segmentAt_eq_some.1 h.lower
  obtain rfl : l₀ = l := Option.some_injective _ (hl₀.symm.trans hl)
  simp only at hσ
  have ew : levelWord u ls (j + 1) = l₀.cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have eb : ∀ a, belowMultiplicities u ls base (ν a false) (j + 1) =
      (topSlots l₀).map fun s => ν a false (j, s) := fun a => by simp [belowMultiplicities, hl]
  have eA : ∀ a, belowMultiplicities u ls base (ν a false) j =
      belowMultiplicities u ls base (ν false false) j := by
    rintro (_ | _)
    · rfl
    rcases j with _ | i
    · rfl
    · simp only [belowMultiplicities]
      cases ls[i]? with
      | none => rfl
      | some l₂ => exact List.map_congr_left fun s _ => (h.mult_lower false _ (by simp)).symm
  have hA : ∀ a, IsLevel (l₀.dom TangleStrand.reverse PEmpty.elim)
      (belowMultiplicities u ls base (ν a false) j)
      ((bottomSlots l₀).map fun s => ν a false (j, s)) (W a false) j :=
    fun a => (configPieces_layer hp (h.config a false) hl).2.2.1
  have eP : ∀ a, configPieces u ls base (ν a false) (W a false) j = levelPieces
      (l₀.dom TangleStrand.reverse PEmpty.elim) (belowMultiplicities u ls base (ν a false) j)
      ((bottomSlots l₀).map fun s => ν a false (j, s)) (W a false) j :=
    fun a => (configPieces_layer hp (h.config a false) hl).1
  have hC : ∀ a, IsLevel (l₀.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l₀).map fun s => ν a false (j, s)) (midMultiplicities ν j l₀ l' σ σ')
      (lowerWords W j σ σ' cu a) (j + 1) := fun a => ew ▸ eb a ▸ h.isLevel_lower hp hl hl' a
  have hWd : ∀ a P, lowerWords W j σ σ' cu a (j, P) = W a false (j, P) := fun a P => by
    simp [lowerWords]
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨s₁, -, t₁, p₁⟩ := (hA a).spec
    obtain ⟨s₂, b₂, -, p₂⟩ := (hC a).spec
    rw [eP a, ew, eb a]
    exact ⟨t₁, b₂, s₁, s₂, p₂, p₁⟩
  -- the words through the segments
  have hA' : ∀ a, IsLevel (l₀.dom TangleStrand.reverse PEmpty.elim)
      (belowMultiplicities u ls base (ν a false) j)
      ((bottomSlots l₀).map fun s => ν a false (j, s)) (lowerWords W j σ σ' cu a) j := fun a =>
    ⟨(hA a).1, (hA a).2.1, fun P z p q hz hp hq => by rw [hWd]; exact (hA a).2.2 P z p q hz hp hq⟩
  have eT : ∀ a, T a = layerThrough l₀
      (levelPieces (l₀.dom TangleStrand.reverse PEmpty.elim)
        (belowMultiplicities u ls base (ν false false) j)
        ((bottomSlots l₀).map fun s => ν a false (j, s)) (lowerWords W j σ σ' cu a) j)
      (levelPieces (l₀.cod TangleStrand.reverse PEmpty.elim)
        ((topSlots l₀).map fun s => ν a false (j, s)) (midMultiplicities ν j l₀ l' σ σ')
        (lowerWords W j σ σ' cu a) (j + 1)) := fun a => by
    simp only [T, eP a, ew, eb a, eA a]
    simp only [levelPieces, hWd]
  obtain ⟨g, fT, fT', fH⟩ := getElem?_layerThrough (hA' false) (hC false) hσ
  obtain ⟨g', -⟩ := getElem?_layerThrough (hA' true) (hC true) hσ
  rw [eA true] at g'
  rw [← eT] at g g'
  have hn : startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
      (midMultiplicities ν j l₀ l' σ σ') σ = startMultiplicity j
        (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ := by
    unfold startMultiplicity
    split_ifs with hT
    · rfl
    obtain ⟨eT', hP⟩ : σ.tail.1 = j + 1 ∧ σ.tail.2 < (topSlots l₀).length := by
      rcases ((isEnd_layerSegments hσ).1 σ.tail).1 (Or.inl rfl) with ⟨e, -⟩ | ⟨e, e'⟩
      exacts [absurd e hT, ⟨e, (List.getElem?_eq_some_iff.1 e').1⟩]
    have e : σ.tail = (j + 1, σ.tail.2) := Prod.ext eT' rfl
    simp only [midMultiplicities, List.getD, List.getElem?_map, aboveMultiplicities, hl',
      Option.elim_some, List.getElem?_range hP, Option.map_some, Option.getD_some]
    rw [if_neg]
    · rcases hb : (bottomSlots l')[σ.tail.2]? with _ | t₁
      · have := hP
        rw [show (topSlots l₀).length = (levelWord u ls (j + 1)).length by
            simpa [belowMultiplicities, hl] using (h.config false false (j + 1)
              (List.getElem?_eq_some_iff.1 hl').1.le).1,
          ← (h.config false false (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).2.1] at this
        simp [aboveMultiplicities, hl', List.getElem?_eq_none_iff.1 hb |>.not_gt] at this
      · simp
    · rintro ⟨-, hh | hh⟩
      · exact hh (Or.inl e)
      · exact (isEnd_layerSegments hσ).2 (e.trans hh.symm)
  have hwrd : ∀ a, lowerWords W j σ σ' cu a σ.tail ++ lowerWords W j σ σ' cu a σ.head =
      W a false σ.tail ++
        if σ.head = σ'.tail then (if a then cu else []) else W a false σ.head := fun a => by
    have e₁ : lowerWords W j σ σ' cu a σ.tail = W a false σ.tail := by
      simp [lowerWords, Ne.symm (isEnd_layerSegments hσ).2]
    by_cases hh : σ.head = σ'.tail
    · have hJ : σ.head.1 = j + 1 := by
        obtain ⟨l₂, -, hσ'⟩ := segmentAt_eq_some.1 h.upper
        rcases ((isEnd_layerSegments hσ).1 σ.head).1 (Or.inr rfl) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases ((isEnd_layerSegments hσ').1 σ.head).1 (Or.inl hh.symm) with ⟨e', -⟩ | ⟨e', -⟩ <;>
          simp only at * <;> omega
      rw [e₁]
      simp [lowerWords, ← hh, hJ]
    · rw [e₁]
      simp [lowerWords, hh, Ne.symm hh]
  rw [hn, hwrd] at g g'
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  refine ⟨T₁, T₃, _, _, _, _, x, ?_, e, ?_, hx, by simpa using hc⟩
  · have := fits_append.2 ⟨fT, by rw [fT']; exact fH⟩
    rwa [eA false, hn, hwrd false] at this
  · simp only [if_true] at g'
    rw [← e']
    refine List.ext_getElem? fun s => ?_
    rw [List.getElem?_set]
    split
    · subst s
      rw [if_pos (List.getElem?_eq_some_iff.1 g).1]
      exact g'
    · rename_i hne
      rcases hs : (layerSegments l₀ j)[s]? with _ | τ
      · have hge := List.getElem?_eq_none_iff.1 hs
        rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
          simpa [T, layerThrough, segmentCount_eq l₀ j] using hge
      · obtain ⟨k', -⟩ := getElem?_layerThrough (hA' true) (hC true) hs
        obtain ⟨k, -⟩ := getElem?_layerThrough (hA' false) (hC false) hs
        rw [eA true] at k'
        rw [eT, eT, k, k']
        have hQ : ∀ Q, (τ.tail = Q ∨ τ.head = Q) →
            lowerWords W j σ σ' cu true Q = lowerWords W j σ σ' cu false Q := fun Q hQ => by
          have hno : ¬(σ.tail = Q ∨ σ.head = Q) := fun hσQ => by
            rcases ((isEnd_layerSegments hs).1 Q).1 hQ with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩ <;>
              rcases ((isEnd_layerSegments hσ).1 Q).1 hσQ with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;>
              first
                | omega
                | exact hne (Option.some_injective _ (q₂.symm.trans p₂))
          have : W true false Q = W false false Q := (h.words_lower false Q
            (fun e => hno (Or.inl e.symm)) fun e => hno (Or.inr e.symm)).symm
          have nh : σ.head ≠ Q := fun e => hno (Or.inr e)
          simp [lowerWords, nh, this]
        rw [hQ _ (Or.inl rfl), hQ _ (Or.inr rfl)]

/-- The words along the upper segment in the upper half. -/
theorem IsSplitSquare.isCircleChange_upper {d : ℕ} {x : List PlanarPiece}
    (hx : WordMove (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
      (W false true σ'.tail ++ if σ'.head = σ.tail then cd else W false true σ'.head) x)
    (hc : CirclesIn (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
      (W false false σ'.tail ++ if σ'.head = σ.tail then [] else W false false σ'.head) x d) :
    let T := fun b => layerThrough l'
      (levelPieces (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
        (aboveMultiplicities u ls base (ν false b) (j + 1)) (upperWords W j σ σ' cd b) (j + 1))
      (configPieces u ls base (ν false b) (W false b) (j + 2))
    (∀ b, IsLayerSides l' (fun s => ν false b (j + 1, s))
        (levelPieces (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
          (aboveMultiplicities u ls base (ν false b) (j + 1)) (upperWords W j σ σ' cd b) (j + 1))
        (configPieces u ls base (ν false b) (W false b) (j + 2))) ∧
      IsCircleChange d (T false) (T true) := by
  intro T
  obtain ⟨l₀, hl₀, hσ'⟩ := segmentAt_eq_some.1 h.upper
  obtain rfl : l₀ = l' := Option.some_injective _ (hl₀.symm.trans hl')
  simp only at hσ'
  have ew : levelWord u ls (j + 1) = l₀.dom TangleStrand.reverse PEmpty.elim :=
    (levelWord_eq hp).1 _ _ hl'
  have ea : ∀ b, aboveMultiplicities u ls base (ν false b) (j + 1) =
      (bottomSlots l₀).map fun s => ν false b (j + 1, s) := fun b => by
    simp [aboveMultiplicities, hl']
  have eC : ∀ b, aboveMultiplicities u ls base (ν false b) (j + 2) =
      aboveMultiplicities u ls base (ν false false) (j + 2) := by
    rintro (_ | _)
    · rfl
    simp only [aboveMultiplicities]
    cases ls[j + 2]? with
    | none => rfl
    | some l₂ => exact List.map_congr_left fun s _ => (h.mult_upper false _ (by simp)).symm
  have hA : ∀ b, IsLevel (l₀.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l₀).map fun s => ν false b (j + 1, s))
      (aboveMultiplicities u ls base (ν false b) (j + 2)) (W false b) (j + 2) :=
    fun b => (configPieces_layer hp (h.config false b) hl').2.2.2
  have eP : ∀ b, configPieces u ls base (ν false b) (W false b) (j + 2) = levelPieces
      (l₀.cod TangleStrand.reverse PEmpty.elim) ((topSlots l₀).map fun s => ν false b (j + 1, s))
      (aboveMultiplicities u ls base (ν false b) (j + 2)) (W false b) (j + 2) :=
    fun b => (configPieces_layer hp (h.config false b) hl').2.1
  have hC : ∀ b, IsLevel (l₀.dom TangleStrand.reverse PEmpty.elim)
      (midMultiplicities ν j l l₀ σ σ') ((bottomSlots l₀).map fun s => ν false b (j + 1, s))
      (upperWords W j σ σ' cd b) (j + 1) := fun b => ew ▸ ea b ▸ h.isLevel_upper hp hl hl' b
  have hWu : ∀ b P, upperWords W j σ σ' cd b (j + 2, P) = W false b (j + 2, P) := fun b P => by
    simp [upperWords]
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨s₁, -, t₁, p₁⟩ := (hC b).spec
    obtain ⟨s₂, b₂, -, p₂⟩ := (hA b).spec
    rw [eP b, ew, ea b]
    exact ⟨t₁, b₂, s₁, s₂, p₂, p₁⟩
  have hA' : ∀ b, IsLevel (l₀.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l₀).map fun s => ν false b (j + 1, s))
      (aboveMultiplicities u ls base (ν false b) (j + 2)) (upperWords W j σ σ' cd b) (j + 2) :=
    fun b => ⟨(hA b).1, (hA b).2.1,
      fun P z p q hz hp hq => by rw [hWu]; exact (hA b).2.2 P z p q hz hp hq⟩
  have eT : ∀ b, T b = layerThrough l₀
      (levelPieces (l₀.dom TangleStrand.reverse PEmpty.elim) (midMultiplicities ν j l l₀ σ σ')
        ((bottomSlots l₀).map fun s => ν false b (j + 1, s)) (upperWords W j σ σ' cd b) (j + 1))
      (levelPieces (l₀.cod TangleStrand.reverse PEmpty.elim)
        ((topSlots l₀).map fun s => ν false b (j + 1, s))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) (upperWords W j σ σ' cd b)
        (j + 2)) := fun b => by
    simp only [T, eP b, ew, ea b, eC b]
    simp only [levelPieces, hWu]
  obtain ⟨g, fT, fT', fH⟩ := getElem?_layerThrough (hC false) (hA' false) hσ'
  obtain ⟨g', -⟩ := getElem?_layerThrough (hC true) (hA' true) hσ'
  rw [eC true] at g'
  rw [← eT] at g g'
  have hn : startMultiplicity (j + 1) (midMultiplicities ν j l l₀ σ σ')
      (aboveMultiplicities u ls base (ν false false) (j + 2)) σ' = startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ' := by
    unfold startMultiplicity
    split_ifs with hT
    · have hP : σ'.tail.2 < (topSlots l).length := by
        rcases ((isEnd_layerSegments hσ').1 σ'.tail).1 (Or.inl rfl) with ⟨-, e⟩ | ⟨e, -⟩
        · have hlt := (List.getElem?_eq_some_iff.1 e).1
          rw [show (topSlots l).length = (levelWord u ls (j + 1)).length by
              simpa [belowMultiplicities, hl] using (h.config false false (j + 1)
                (List.getElem?_eq_some_iff.1 hl').1.le).1]
          have := (h.config false false (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).2.1
          simp only [aboveMultiplicities, hl', Option.elim_some, List.length_map] at this
          omega
        · omega
      have e : σ'.tail = (j + 1, σ'.tail.2) := Prod.ext hT rfl
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, (topSlots l)[σ'.tail.2]? = some t₀ :=
        ⟨_, List.getElem?_eq_getElem hP⟩
      simp only [midMultiplicities, List.getD, List.getElem?_map, belowMultiplicities, hl,
        Option.elim_some, List.getElem?_range hP, Option.map_some, Option.getD_some, ht₀]
      rw [if_pos]
      refine ⟨Or.inl e, ?_⟩
      by_cases hh : σ.tail = (j + 1, σ'.tail.2) ∨ σ.head = (j + 1, σ'.tail.2)
      · refine Or.inr ?_
        obtain ⟨x', hx'⟩ : ∃ x', (levelWord u ls (j + 1))[σ'.tail.2]? = some x' := by
          refine ⟨_, List.getElem?_eq_getElem ?_⟩
          rw [← (h.config false false (j + 1) (List.getElem?_eq_some_iff.1 hl').1.le).1]
          simpa [belowMultiplicities, hl] using hP
        obtain ⟨t₀', t₁', k₀, k₁, -, hsh⟩ := h.point hp hl hl' hx'
        rcases hsh (Option.some_injective _ (k₀.symm.trans
              ((h.isEnd_lower hl (j + 1, σ'.tail.2) rfl).1 hh)))
            (Option.some_injective _ (k₁.symm.trans
              ((h.isEnd_upper hl' (j + 1, σ'.tail.2) rfl).1 (Or.inl e))))
          with ⟨-, g, -⟩ | ⟨-, -, -, -, g⟩
        exacts [g, absurd e g]
      · exact Or.inl hh
    · rfl
  have hwrd : ∀ b, upperWords W j σ σ' cd b σ'.tail ++ upperWords W j σ σ' cd b σ'.head =
      W false b σ'.tail ++
        if σ'.head = σ.tail then (if b then cd else []) else W false b σ'.head := fun b => by
    have e₁ : upperWords W j σ σ' cd b σ'.tail = W false b σ'.tail := by
      simp [upperWords, Ne.symm (isEnd_layerSegments hσ').2]
    by_cases hh : σ'.head = σ.tail
    · have hJ : σ'.head.1 = j + 1 := by
        obtain ⟨l₂, -, hσ⟩ := segmentAt_eq_some.1 h.lower
        rcases ((isEnd_layerSegments hσ').1 σ'.head).1 (Or.inr rfl) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases ((isEnd_layerSegments hσ).1 σ'.head).1 (Or.inl hh.symm) with ⟨e', -⟩ | ⟨e', -⟩ <;>
          simp only at * <;> omega
      rw [e₁]
      simp [upperWords, ← hh, hJ]
    · rw [e₁]
      simp [upperWords, Ne.symm hh, hh]
  rw [hn, hwrd] at g g'
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  refine ⟨T₁, T₃, _, _, _, _, x, ?_, e, ?_, hx, by simpa using hc⟩
  · have := fits_append.2 ⟨fT, by rw [fT']; exact fH⟩
    rwa [eC false, hn, hwrd false] at this
  · simp only [if_true] at g'
    rw [← e']
    refine List.ext_getElem? fun s => ?_
    rw [List.getElem?_set]
    split
    · subst s
      rw [if_pos (List.getElem?_eq_some_iff.1 g).1]
      exact g'
    · rename_i hne
      rcases hs : (layerSegments l₀ (j + 1))[s]? with _ | τ
      · have hge := List.getElem?_eq_none_iff.1 hs
        rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
          simpa [T, layerThrough, segmentCount_eq l₀ (j + 1)] using hge
      · obtain ⟨k', -⟩ := getElem?_layerThrough (hC true) (hA' true) hs
        obtain ⟨k, -⟩ := getElem?_layerThrough (hC false) (hA' false) hs
        rw [eC true] at k'
        rw [eT, eT, k, k']
        have hQ : ∀ Q, (τ.tail = Q ∨ τ.head = Q) →
            upperWords W j σ σ' cd true Q = upperWords W j σ σ' cd false Q := fun Q hQ => by
          have hno : ¬(σ'.tail = Q ∨ σ'.head = Q) := fun hσQ => by
            rcases ((isEnd_layerSegments hs).1 Q).1 hQ with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩ <;>
              rcases ((isEnd_layerSegments hσ').1 Q).1 hσQ with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;>
              first
                | omega
                | exact hne (Option.some_injective _ (q₂.symm.trans p₂))
          have : W false true Q = W false false Q := (h.words_upper false Q
            (fun e => hno (Or.inl e.symm)) fun e => hno (Or.inr e.symm)).symm
          have nh : σ'.head ≠ Q := fun e => hno (Or.inr e)
          simp [upperWords, nh, this]
        rw [hQ _ (Or.inl rfl), hQ _ (Or.inr rfl)]

end FoamCat
