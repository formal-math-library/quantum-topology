/-
Words side by side slide through a cabled layer.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockSteps
import Canon.Lemmas.FoamCategories.Kirby.States.TurnedWord

/-!
# Blocks of a layer between words side by side

Crossingless words side by side above a cabled crossing go below it, and above a cabled cup below
it but for the two on its legs.  So such a block is a planar word below crossings, and the two
words on the legs of a cup or cap are one word on one of them.

## Main definitions

* `FoamCat.IsCircleFree`: a word that moves to a planar word without circle below crossings.

## Main results

* `FoamCat.cross_form`, `FoamCat.cup_form`, `FoamCat.cap_form`: the forms of blocks.
* `FoamCat.nestedCups_sidePair`, `FoamCat.sidePair_nestedCaps`: both legs as one.
* `FoamCat.IsCircleFree.isStepWord`: maps between equal circle free words.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

/-- The word moves to caps followed by cups, below crossings. -/
def IsCircleFree (n : ℕ) (w : List PlanarPiece) : Prop :=
  ∃ u v, IsCapsCups n u ∧ IsCrossingWord (wordAfter n u) v ∧ WordMove n w (u ++ v)

variable {n : ℕ} {w w' : List PlanarPiece}

theorem IsCircleFree.of_move (h : IsCircleFree n w) (e : WordMove n w' w) : IsCircleFree n w' :=
  let ⟨u, v, hu, hv, he⟩ := h
  ⟨u, v, hu, hv, e.trans he⟩

/-- Equal words without circle are a step of degree zero apart. -/
theorem IsCircleFree.isStepWord (k : Type) [CommRing k] (h : IsCircleFree n w)
    (e : WordMove n w' w) : IsStepWord k 0 n w w' :=
  let ⟨_, _, hu, hv, he⟩ := h
  isStepWord_refl hu hv he (e.trans he)

theorem isCrossingWord_nil (n : ℕ) : IsCrossingWord n [] := fun p hp => by simp at hp

/-! ### Through crossings -/

theorem grid_piece_right (o : Bool) {B : ℕ} {p : PlanarPiece} (hc : p.crossings = 0)
    (hf : p.place + p.ins ≤ B) (A : ℕ) :
    WordMove (A + B) (grid o A B ++ [p]) ([p.move A] ++ grid o A (p.after B)) := by
  rcases p with i | i | ⟨i, o'⟩
  · simp only [place, ins] at hf
    simpa [turnback, PlanarPiece.after] using
      grid_turnback_right (o := o) (Or.inr (Or.inl ⟨rfl, hf⟩) : IsTurnback i B (B + 2)) A
  · simp only [place, ins] at hf
    obtain ⟨m, rfl⟩ : ∃ m, B = m + 2 := ⟨B - 2, by omega⟩
    simpa [turnback, PlanarPiece.after, show m ≠ m + 2 + 2 by omega] using
      grid_turnback_right (o := o) (Or.inr (Or.inr ⟨rfl, by omega⟩) : IsTurnback i (m + 2) m) A
  · simp [PlanarPiece.crossings] at hc

theorem grid_piece_left (o : Bool) {A : ℕ} {p : PlanarPiece} (hc : p.crossings = 0)
    (hf : p.place + p.ins ≤ A) (B : ℕ) :
    WordMove (A + B) (grid o A B ++ [p.move B]) ([p] ++ grid o (p.after A) B) := by
  rcases p with i | i | ⟨i, o'⟩
  · simp only [place, ins] at hf
    exact grid_cup_left o B hf
  · simp only [place, ins] at hf
    obtain ⟨m, rfl⟩ : ∃ m, A = m + 2 := ⟨A - 2, by omega⟩
    simpa [PlanarPiece.after] using grid_cap_left o B (A := m) (a := i) (by omega)
  · simp [PlanarPiece.crossings] at hc

/-- A word on the crossed bundle passes the grid. -/
theorem grid_word_right (o : Bool) (A : ℕ) : ∀ {B : ℕ} {w : List PlanarPiece}, Fits B w →
    wordCrossings w = 0 → WordMove (A + B) (grid o A B ++ w)
      (w.map (PlanarPiece.move A) ++ grid o A (wordAfter B w))
  | B, [], _, _ => by simpa [wordAfter] using WordMove.refl _ _
  | B, p :: w, h, hc => by
    simp only [wordCrossings_cons, Nat.add_eq_zero_iff] at hc
    obtain ⟨hp, hw⟩ := h
    have h₁ := (grid_piece_right o hc.1 hp A).append w
    have h₂ : WordMove (A + B) ([p.move A] ++ (grid o A (p.after B) ++ w))
        ([p.move A] ++ (w.map (PlanarPiece.move A) ++ grid o A (wordAfter (p.after B) w))) := by
      refine WordMove.append_left ⟨by simp only [place_move, ins_move]; omega, trivial⟩ ?_
      simp only [wordAfter, after_move hp]
      exact grid_word_right o A hw hc.2
    simp only [List.append_assoc, List.map_cons, wordAfter, List.cons_append, List.nil_append]
      at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- A word on the crossing bundle passes the grid. -/
theorem grid_word_left (o : Bool) (B : ℕ) : ∀ {A : ℕ} {w : List PlanarPiece}, Fits A w →
    wordCrossings w = 0 → WordMove (A + B) (grid o A B ++ w.map (PlanarPiece.move B))
      (w ++ grid o (wordAfter A w) B)
  | A, [], _, _ => by simpa [wordAfter] using WordMove.refl _ _
  | A, p :: w, h, hc => by
    simp only [wordCrossings_cons, Nat.add_eq_zero_iff] at hc
    obtain ⟨hp, hw⟩ := h
    have h₁ := (grid_piece_left o hc.1 hp B).append (w.map (PlanarPiece.move B))
    have h₂ : WordMove (A + B) ([p] ++ (grid o (p.after A) B ++ w.map (PlanarPiece.move B)))
        ([p] ++ (w ++ grid o (wordAfter (p.after A) w) B)) := by
      refine WordMove.append_left ⟨by omega, trivial⟩ ?_
      simp only [wordAfter, after_pad hp]
      exact grid_word_left o B hw hc.2
    simp only [List.append_assoc, List.map_cons, wordAfter, List.cons_append, List.nil_append]
      at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- Two words above a grid go below it. -/
theorem grid_sideWord (o : Bool) {α β : ℕ} {u v : List PlanarPiece} (hu : Fits α u)
    (hv : Fits β v) (hcu : wordCrossings u = 0) (hcv : wordCrossings v = 0) :
    WordMove (α + β) (grid o α β ++ sideWord [(β, v), (α, u)])
      (sideWord [(α, u), (β, v)] ++ grid o (wordAfter α u) (wordAfter β v)) := by
  simp only [sideWord, List.map_nil, List.append_nil]
  have h₁ := (grid_word_right o α hv hcv).append (u.map (PlanarPiece.move (wordAfter β v)))
  have h₂ : WordMove (α + β)
      (v.map (PlanarPiece.move α) ++
        (grid o α (wordAfter β v) ++ u.map (PlanarPiece.move (wordAfter β v))))
      (v.map (PlanarPiece.move α) ++ (u ++ grid o (wordAfter α u) (wordAfter β v))) := by
    refine WordMove.append_left (hv.move α) ?_
    rw [hv.wordAfter_move]
    exact grid_word_left o _ hu hcu
  have h₃ := (WordMove.interchange hu hv).symm.append (grid o (wordAfter α u) (wordAfter β v))
  simp only [List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

variable {lA P Q P' Q' : List (ℕ × List PlanarPiece)}

theorem isSide_append (h : IsSide P) (h' : IsSide Q) : IsSide (P ++ Q) := fun p hp =>
  (List.mem_append.1 hp).elim (h p) (h' p)

theorem isSide_pair {a b : ℕ} {u v : List PlanarPiece} (hu : Fits a u) (hv : Fits b v) :
    IsSide [(a, u), (b, v)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

/-- **The form of the block of a crossing.** -/
theorem cross_form (o : Bool) {α β : ℕ} {u v : List PlanarPiece} (hA : IsSide lA)
    (hP : IsSide P') (hQ : IsSide Q') (hu : Fits α u) (hv : Fits β v)
    (hcu : wordCrossings u = 0) (hcv : wordCrossings v = 0)
    (e : sideBottoms (P' ++ [(α, u), (β, v)] ++ Q') = sideTops lA) :
    WordMove (sideBottoms lA).sum
      (sideWord lA ++ (grid o α β).map (PlanarPiece.move (sideBottoms P').sum) ++
        sideWord (P' ++ [(β, v), (α, u)] ++ Q'))
      (sideWord (stackPieces lA (P' ++ [(α, u), (β, v)] ++ Q')) ++
        (grid o (wordAfter α u) (wordAfter β v)).map (PlanarPiece.move (sideTops P').sum)) := by
  obtain ⟨f, f'⟩ := fits_sideWord hA
  have hT : IsSide [(α, u), (β, v)] := isSide_pair hu hv
  have hC : IsSide (P' ++ [(α, u), (β, v)] ++ Q') := isSide_append (isSide_append hP hT) hQ
  rw [List.append_assoc]
  refine (WordMove.append_left f ?_).trans
    ((WordMove.of_eq (List.append_assoc _ _ _).symm).trans ((sideWord_stack hA hC e).append _))
  obtain ⟨p, p'⟩ := fits_sideWord hP
  obtain ⟨q, -⟩ := fits_sideWord hQ
  obtain ⟨t, t'⟩ := fits_sideWord hT
  rw [f', ← e, List.append_assoc P', List.append_assoc P', sideWord_append, sideWord_append,
    sideWord_append P', sideWord_append [(α, u), (β, v)]]
  have ht : (sideBottoms [(α, u), (β, v)]).sum = α + β := by simp
  have ht' : (sideTops [(α, u), (β, v)]).sum = wordAfter α u + wordAfter β v := by simp
  have ht'' : (sideTops [(β, v), (α, u)]).sum = wordAfter α u + wordAfter β v := by
    simp [Nat.add_comm]
  rw [ht', ht'', show (sideBottoms (P' ++ ([(α, u), (β, v)] ++ Q'))).sum =
    (sideBottoms P').sum + (α + β) + (sideBottoms Q').sum by simp [Nat.add_assoc]]
  exact slide_middle p p' q (fits_grid o α β).1 (ht ▸ t) (ht ▸ ht' ▸ t') (fits_grid o _ _).1
    (fits_grid o _ _).2 (grid_sideWord o hu hv hcu hcv)

/-- **The form of the block of a cup.** -/
theorem cup_form {μ : ℕ} {u v : List PlanarPiece} (hA : IsSide lA)
    (hP : IsSide P') (hQ : IsSide Q') (hu : Fits μ u) (hv : Fits μ v)
    (e : sideBottoms (P' ++ Q') = sideTops lA) :
    WordMove (sideBottoms lA).sum
      (sideWord lA ++ (nestedCups μ).map (PlanarPiece.move (sideBottoms P').sum) ++
        sideWord (P' ++ [(μ, u), (μ, v)] ++ Q'))
      (sideWord (stackPieces lA (P' ++ Q')) ++
        (nestedCups μ ++ sideWord [(μ, u), (μ, v)]).map
          (PlanarPiece.move (sideTops P').sum)) := by
  obtain ⟨f, f'⟩ := fits_sideWord hA
  have hT : IsSide [(μ, u), (μ, v)] := isSide_pair hu hv
  have hC : IsSide (P' ++ Q') := isSide_append hP hQ
  rw [List.append_assoc]
  refine (WordMove.append_left f ?_).trans
    ((WordMove.of_eq (List.append_assoc _ _ _).symm).trans ((sideWord_stack hA hC e).append _))
  obtain ⟨p, p'⟩ := fits_sideWord hP
  obtain ⟨q, -⟩ := fits_sideWord hQ
  obtain ⟨t, t'⟩ := fits_sideWord hT
  obtain ⟨c, c'⟩ := fits_nestedCups μ
  rw [f', ← e, List.append_assoc P', sideWord_append, sideWord_append [(μ, u), (μ, v)],
    sideWord_append P' Q', show (sideBottoms (P' ++ Q')).sum =
      (sideBottoms P').sum + 0 + (sideBottoms Q').sum by simp]
  have ht : (sideBottoms [(μ, u), (μ, v)]).sum = 2 * μ := by simp [Nat.two_mul]
  have hW : Fits 0 (nestedCups μ ++ sideWord [(μ, u), (μ, v)]) :=
    fits_append.2 ⟨c, by rwa [c', ← ht]⟩
  have hW' : wordAfter 0 (nestedCups μ ++ sideWord [(μ, u), (μ, v)]) =
      (sideTops [(μ, u), (μ, v)]).sum := by
    rw [wordAfter_append, c', ← ht, t']
  simpa using slide_middle (T' := []) (m₂ := 0) p p' q c trivial rfl hW hW' (WordMove.refl _ _)

/-- **The form of the block of a cap.** -/
theorem cap_form {μ a b : ℕ} {u v : List PlanarPiece} (hC : IsSide lA)
    (hP : IsSide P) (hQ : IsSide Q) (hu : Fits a u) (hv : Fits b v) (hu' : wordAfter a u = μ)
    (hv' : wordAfter b v = μ) (e : sideBottoms lA = sideTops (P ++ Q)) :
    WordMove (sideBottoms (P ++ [(a, u), (b, v)] ++ Q)).sum
      (sideWord (P ++ [(a, u), (b, v)] ++ Q) ++
        (nestedCaps μ).map (PlanarPiece.move (sideTops P).sum) ++ sideWord lA)
      ((sideWord [(a, u), (b, v)] ++ nestedCaps μ).map (PlanarPiece.move (sideBottoms P).sum) ++
        sideWord (stackPieces (P ++ Q) lA)) := by
  have hT : IsSide [(a, u), (b, v)] := isSide_pair hu hv
  have hPQ : IsSide (P ++ Q) := isSide_append hP hQ
  obtain ⟨p, p'⟩ := fits_sideWord hP
  obtain ⟨q, -⟩ := fits_sideWord hQ
  obtain ⟨t, t'⟩ := fits_sideWord hT
  obtain ⟨c, c'⟩ := fits_nestedCaps μ
  have ht : (sideBottoms [(a, u), (b, v)]).sum = a + b := by simp
  have ht' : (sideTops [(a, u), (b, v)]).sum = 2 * μ := by simp [hu', hv', Nat.two_mul]
  have hf : Fits (a + b) (sideWord [(a, u), (b, v)] ++ nestedCaps μ) :=
    fits_append.2 ⟨ht ▸ t, by rwa [← ht, t', ht']⟩
  have hf' : wordAfter (a + b) (sideWord [(a, u), (b, v)] ++ nestedCaps μ) = 0 := by
    rw [wordAfter_append, ← ht, t', ht', c']
  have hsum : (sideBottoms (P ++ [(a, u), (b, v)] ++ Q)).sum =
      (sideBottoms P).sum + (a + b) + (sideBottoms Q).sum := by simp [Nat.add_assoc]
  rw [hsum]
  have h₁ := (slide_middle_top p p' q (ht ▸ t) (by rw [← ht, t', ht']) c c').append (sideWord lA)
  rw [← sideWord_append, List.append_assoc] at h₁
  rw [List.append_assoc P, sideWord_append, sideWord_append [(a, u), (b, v)], ht']
  refine (WordMove.of_eq (List.append_assoc _ _ _)).trans (h₁.trans ?_)
  rw [List.append_assoc]
  refine WordMove.append_left ((hf.move _).pad _) ?_
  rw [(hf.move _).wordAfter_pad, hf.wordAfter_move, hf', Nat.add_zero]
  have h₂ := sideWord_stack hPQ hC e
  rwa [sideBottoms, List.map_append, List.sum_append] at h₂

/-! ### Words on the legs -/

/-- Words on both legs of nested cups as one word on the left legs. -/
theorem nestedCups_sidePair {μ : ℕ} {u v : List PlanarPiece} (hu : Fits μ u) (hv : Fits μ v)
    (hcv : wordCrossings v = 0) :
    WordMove 0 (nestedCups μ ++ sideWord [(μ, u), (μ, v)])
      (nestedCups (wordAfter μ v) ++ (turnWord μ v ++ u)) := by
  obtain ⟨f, f', fc⟩ := fits_turnWord hv
  obtain ⟨c, c'⟩ := fits_nestedCups μ
  have e := nestedCups_turnWord f (fc.trans hcv)
  rw [f', turnWord_turnWord hv] at e
  simp only [sideWord, List.map_nil, List.append_nil]
  have h₁ : WordMove 0 (nestedCups μ ++ (u ++ v.map (PlanarPiece.move (wordAfter μ u))))
      (nestedCups μ ++ (v.map (PlanarPiece.move μ) ++ u)) := by
    refine WordMove.append_left c ?_
    rw [c', Nat.two_mul]
    exact WordMove.interchange hu hv
  refine h₁.trans ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact (e.symm).append u

/-- Words on both legs below nested caps as one word on the left legs. -/
theorem sidePair_nestedCaps {μ a b : ℕ} {u v : List PlanarPiece} (hu : Fits a u) (hv : Fits b v)
    (hu' : wordAfter a u = μ) (hv' : wordAfter b v = μ) (hcv : wordCrossings v = 0) :
    WordMove (a + b) (sideWord [(a, u), (b, v)] ++ nestedCaps μ)
      ((u ++ turnWord b v) ++ nestedCaps b) := by
  obtain ⟨f, f', fc⟩ := fits_turnWord hv
  have e := turnWord_nestedCaps f (fc.trans hcv)
  rw [f', turnWord_turnWord hv, hv'] at e
  simp only [sideWord, List.map_nil, List.append_nil, List.append_assoc]
  refine WordMove.append_left (hu.pad b) ?_
  rw [hu.wordAfter_pad, hu']
  exact e.symm

end FoamCat
