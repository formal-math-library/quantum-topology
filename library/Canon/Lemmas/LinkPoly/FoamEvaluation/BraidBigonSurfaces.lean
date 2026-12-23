/-
The surfaces of coloured split and merge foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepSides
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkSurfaces

/-!
# Surfaces of split and merge

A step read backwards has the legs of the step.  Along either cycle of a bigon the signed presence
of a pigment, or the difference of two, is constant on each side, so it changes at most at four
corners.  The surfaces of one pigment of a coloured split or merge have Euler characteristic zero,
and so have those of two pigments unless they are the two colours of the bigon, when it is one.

* `GlFoam.IsCycleStep.two_mul_eulerChar_symm`: surfaces of a step read backwards.
* `GlFoam.BraidDrawing.IsBigon.eulerChar_splitFoam`,
  `GlFoam.BraidDrawing.IsBigon.eulerChar_mergeFoam`: the surfaces.
-/

namespace GlFoam

open Triangulation

section Turns

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}

open Classical in
/-- **The surfaces of a step read backwards**, by the legs in the web above. -/
theorem IsCycleStep.two_mul_eulerChar_symm {left : Bool} (h : IsCycleStep Γ Γ' m P left)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (c : Colouring N h.symm.foam) :
    (∀ i, 2 * eulerChar (h.symm.slab D).vertex (c.monochrome i) =
      if i ∈ c.1 h.symm.membraneFacet then
        2 - ((Finset.univ.filter fun k =>
          turnFlow Γ ((h.symm.slab D).topPigments c) P i k ≠ 0).card : ℤ)
      else 0) ∧
    ∀ i j, 2 * eulerChar (h.symm.slab D).vertex (c.bichrome i j) =
      if (i ∈ c.1 h.symm.membraneFacet ↔ j ∈ c.1 h.symm.membraneFacet) then 0 else
        2 - ((Finset.univ.filter fun k =>
          turnFlow Γ ((h.symm.slab D).topPigments c) P i k ≠
            turnFlow Γ ((h.symm.slab D).topPigments c) P j k).card : ℤ) := by
  have e : ∀ i k, turnFlow Γ' ((h.symm.slab D).bottomPigments c) (P ∘ Fin.rev) i k =
      turnFlow Γ ((h.symm.slab D).topPigments c) P i k.rev := fun i k => by
    rw [← turnFlow_step h.symm.injective h.three_le (h.symm.isPigmentStep D c) i k]
    exact turnFlow_rev (S := ∅) h.injective h.three_le (fun j p q => by simp) i k
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [h.symm.two_mul_eulerChar_monochrome D c i]
    refine if_congr Iff.rfl (congrArg (fun t : ℕ => 2 - (t : ℤ)) ?_) rfl
    exact Finset.card_equiv Fin.revPerm fun k => by simp [e]
  · rw [h.symm.two_mul_eulerChar_bichrome D c i j]
    refine if_congr Iff.rfl rfl (congrArg (fun t : ℕ => 2 - (t : ℤ)) ?_)
    exact Finset.card_equiv Fin.revPerm fun k => by simp [e]

end Turns

/-- A block of the closing value counts like that value. -/
theorem changesFrom_append_block {α : Type*} [DecidableEq α] (A : α) :
    ∀ (B : α) (M R : List α), (∀ x ∈ R, x = A) → R ≠ [] →
      changesFrom B (M ++ R) = changesFrom B (M ++ [A])
  | B, [], R, hR, hne => by
    have := changesFrom_append_const B A R [] hR hne
    simpa [changesFrom] using this
  | B, x :: M, R, hR, hne => by
    simp only [List.cons_append, changesFrom, changesFrom_append_block A x M R hR hne]

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

open Classical in
/-- The signed presence of a pigment on a step. -/
noncomputable def stepPigment (κ : (diagram w).Piece → Finset (Fin N)) (i : Fin N)
    (s : (diagram w).Piece × Bool) : ℤ :=
  (bif s.2 then 1 else -1) * if i ∈ κ s.1 then 1 else 0

open Classical in
/-- Round a closed walk the legs of a coloured resolution are the changes of the signed presence. -/
theorem turnFlow_toColouring {t : (diagram w).State} (a : LevelColouring w N t)
    {l : List ((diagram w).Piece × Bool)}
    (hclosed : ∀ j, (diagram w).stepEnd (walkOf w c l j) =
      (diagram w).stepStart (walkOf w c l (j + 1)))
    (hvalid : ∀ j, (diagram w).IsValidPiece (walkOf w c l j).1) (i : Fin N)
    (k : Fin (l.length + 1)) :
    turnFlow ((diagram w).resolution t) (levelColouringEquiv w N t a).1
        (fun j => (diagram w).stepStart (walkOf w c l j)) i k =
      stepPigment (pieceColour w N t a.1) i (walkOf w c l (k - 1)) -
        stepPigment (pieceColour w N t a.1) i (walkOf w c l k) := by
  have hfl : ∀ j, ((diagram w).resolution t).pigmentFlow (levelColouringEquiv w N t a).1 i
      ((diagram w).stepStart (walkOf w c l j)) ((diagram w).stepEnd (walkOf w c l j)) =
        stepPigment (pieceColour w N t a.1) i (walkOf w c l j) := by
    intro j
    have e : ((diagram w).resolution t).pigmentFlow (levelColouringEquiv w N t a).1 i
        ((diagram w).pieceTail (walkOf w c l j).1) ((diagram w).pieceHead (walkOf w c l j).1) =
          if i ∈ pieceColour w N t a.1 (walkOf w c l j).1 then 1 else 0 := by
      refine (DrawnDiagram.pigmentFlow_pieceWeb ((diagram w).isThinning_pieceThickness t)
        (levelColouringEquiv w N t a).1 i _ _).trans ?_
      show (∑ x, _) = _
      rw [show (diagram w).webColour ((diagram w).pieceThickness t)
        (levelColouringEquiv w N t a).1 = pieceColour w N t a.1 from webColour_toColouring a]
      exact (diagram w).sum_pieceSign (f := fun x => if i ∈ pieceColour w N t a.1 x then 1 else 0)
        (fun x hx => if_neg fun hi => hx ((diagram w).isValidPiece_of_present
          (thickness_ne_zero_of_mem (isPieceColouring_pieceColour a.2).card hi))) (hvalid j)
    simp only [DrawnDiagram.stepStart, DrawnDiagram.stepEnd, stepPigment]
    cases (walkOf w c l j).2
    · simp only [cond_false]
      rw [PlaneWeb.pigmentFlow_swap, e]
      ring
    · simp only [cond_true, one_mul]
      exact e
  have e₀ := hclosed (k - 1)
  rw [sub_add_cancel] at e₀
  rw [turnFlow, ← hfl, ← hfl, e₀, hclosed k]

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The two cycles close up on pieces that can be present. -/
theorem closed_walks :
    (∀ j, (diagram w).stepEnd (walkOf w c (moveSteps w c c') j) =
        (diagram w).stepStart (walkOf w c (moveSteps w c c') (j + 1)) ∧
      (diagram w).IsValidPiece (walkOf w c (moveSteps w c c') j).1) ∧
    ∀ j, (diagram w).stepEnd (walkOf w c (digonSteps w c c') j) =
        (diagram w).stepStart (walkOf w c (digonSteps w c c') (j + 1)) ∧
      (diagram w).IsValidPiece (walkOf w c (digonSteps w c c') j).1 := by
  have hS : ∀ z, (fun _ => False) z →
      (diagram w).pieceThickness r z ≠ 0 ∨ (diagram w).pieceThickness r' z ≠ 0 :=
    fun _ => False.elim
  have valid : ∀ l : List ((diagram w).Piece × Bool), (∀ s ∈ l, ∃ k, s.1 = ladderPiece w c' k) →
      ∀ j, (diagram w).IsValidPiece (walkOf w c (roundSteps w c c' l) j).1 := by
    intro l hl j
    have hlad : ∀ d k, (diagram w).IsValidPiece (ladderPiece w d k) :=
      fun d k e he => absurd he (ladderPiece_ne_inl w d k e)
    simp only [walkOf]
    rcases List.mem_cons.1 (List.get_mem ((ladderPiece w c 5, false) :: roundSteps w c c' l) j)
      with e | e
    · rw [e]
      exact hlad c 5
    rcases mem_roundSteps.1 e with ⟨-, e⟩ | e | ⟨-, e⟩
    · exact (diagram w).isValidPiece_of_present (r := r)
        (by rw [h.thickness_side (.inl rfl) (.inl e)]; exact one_ne_zero)
    · obtain ⟨k, hk⟩ := hl _ e
      exact hk ▸ hlad c' k
    · exact (diagram w).isValidPiece_of_present (r := r)
        (by rw [h.thickness_side (.inl rfl) (.inr e)]; exact one_ne_zero)
  exact ⟨fun j => ⟨(isChain_cyclic (h.isChain_round hS (clear_first _)
      (h.chain_move _ fun _ => False.elim) (h.clear_last _ hS)) j).1,
      valid _ (by simp) j⟩,
    fun j => ⟨(isChain_cyclic (h.isChain_round hS (clear_first _)
      (h.chain_digon _ fun _ => False.elim) (h.clear_last _ hS)) j).1,
      valid _ (by simp) j⟩⟩

omit h in
open Classical in
/-- The changes round a walk with constant sides. -/
theorem card_changes (mid : List ((diagram w).Piece × Bool))
    (G : (diagram w).Piece × Bool → ℤ) {A B : ℤ} (h₅ : G (ladderPiece w c 5, false) = A)
    (hL : ∀ x ∈ leftSide w c c', G (x, true) = B)
    (hR : ∀ x ∈ rightSide w c c', G (x, false) = A) :
    (Finset.univ.filter fun k : Fin ((roundSteps w c c' mid).length + 1) =>
        G (walkOf w c (roundSteps w c c' mid) (k - 1)) ≠
          G (walkOf w c (roundSteps w c c' mid) k)).card =
      (if A ≠ B then 1 else 0) + changesFrom B (mid.map G ++ [A]) := by
  rw [card_changes_eq_cyclicChanges fun k => G (walkOf w c (roundSteps w c c' mid) k)]
  have e : (List.ofFn fun k => G (walkOf w c (roundSteps w c c' mid) k)) =
      (((ladderPiece w c 5, false) :: roundSteps w c c' mid).map G) := by
    refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
    simp [walkOf]
  rw [e]
  set X := (leftSide w c c').map fun x => G (x, true)
  set Y := (rightSide w c c').reverse.map fun x => G (x, false)
  have hX : ∀ x ∈ X, x = B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hL p hp
  have hY : ∀ x ∈ Y, x = A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hR p (List.mem_reverse.1 hp)
  have hYne : Y ≠ [] := by simp [Y, rightSide]
  have hl : ((ladderPiece w c 5, false) :: roundSteps w c c' mid).map G =
      A :: (X ++ (mid.map G ++ Y)) := by
    simp [roundSteps, h₅, X, Y, Function.comp_def]
  have hlast : (A :: (X ++ (mid.map G ++ Y))).getLast? = some A := by
    rw [← List.append_assoc, ← List.cons_append, List.getLast?_append_of_ne_nil _ hYne,
      List.getLast?_eq_some_getLast hYne, hY _ (List.getLast_mem hYne)]
  rw [hl]
  simp only [cyclicChanges, hlast, changesFrom, if_neg (not_not.2 rfl), zero_add,
    changesFrom_append_const A B X _ hX (by simp [X, leftSide]),
    changesFrom_append_block A B _ Y hY hYne]

open Classical in
/-- **The legs of the move.** -/
theorem card_turns_move (a : LevelColouring w N r) :
    let T := turnFlow ((diagram w).resolution r) (levelColouringEquiv w N r a).1
      fun j => (diagram w).stepStart (walkOf w c (moveSteps w c c') j)
    (Finset.univ.filter fun k => T (a.1 c.succ (lo w c)) k ≠ 0).card = 2 ∧
      ∀ i j, i ≠ j → (i = a.1 c.succ (lo w c) ∨ j = a.1 c.succ (lo w c)) →
        (Finset.univ.filter fun k => T i k ≠ T j k).card = 2 := by
  intro T
  set κ := pieceColour w N r a.1
  obtain ⟨hL, hR⟩ : (∀ x ∈ leftSide w c c', κ x = {a.1 c.succ (hi w c)}) ∧
      ∀ x ∈ rightSide w c c', κ x = {a.1 c.succ (lo w c)} :=
    ⟨fun x => (h.pieceColour_side (.inl rfl) a).1, fun x => (h.pieceColour_side (.inl rfl) a).2⟩
  have hne := h.ne_colours (.inl rfl) a
  have e5 : κ (ladderPiece w c 5) = {a.1 c.succ (lo w c)} := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.first]
  have e2 : κ (ladderPiece w c' 2) = {a.1 c.succ (hi w c)} := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.last, h.hi_eq,
      h.level_eq (.inl rfl) a (.inr rfl) (l := c'.castSucc) h.lt le_rfl]
  have e3 : κ (ladderPiece w c' 3) = {a.1 c.succ (lo w c)} := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.last, h.lo_eq,
      h.level_eq (.inl rfl) a (.inl rfl) (l := c'.castSucc) h.lt le_rfl]
  have e5' : κ (ladderPiece w c' 5) = ∅ := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.last]
  have hT : ∀ i k, T i k = stepPigment κ i (walkOf w c (moveSteps w c c') (k - 1)) -
      stepPigment κ i (walkOf w c (moveSteps w c c') k) := fun i k =>
    turnFlow_toColouring a (fun j => (h.closed_walks.1 j).1) (fun j => (h.closed_walks.1 j).2) i k
  simp only [hT]
  constructor
  · refine (congrArg Finset.card (Finset.filter_congr fun k _ => sub_ne_zero)).trans
      ((card_changes _ (stepPigment κ (a.1 c.succ (lo w c))) (A := -1) (B := 0) ?_
        (fun x hx => ?_) fun x hx => ?_).trans ?_)
    · simp [stepPigment, e5]
    · simp [stepPigment, hL x hx, hne]
    · simp [stepPigment, hR x hx]
    · simp [stepPigment, e2, e3, e5', hne, changesFrom]
  · intro i j hij hu
    have ed : ∀ k, (stepPigment κ i (walkOf w c (moveSteps w c c') (k - 1)) -
        stepPigment κ i (walkOf w c (moveSteps w c c') k) ≠
        stepPigment κ j (walkOf w c (moveSteps w c c') (k - 1)) -
          stepPigment κ j (walkOf w c (moveSteps w c c') k)) ↔
        (fun s => stepPigment κ i s - stepPigment κ j s) (walkOf w c (moveSteps w c c') (k - 1)) ≠
        (fun s => stepPigment κ i s - stepPigment κ j s) (walkOf w c (moveSteps w c c') k) :=
      fun k => ⟨fun e e' => e (by simp only at e'; linarith), fun e e' => e (by
        simp only; linarith)⟩
    refine (congrArg Finset.card (Finset.filter_congr fun k _ => ed k)).trans
      ((card_changes _ (fun s => stepPigment κ i s - stepPigment κ j s)
        (A := stepPigment κ i (ladderPiece w c 5, false) -
          stepPigment κ j (ladderPiece w c 5, false))
        (B := stepPigment κ i (ladderPiece w c' 2, true) -
          stepPigment κ j (ladderPiece w c' 2, true)) rfl
        (fun x hx => ?_) fun x hx => ?_).trans ?_)
    · simp [stepPigment, hL x hx, e2]
    · simp [stepPigment, hR x hx, e5]
    · rcases hu with rfl | rfl
      · by_cases hj : j = a.1 c.succ (hi w c) <;>
          simp [stepPigment, e2, e3, e5, e5', hne, hne.symm, hij.symm, hj, changesFrom]
      · by_cases hi' : i = a.1 c.succ (hi w c) <;>
          simp [stepPigment, e2, e3, e5, e5', hne, hne.symm, hij, hi', changesFrom]

open Classical in
/-- **The legs of the digon.** -/
theorem card_turns_digon (b : LevelColouring w N r') :
    let T := turnFlow ((diagram w).resolution r') (levelColouringEquiv w N r' b).1
      fun j => (diagram w).stepStart (walkOf w c (digonSteps w c c') j)
    (Finset.univ.filter fun k => T (b.1 c.succ (lo w c)) k ≠ 0).card = 2 ∧
      ∀ i j, i ≠ j → (i = b.1 c.succ (lo w c) ∨ j = b.1 c.succ (lo w c)) →
        (Finset.univ.filter fun k => T i k ≠ T j k).card =
          if i = b.1 c.succ (hi w c) ∨ j = b.1 c.succ (hi w c) then 0 else 2 := by
  intro T
  set κ := pieceColour w N r' b.1
  obtain ⟨hL, hR⟩ : (∀ x ∈ leftSide w c c', κ x = {b.1 c.succ (hi w c)}) ∧
      ∀ x ∈ rightSide w c c', κ x = {b.1 c.succ (lo w c)} :=
    ⟨fun x => (h.pieceColour_side (.inr rfl) b).1, fun x => (h.pieceColour_side (.inr rfl) b).2⟩
  have hne := h.ne_colours (.inr rfl) b
  have e5 : κ (ladderPiece w c 5) = {b.1 c.succ (lo w c)} := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.first']
  have e4 : κ (ladderPiece w c' 4) = {b.1 c.succ (lo w c)} := by
    simp [κ, pieceColour, ladderPiece, ladderColour, h.last', h.lo_eq,
      h.level_eq (.inr rfl) b (.inl rfl) (l := c'.castSucc) h.lt le_rfl]
  have e7 : κ (ladderPiece w c 7) = {b.1 c.succ (hi w c)} := hL _ (mem_leftSide.2 (.inl rfl))
  have hT : ∀ i k, T i k = stepPigment κ i (walkOf w c (digonSteps w c c') (k - 1)) -
      stepPigment κ i (walkOf w c (digonSteps w c c') k) := fun i k =>
    turnFlow_toColouring b (fun j => (h.closed_walks.2 j).1) (fun j => (h.closed_walks.2 j).2) i k
  simp only [hT]
  constructor
  · refine (congrArg Finset.card (Finset.filter_congr fun k _ => sub_ne_zero)).trans
      ((card_changes _ (stepPigment κ (b.1 c.succ (lo w c))) (A := -1) (B := 0) ?_
        (fun x hx => ?_) fun x hx => ?_).trans ?_)
    · simp [stepPigment, e5]
    · simp [stepPigment, hL x hx, hne]
    · simp [stepPigment, hR x hx]
    · simp [stepPigment, e4, changesFrom]
  · intro i j hij hu
    have ed : ∀ k, (stepPigment κ i (walkOf w c (digonSteps w c c') (k - 1)) -
        stepPigment κ i (walkOf w c (digonSteps w c c') k) ≠
        stepPigment κ j (walkOf w c (digonSteps w c c') (k - 1)) -
          stepPigment κ j (walkOf w c (digonSteps w c c') k)) ↔
        (fun s => stepPigment κ i s - stepPigment κ j s) (walkOf w c (digonSteps w c c') (k - 1)) ≠
        (fun s => stepPigment κ i s - stepPigment κ j s) (walkOf w c (digonSteps w c c') k) :=
      fun k => ⟨fun e e' => e (by simp only at e'; linarith), fun e e' => e (by
        simp only; linarith)⟩
    refine (congrArg Finset.card (Finset.filter_congr fun k _ => ed k)).trans
      ((card_changes _ (fun s => stepPigment κ i s - stepPigment κ j s)
        (A := stepPigment κ i (ladderPiece w c 5, false) -
          stepPigment κ j (ladderPiece w c 5, false))
        (B := stepPigment κ i (ladderPiece w c 7, true) -
          stepPigment κ j (ladderPiece w c 7, true)) rfl
        (fun x hx => ?_) fun x hx => ?_).trans ?_)
    · simp [stepPigment, hL x hx, e7]
    · simp [stepPigment, hR x hx, e5]
    · rcases hu with rfl | rfl
      · by_cases hj : j = b.1 c.succ (hi w c) <;>
          simp [stepPigment, e4, e5, e7, hne, hne.symm, hij.symm, hj, changesFrom]
      · by_cases hi' : i = b.1 c.succ (hi w c) <;>
          simp [stepPigment, e4, e5, e7, hne, hne.symm, hij, hi', changesFrom]

open Classical in
/-- The surfaces of the move. -/
theorem eulerChar_move (a : LevelColouring w N r) (y : Colouring N h.isCycleStep_move.foam)
    (hb : (h.isCycleStep_move.slab 1).bottomPigments y = (levelColouringEquiv w N r a).1)
    (hS : y.1 h.isCycleStep_move.membraneFacet = {a.1 c.succ (lo w c)}) :
    (∀ i, eulerChar (h.isCycleStep_move.slab 1).vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar (h.isCycleStep_move.slab 1).vertex (y.bichrome i j) = 0 := by
  obtain ⟨tm, tmj⟩ := h.card_turns_move a
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have l := h.isCycleStep_move.two_mul_eulerChar_monochrome 1 y i
    rw [hS] at l
    by_cases hi' : i = a.1 c.succ (lo w c)
    · subst hi'
      erw [if_pos (Finset.mem_singleton_self _), hb, tm] at l
      push_cast at l
      linarith
    · rw [if_neg (mt Finset.mem_singleton.1 hi')] at l
      linarith
  · have l := h.isCycleStep_move.two_mul_eulerChar_bichrome 1 y i j
    rw [hS] at l
    simp only [Finset.mem_singleton] at l
    by_cases hi' : i = a.1 c.succ (lo w c) ↔ j = a.1 c.succ (lo w c)
    · rw [if_pos hi'] at l
      linarith
    · erw [if_neg hi', hb, tmj i j hij (by tauto)] at l
      push_cast at l
      linarith

open Classical in
/-- The surfaces of the move backwards. -/
theorem eulerChar_move_symm (a : LevelColouring w N r)
    (y : Colouring N h.isCycleStep_move.symm.foam)
    (ht : (h.isCycleStep_move.symm.slab 1).topPigments y = (levelColouringEquiv w N r a).1)
    (hS : y.1 h.isCycleStep_move.symm.membraneFacet = {a.1 c.succ (lo w c)}) :
    (∀ i, eulerChar (h.isCycleStep_move.symm.slab 1).vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar (h.isCycleStep_move.symm.slab 1).vertex (y.bichrome i j) = 0 := by
  obtain ⟨tm, tmj⟩ := h.card_turns_move a
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have l := (h.isCycleStep_move.two_mul_eulerChar_symm 1 y).1 i
    rw [hS] at l
    by_cases hi' : i = a.1 c.succ (lo w c)
    · subst hi'
      erw [if_pos (Finset.mem_singleton_self _), ht, tm] at l
      push_cast at l
      linarith
    · rw [if_neg (mt Finset.mem_singleton.1 hi')] at l
      linarith
  · have l := (h.isCycleStep_move.two_mul_eulerChar_symm 1 y).2 i j
    rw [hS] at l
    simp only [Finset.mem_singleton] at l
    by_cases hi' : i = a.1 c.succ (lo w c) ↔ j = a.1 c.succ (lo w c)
    · rw [if_pos hi'] at l
      linarith
    · erw [if_neg hi', ht, tmj i j hij (by tauto)] at l
      push_cast at l
      linarith


open Classical in
/-- The indicator of the two colours of the bigon from the legs. -/
theorem eq_pair_indicator (b : LevelColouring w N r') {i j : Fin N} {x : ℤ} (hij : i ≠ j)
    (hx : 2 * x = if (i = b.1 c.succ (lo w c) ↔ j = b.1 c.succ (lo w c)) then 0 else
      2 - ((if i = b.1 c.succ (hi w c) ∨ j = b.1 c.succ (hi w c) then 0 else 2 : ℕ) : ℤ)) :
    x = if i = b.1 c.succ (lo w c) ∧ j = b.1 c.succ (hi w c) ∨
          i = b.1 c.succ (hi w c) ∧ j = b.1 c.succ (lo w c) then 1 else 0 := by
  have hne := h.ne_colours (.inr rfl) b
  split_ifs at hx with hu hv
  · rw [if_neg (by rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> subst e e' <;> simp_all)]
    linarith
  · rw [if_pos (by rcases hv with e | e <;> subst e <;> simp_all [hne.symm])]
    push_cast at hx
    linarith
  · rw [if_neg (by tauto)]
    push_cast at hx
    linarith

open Classical in
/-- The surfaces of the digon. -/
theorem eulerChar_digon (b : LevelColouring w N r') (y : Colouring N h.isCycleStep_digon.foam)
    (hb : (h.isCycleStep_digon.slab 1).bottomPigments y = (levelColouringEquiv w N r' b).1)
    (hS : y.1 h.isCycleStep_digon.membraneFacet = {b.1 c.succ (lo w c)}) :
    (∀ i, eulerChar (h.isCycleStep_digon.slab 1).vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar (h.isCycleStep_digon.slab 1).vertex (y.bichrome i j) =
        if i = b.1 c.succ (lo w c) ∧ j = b.1 c.succ (hi w c) ∨
          i = b.1 c.succ (hi w c) ∧ j = b.1 c.succ (lo w c) then 1 else 0 := by
  obtain ⟨td, tdj⟩ := h.card_turns_digon b
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have l := h.isCycleStep_digon.two_mul_eulerChar_monochrome 1 y i
    rw [hS] at l
    by_cases hi' : i = b.1 c.succ (lo w c)
    · subst hi'
      erw [if_pos (Finset.mem_singleton_self _), hb, td] at l
      push_cast at l
      linarith
    · rw [if_neg (mt Finset.mem_singleton.1 hi')] at l
      linarith
  · have l := h.isCycleStep_digon.two_mul_eulerChar_bichrome 1 y i j
    rw [hS] at l
    simp only [Finset.mem_singleton] at l
    by_cases hi' : i = b.1 c.succ (lo w c) ↔ j = b.1 c.succ (lo w c)
    · refine h.eq_pair_indicator b hij ?_
      rw [if_pos hi'] at l ⊢
      exact l
    · erw [if_neg hi', hb, tdj i j hij (by tauto)] at l
      refine h.eq_pair_indicator b hij ?_
      rw [if_neg hi']
      exact l

open Classical in
/-- The surfaces of the digon backwards. -/
theorem eulerChar_digon_symm (b : LevelColouring w N r')
    (y : Colouring N h.isCycleStep_digon.symm.foam)
    (ht : (h.isCycleStep_digon.symm.slab 1).topPigments y = (levelColouringEquiv w N r' b).1)
    (hS : y.1 h.isCycleStep_digon.symm.membraneFacet = {b.1 c.succ (lo w c)}) :
    (∀ i, eulerChar (h.isCycleStep_digon.symm.slab 1).vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar (h.isCycleStep_digon.symm.slab 1).vertex (y.bichrome i j) =
        if i = b.1 c.succ (lo w c) ∧ j = b.1 c.succ (hi w c) ∨
          i = b.1 c.succ (hi w c) ∧ j = b.1 c.succ (lo w c) then 1 else 0 := by
  obtain ⟨td, tdj⟩ := h.card_turns_digon b
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have l := (h.isCycleStep_digon.two_mul_eulerChar_symm 1 y).1 i
    rw [hS] at l
    by_cases hi' : i = b.1 c.succ (lo w c)
    · subst hi'
      erw [if_pos (Finset.mem_singleton_self _), ht, td] at l
      push_cast at l
      linarith
    · rw [if_neg (mt Finset.mem_singleton.1 hi')] at l
      linarith
  · have l := (h.isCycleStep_digon.two_mul_eulerChar_symm 1 y).2 i j
    rw [hS] at l
    simp only [Finset.mem_singleton] at l
    by_cases hi' : i = b.1 c.succ (lo w c) ↔ j = b.1 c.succ (lo w c)
    · refine h.eq_pair_indicator b hij ?_
      rw [if_pos hi'] at l ⊢
      exact l
    · erw [if_neg hi', ht, tdj i j hij (by tauto)] at l
      refine h.eq_pair_indicator b hij ?_
      rw [if_neg hi']
      exact l


/-- The membranes of a coloured split carry the colours on the right of the bigon. -/
theorem membranes_splitFoam (y : Colouring N h.splitFoam.toFoam) {a : LevelColouring w N r}
    {b : LevelColouring w N r'}
    (hb : h.splitFoam.bottomPigments y = (levelColouringEquiv w N r a).1)
    (ht : h.splitFoam.topPigments y = (levelColouringEquiv w N r' b).1) :
    ((h.isCycleStep_move.slab 1).lowerColouring (h.isCycleStep_digon.symm.slab 1) y).1
        h.isCycleStep_move.membraneFacet = {a.1 c.succ (lo w c)} ∧
      ((h.isCycleStep_move.slab 1).upperColouring (h.isCycleStep_digon.symm.slab 1) y).1
        h.isCycleStep_digon.symm.membraneFacet = {b.1 c.succ (lo w c)} := by
  set F := h.isCycleStep_move.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_digon.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  have eb := (SlabFoam.bottomPigments_stack F G y).symm.trans hb
  have et := (SlabFoam.topPigments_stack F G y).symm.trans ht
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1
    (h.isCycleStep_move.card_membrane (F.lowerColouring G y))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1
    (h.isCycleStep_digon.symm.card_membrane (F.upperColouring G y))
  have cp := (DrawnDiagram.isPigmentStep_iff ((diagram w).isThinning_pieceThickness r)
    h.isThinning_collapsed h.isCycleStep_move (a := p) _ _).1
    (hp ▸ h.isCycleStep_move.isPigmentStep 1 (F.lowerColouring G y))
  have cq := (DrawnDiagram.isPigmentStep_iff h.isThinning_collapsed
    ((diagram w).isThinning_pieceThickness r') h.isCycleStep_digon.symm (a := q) _ _).1
    (hq ▸ h.isCycleStep_digon.symm.isPigmentStep 1 (F.upperColouring G y))
  erw [eb, webColour_toColouring a] at cp
  erw [← F.topPigments_lowerColouring G y, et, webColour_toColouring b] at cq
  obtain ⟨ep, eq, -⟩ := h.eq_of_changes cp cq.symm
  exact ⟨ep ▸ hp, eq ▸ hq⟩

/-- The membranes of a coloured merge carry the colours on the right of the bigon. -/
theorem membranes_mergeFoam (y : Colouring N h.mergeFoam.toFoam) {a : LevelColouring w N r}
    {b : LevelColouring w N r'}
    (hb : h.mergeFoam.bottomPigments y = (levelColouringEquiv w N r' b).1)
    (ht : h.mergeFoam.topPigments y = (levelColouringEquiv w N r a).1) :
    ((h.isCycleStep_digon.slab 1).lowerColouring (h.isCycleStep_move.symm.slab 1) y).1
        h.isCycleStep_digon.membraneFacet = {b.1 c.succ (lo w c)} ∧
      ((h.isCycleStep_digon.slab 1).upperColouring (h.isCycleStep_move.symm.slab 1) y).1
        h.isCycleStep_move.symm.membraneFacet = {a.1 c.succ (lo w c)} := by
  set F := h.isCycleStep_digon.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_move.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  have eb := (SlabFoam.bottomPigments_stack F G y).symm.trans hb
  have et := (SlabFoam.topPigments_stack F G y).symm.trans ht
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1
    (h.isCycleStep_digon.card_membrane (F.lowerColouring G y))
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1
    (h.isCycleStep_move.symm.card_membrane (F.upperColouring G y))
  have cq := (DrawnDiagram.isPigmentStep_iff ((diagram w).isThinning_pieceThickness r')
    h.isThinning_collapsed h.isCycleStep_digon (a := q) _ _).1
    (hq ▸ h.isCycleStep_digon.isPigmentStep 1 (F.lowerColouring G y))
  have cp := (DrawnDiagram.isPigmentStep_iff h.isThinning_collapsed
    ((diagram w).isThinning_pieceThickness r) h.isCycleStep_move.symm (a := p) _ _).1
    (hp ▸ h.isCycleStep_move.symm.isPigmentStep 1 (F.upperColouring G y))
  erw [eb, webColour_toColouring b] at cq
  erw [← F.topPigments_lowerColouring G y, et, webColour_toColouring a] at cp
  obtain ⟨ep, eq, -⟩ := h.eq_of_changes cp.symm cq
  exact ⟨eq ▸ hq, ep ▸ hp⟩

open Classical in
/-- The colours of the bigon are the same pair with an exchange or none. -/
theorem pair_bigonEquiv (a : LevelColouring w N r) (s : Bool) (i j : Fin N) :
    (i = (h.bigonEquiv (a, s)).1 c.succ (lo w c) ∧ j = (h.bigonEquiv (a, s)).1 c.succ (hi w c) ∨
      i = (h.bigonEquiv (a, s)).1 c.succ (hi w c) ∧ j = (h.bigonEquiv (a, s)).1 c.succ (lo w c)) ↔
    (i = a.1 c.succ (lo w c) ∧ j = a.1 c.succ (hi w c) ∨
      i = a.1 c.succ (hi w c) ∧ j = a.1 c.succ (lo w c)) := by
  obtain ⟨e₁, e₂⟩ := middleSwap_first h.lt s a.1
  simp only [bigonEquiv, Equiv.coe_fn_mk, e₁, e₂]
  cases s <;> simp only [cond_true, cond_false]
  exact ⟨fun e => by tauto, fun e => by tauto⟩

open Classical in
/-- **The surfaces of a coloured split.**  All have Euler characteristic zero, but that of the two
colours of the bigon, which has one. -/
theorem eulerChar_splitFoam (y : Colouring N h.splitFoam.toFoam) {a : LevelColouring w N r}
    {s : Bool} (hb : h.splitFoam.bottomPigments y = (levelColouringEquiv w N r a).1)
    (ht : h.splitFoam.topPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1) :
    (∀ i, eulerChar h.splitFoam.vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar h.splitFoam.vertex (y.bichrome i j) =
        if i = a.1 c.succ (lo w c) ∧ j = a.1 c.succ (hi w c) ∨
          i = a.1 c.succ (hi w c) ∧ j = a.1 c.succ (lo w c) then 1 else 0 := by
  set F := h.isCycleStep_move.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_digon.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  obtain ⟨hp, hq⟩ := h.membranes_splitFoam y hb ht
  obtain ⟨lm, lb⟩ := h.eulerChar_move a (F.lowerColouring G y)
    ((SlabFoam.bottomPigments_stack F G y).symm.trans hb) hp
  obtain ⟨um, ub⟩ := h.eulerChar_digon_symm (h.bigonEquiv (a, s)) (F.upperColouring G y)
    ((SlabFoam.topPigments_stack F G y).symm.trans ht) hq
  have hmid := F.isColouring_topPigments (F.lowerColouring G y)
  refine ⟨fun i => (F.eulerChar_monochrome_stack G y i).trans ?_,
    fun i j hij => (F.eulerChar_bichrome_stack G y i j).trans ?_⟩
  · exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) (lm i) (um i))
      (PlaneWeb.IsColouring.eulerOf_monochrome hmid i)).trans (by norm_num)
  · refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (lb i j hij) (ub i j hij))
      (PlaneWeb.eulerOf_bichrome hmid i j)).trans ?_
    simp only [zero_add, sub_zero]
    exact if_congr (h.pair_bigonEquiv a s i j) rfl rfl

open Classical in
/-- **The surfaces of a coloured merge.**  All have Euler characteristic zero, but that of the two
colours of the bigon, which has one. -/
theorem eulerChar_mergeFoam (y : Colouring N h.mergeFoam.toFoam) {a : LevelColouring w N r}
    {s : Bool}
    (hb : h.mergeFoam.bottomPigments y = (levelColouringEquiv w N r' (h.bigonEquiv (a, s))).1)
    (ht : h.mergeFoam.topPigments y = (levelColouringEquiv w N r a).1) :
    (∀ i, eulerChar h.mergeFoam.vertex (y.monochrome i) = 0) ∧
      ∀ i j, i ≠ j → eulerChar h.mergeFoam.vertex (y.bichrome i j) =
        if i = a.1 c.succ (lo w c) ∧ j = a.1 c.succ (hi w c) ∨
          i = a.1 c.succ (hi w c) ∧ j = a.1 c.succ (lo w c) then 1 else 0 := by
  set F := h.isCycleStep_digon.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  set G := h.isCycleStep_move.symm.slab (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
  obtain ⟨hq, hp⟩ := h.membranes_mergeFoam y hb ht
  obtain ⟨lm, lb⟩ := h.eulerChar_digon (h.bigonEquiv (a, s)) (F.lowerColouring G y)
    ((SlabFoam.bottomPigments_stack F G y).symm.trans hb) hq
  obtain ⟨um, ub⟩ := h.eulerChar_move_symm a (F.upperColouring G y)
    ((SlabFoam.topPigments_stack F G y).symm.trans ht) hp
  have hmid := F.isColouring_topPigments (F.lowerColouring G y)
  refine ⟨fun i => (F.eulerChar_monochrome_stack G y i).trans ?_,
    fun i j hij => (F.eulerChar_bichrome_stack G y i j).trans ?_⟩
  · exact (congrArg₂ (· - ·) (congrArg₂ (· + ·) (lm i) (um i))
      (PlaneWeb.IsColouring.eulerOf_monochrome hmid i)).trans (by norm_num)
  · refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (lb i j hij) (ub i j hij))
      (PlaneWeb.eulerOf_bichrome hmid i j)).trans ?_
    simp only [add_zero, sub_zero]
    exact if_congr (h.pair_bigonEquiv a s i j) rfl rfl

end IsBigon

end BraidDrawing

end GlFoam
