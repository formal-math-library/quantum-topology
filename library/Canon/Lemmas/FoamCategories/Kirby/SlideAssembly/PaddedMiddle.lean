/-
A word on two bundles between two rows of words side by side.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStage
import Canon.Lemmas.FoamCategories.Kirby.States.SideWord

/-!
# A word on two neighbouring bundles

A word on two neighbouring straight bundles between two rows of words side by side moves to one
row, in which it is one of the pieces and the words of the other bundles are stacked.

## Main results

* `FoamCat.wordMove_paddedMiddle`: one row.
-/

namespace FoamCat

open PlanarPiece

variable {L₁ L₃ H₁ H₃ : List (ℕ × List PlanarPiece)} {a b a' b' : ℕ} {β : List PlanarPiece}

/-- Two straight bundles are one. -/
theorem sideWord_merge_straight (L₁ L₃ : List (ℕ × List PlanarPiece)) (a b : ℕ) :
    sideWord (L₁ ++ (a, []) :: (b, []) :: L₃) = sideWord (L₁ ++ (a + b, []) :: L₃) := by
  simp only [sideWord_append, sideWord, wordAfter, List.nil_append, List.map_map]
  refine congrArg (sideWord L₁ ++ ·) (List.map_congr_left fun p _ => ?_)
  cases p <;> simp [PlanarPiece.move, Nat.add_assoc]

/-- A word on two bundles among straight ones. -/
theorem sideWord_padded (M₁ M₃ : List ℕ) (n : ℕ) (β : List PlanarPiece) :
    sideWord (M₁.map (fun x => (x, [])) ++ (n, β) :: M₃.map fun x => (x, [])) =
      β.map (PlanarPiece.move M₁.sum) := by
  simp only [sideWord_append, sideWord, sideWord_straight, List.map_nil, List.append_nil,
    List.nil_append, sideTops, List.map_map, Function.comp_def, wordAfter, List.map_id']

/-- **Three rows as one row.** -/
theorem wordMove_paddedMiddle (hL₁ : IsSide L₁) (hL₃ : IsSide L₃) (hH₁ : IsSide H₁)
    (hH₃ : IsSide H₃) (e₁ : sideBottoms H₁ = sideTops L₁) (e₃ : sideBottoms H₃ = sideTops L₃)
    (hβ : Fits (a + b) β) (hβ' : wordAfter (a + b) β = a' + b') :
    WordMove (sideBottoms (L₁ ++ (a, []) :: (b, []) :: L₃)).sum
      (sideWord (L₁ ++ (a, []) :: (b, []) :: L₃) ++
        β.map (PlanarPiece.move (sideTops L₁).sum) ++
          sideWord (H₁ ++ (a', []) :: (b', []) :: H₃))
      (sideWord (stackPieces L₁ H₁ ++ (a + b, β) :: stackPieces L₃ H₃)) := by
  set S := fun L : List (ℕ × List PlanarPiece) => (sideTops L).map fun x => (x, ([] : List _))
  have hS : ∀ L, sideBottoms (S L) = sideTops L ∧ sideTops (S L) = sideTops L ∧ IsSide (S L) := by
    intro L
    refine ⟨?_, ?_, fun p hp => ?_⟩
    · simp [S, sideBottoms, Function.comp_def]
    · simp [S, sideTops, Function.comp_def, wordAfter]
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
      exact trivial
  have st : ∀ L, stackPieces L (S L) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons p L ih =>
      simp only [stackPieces, S, sideTops, List.map_map] at ih
      simp [stackPieces, S, sideTops, ih]
  rw [show (sideBottoms (L₁ ++ (a, []) :: (b, []) :: L₃)).sum =
      (sideBottoms (L₁ ++ (a + b, []) :: L₃)).sum by simp [Nat.add_assoc],
    sideWord_merge_straight, sideWord_merge_straight,
    ← sideWord_padded (sideTops L₁) (sideTops L₃) (a + b) β]
  have s₀ : IsSide (L₁ ++ (a + b, []) :: L₃) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hL₁ p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [trivial, hL₃ p hp]
  have s₁ : IsSide (S L₁ ++ (a + b, β) :: S L₃) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact (hS L₁).2.2 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [hβ, (hS L₃).2.2 p hp]
  have s₂ : IsSide (H₁ ++ (a' + b', []) :: H₃) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hH₁ p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [trivial, hH₃ p hp]
  have f₁ : sideBottoms (S L₁ ++ (a + b, β) :: S L₃) =
      sideTops (L₁ ++ (a + b, []) :: L₃) := by
    simp only [sideBottoms, sideTops, List.map_append, List.map_cons, wordAfter]
    exact congrArg₂ (fun x y => x ++ (a + b) :: y) (hS L₁).1 (hS L₃).1
  have ek : stackPieces (L₁ ++ (a + b, []) :: L₃) (S L₁ ++ (a + b, β) :: S L₃) =
      L₁ ++ (a + b, β) :: L₃ := by
    rw [stackPieces, List.zipWith_append (by simp [S]), List.zipWith_cons_cons]
    exact congrArg₂ (fun x y => x ++ (a + b, β) :: y) (st L₁) (st L₃)
  have s₀₁ : IsSide (L₁ ++ (a + b, β) :: L₃) := ek ▸ isSide_stack s₀ s₁ f₁
  have f₂ : sideBottoms (H₁ ++ (a' + b', []) :: H₃) = sideTops (L₁ ++ (a + b, β) :: L₃) := by
    simp only [sideBottoms, sideTops, List.map_append, List.map_cons, hβ']
    exact congrArg₂ (fun x y => x ++ (a' + b') :: y) e₁ e₃
  have m₁ := sideWord_stack s₀ s₁ f₁
  rw [ek] at m₁
  have m₂ := sideWord_stack s₀₁ s₂ f₂
  rw [stackPieces, List.zipWith_append (by simpa [sideBottoms, sideTops] using
      (congrArg List.length e₁).symm), List.zipWith_cons_cons, List.append_nil] at m₂
  have hb : (sideBottoms (L₁ ++ (a + b, β) :: L₃)).sum =
      (sideBottoms (L₁ ++ (a + b, []) :: L₃)).sum := by simp
  exact (m₁.append _).trans (hb ▸ m₂)

end FoamCat
