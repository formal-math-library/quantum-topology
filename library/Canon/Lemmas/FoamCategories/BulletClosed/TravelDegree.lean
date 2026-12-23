/-
The foams between the ladder of a travelling strand and the merge are homogeneous.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.TravelWord
import Canon.Lemmas.FoamCategories.Invariance.BlockRetracts

/-!
# Degrees of the foams of a travelling strand

* `Supplements.exists_isDeg_travelMerge`, `Supplements.exists_isDeg_travelSplit`: the foams
  between the ladder of a travelling strand and the merge are homogeneous.
-/

universe u

open FoamCat FoamCat.FoamHomogeneous

namespace Supplements

variable {k : Type u} [CommRing k] {R : List ℕ}

/-- Splitting a thick rung is homogeneous. -/
theorem exists_isDeg_thickSplit {L : List ℕ} {A : ℕ} :
    ∀ r f : ℕ, ∃ d, IsDeg (thickSplit k L A R r f) d
  | 0, _ => ⟨0, isDeg_one⟩
  | 1, _ => ⟨0, isDeg_one⟩
  | r + 2, f =>
    let ⟨_, h⟩ := exists_isDeg_thickSplit (r + 1) (1 + f)
    ⟨_, isDeg_mul (isDeg_mul (isDeg_whisk _ _ (isDeg_pieceCell ..)) (isDeg_mul (isDeg_mul
      (isDeg_whisk _ _ (isDeg_pieceCell ..)) (isDeg_whisk _ _ (isDeg_mergeAssoc ..)))
      (isDeg_whisk _ _ (isDeg_pieceCell ..)))) (isDeg_whisk _ _ h)⟩

/-- The staircase of dots is homogeneous. -/
theorem exists_isDeg_ladderStair {L : List ℕ} {A : ℕ} :
    ∀ r f : ℕ, ∃ d, IsDeg (ladderStair k L A R r f) d
  | 0, _ => ⟨0, isDeg_one⟩
  | r + 1, f =>
    let ⟨_, h⟩ := exists_isDeg_ladderStair r (1 + f)
    ⟨_, isDeg_mul (isDeg_pow (isDeg_whisk _ _ (isDeg_dotFoam ..)) r) (isDeg_whisk _ _ h)⟩

/-- **The foam from the ladder of a travelling strand to the merge is homogeneous.** -/
theorem exists_isDeg_travelMerge :
    ∀ (j : ℕ) (P : List ℕ) (A b : ℕ), ∃ d, IsDeg (travelMerge k R P A b j) d
  | 0, _, _, _ => ⟨_, isDeg_thickMerge _ _⟩
  | j + 1, P, A, b =>
    let ⟨_, h⟩ := exists_isDeg_travelMerge j (P ++ [A]) 0 b
    ⟨_, isDeg_mul (isDeg_whisk _ _ h) (isDeg_thickMerge _ _)⟩

/-- **The foam from the merge to the ladder of a travelling strand is homogeneous.** -/
theorem exists_isDeg_travelSplit :
    ∀ (j : ℕ) (P : List ℕ) (A b : ℕ), ∃ d, IsDeg (travelSplit k R P A b j) d
  | 0, _, _, _ =>
    let ⟨_, h⟩ := exists_isDeg_thickSplit _ _
    let ⟨_, h'⟩ := exists_isDeg_ladderStair _ _
    ⟨_, isDeg_mul h h'⟩
  | j + 1, P, A, b =>
    let ⟨_, h⟩ := exists_isDeg_thickSplit _ _
    let ⟨_, h'⟩ := exists_isDeg_ladderStair _ _
    let ⟨_, h''⟩ := exists_isDeg_travelSplit j (P ++ [A]) 0 b
    ⟨_, isDeg_mul (isDeg_mul h h') (isDeg_whisk _ _ h'')⟩

end Supplements
