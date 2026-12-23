/-
Births, saddles and deaths of towers keep the crossings and the points outside their stage.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LocalMoveSpots

/-!
# Crossings and points under births, saddles and deaths

A birth, a saddle or a death in one stage of a tower comes from a chain map that keeps all crossings
and points of the other stages and the points below that stage.

## Main results

* `FoamCat.IsMorseMove.exists_keeps`
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- The dot at a lower boundary point does not see how many points there are on top. -/
theorem castTop_rimDot {X : TangleKom k (a + b)} (h : b = c) (p : Fin a) :
    (rimDot X (Fin.castAdd b p)).castTop h = rimDot (castTop h X) (Fin.castAdd c p) := by
  subst h
  rfl

/-- Nor does no dot. -/
theorem castTop_noDot {X : TangleKom k (a + b)} (h : b = c) :
    (noDot X).castTop h = noDot (castTop h X) := by
  subst h
  rfl

/-- The points below a stage are points of the boundary. -/
theorem stageSpotDot_zero (s : TowerStage) (x : ℕ) : stageSpotDot k n s 0 x =
    if h : x < n then rimDot (s.toKom k n) (Fin.castAdd _ ⟨x, h⟩) else noDot _ := by
  obtain ⟨h, q, _ | ⟨r, w⟩⟩ := s
  · rfl
  · show SpotDot.shift (if h : x < n then _ else _) h q = _
    split_ifs <;> rfl

/-- Every chain map of one stage keeps the points below it. -/
theorem keeps_towerSpot_singleton {x x' : TowerStage} {q : towerAfter n [x'] = towerAfter n [x]}
    (Ψ : (towerComplex k n [x]).1 ⟶ (castTop q (towerComplex k n [x'])).1) (y : ℕ) :
    Keeps Ψ (towerSpot k n [x] 0 (.inr (0, y)))
      ((towerSpot k n [x'] 0 (.inr (0, y))).castTop q) := by
  show CarriesDot Ψ (stageSpotDot k n x 0 y) ((stageSpotDot k n x' 0 y).castTop q)
  rw [stageSpotDot_zero, stageSpotDot_zero]
  split_ifs with h
  · exact (congrArg (CarriesDot _ _) (castTop_rimDot q ⟨y, h⟩)).mpr (carriesDot_rimDot Ψ _)
  · exact (congrArg (CarriesDot _ _) (castTop_noDot q)).mpr (carriesDot_noDot Ψ)

/-- **A birth, a saddle or a death** comes from a chain map that keeps all crossings and points of
the other stages and the points below its stage. -/
theorem IsMorseMove.exists_keeps {pos : ℕ} {w w' : List PlanarPiece} {S S' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (hf : IsMorseMove pos w w' f) :
    ∃ F : (castTop hS (towerComplex k n S)).1 ⟶ (castTop hS' (towerComplex k n S')).1,
      f = (tangleClass k _).map F ∧
      (∀ j < S.length, j ≠ pos → ∀ x, Keeps F ((towerSpot k n S j x).castTop hS)
        ((towerSpot k n S' j x).castTop hS')) ∧
      ∀ y, Keeps F ((towerSpot k n S pos (.inr (0, y))).castTop hS)
        ((towerSpot k n S' pos (.inr (0, y))).castTop hS') := by
  obtain ⟨pre, post, x, x', q, Ψ, rfl, -, -, -, hΨ⟩ := hf
  obtain ⟨e, -, -, -, -⟩ := id hΨ
  obtain ⟨F, hF, h₁, h₂, h₃⟩ := hΨ.exists_keeps
  refine ⟨F, hF, fun j hj hne y => ?_, fun y => h₃ 0 le_rfl 0 le_rfl _ _
    (keeps_towerSpot_singleton Ψ y)⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₁ j h y
  · have := h₂ (j - pre.length - 1) (by simp [e] at hj; omega) y
    have e' : pre.length + (0 + 1 + (j - pre.length - 1)) = j := by omega
    simpa only [List.length_nil, e'] using this

end FoamCat

end
