/-
The chain maps of interactions commute with the saddles outside the hole.
-/
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OutsideEntries

/-!
# Locality of the chain maps of interactions

The chain maps of a birth, a death, a saddle and of the first and second moves that add crossings
commute with the saddle at every crossing outside the hole in which the interaction takes place.

## Main results

* `FurtherTheory.chainEntry_eq_zero_of_isActMap`
* `FurtherTheory.saddle_outside_comp`
-/

noncomputable section

namespace FurtherTheory

open BarNatan CategoryTheory _root_.ClarkMorrisonWalker Sum

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {σ : LocalStep L L'} {m m' : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
    recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')}

/-- **The maps of an interaction change nothing outside the hole**, if it is a birth, a death, a
saddle or a move that adds crossings: between states that disagree there they have no entry. -/
theorem chainEntry_eq_zero_of_isActMap
    (hσ : L.numCrossings + L'.numCrossings = 0 ∨ L.numCrossings < L'.numCrossings)
    (hφ : IsActMap (D := D) T σ φ) (s t) (h : ¬ AgreesOutside L L' T s t) :
    chainEntry φ s t = 0 := by
  cases σ with
  | r1 => exact absurd hσ (by decide : ¬ (1 + 0 = 0 ∨ 1 < 0))
  | r2 => exact absurd hσ (by decide : ¬ (2 + 0 = 0 ∨ 2 < 0))
  | r3 => exact absurd hσ (by decide : ¬ (3 + 3 = 0 ∨ 3 < 3))
  | r3Inv => exact absurd hσ (by decide : ¬ (3 + 3 = 0 ∨ 3 < 3))
  | r1Inv => exact (hφ.2 s t).elim (fun h' => absurd h'.1.1 h) fun h' => h'.2
  | r2Inv => exact (hφ.2 s t).elim (fun h' => absurd h'.1.1 h) fun h' => h'.2
  | birth => exact OutsideEntries.chainEntry_eq_zero_of_isMorseMap hφ s t h
  | death => exact OutsideEntries.chainEntry_eq_zero_of_isMorseMap hφ s t h
  | saddle => exact OutsideEntries.chainEntry_eq_zero_of_isMorseMap hφ s t h

/-- **The maps of an interaction are local**: they commute with the saddle at every crossing
outside the hole, without a sign, as the crossings of the hole come first. -/
theorem saddle_outside_comp
    (hσ : L.numCrossings + L'.numCrossings = 0 ∨ L.numCrossings < L'.numCrossings)
    (hφ : IsActMap (D := D) T σ φ) (y : Σ j, Fin (T j).numCrossings) (s t)
    (hs : s ((holeCrossing L T).symm (inr y)) = false)
    (ht : t ((holeCrossing L' T).symm (inr y)) = false) :
    chainEntry φ s t ≫
        DisCob.ofSurface ((D.composite (withActive L' T) J' ν' hJ').toCode.1.saddleSurface
          (D.composite (withActive L' T) J' ν' hJ').toCode.2 t
          (Function.update t ((holeCrossing L' T).symm (inr y)) true)) =
      DisCob.ofSurface ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface
          (D.composite (withActive L T) J ν hJ).toCode.2 s
          (Function.update s ((holeCrossing L T).symm (inr y)) true)) ≫
        chainEntry φ (Function.update s ((holeCrossing L T).symm (inr y)) true)
          (Function.update t ((holeCrossing L' T).symm (inr y)) true) :=
  OutsideEntries.chainEntry_comp_saddle (chainEntry_eq_zero_of_isActMap hσ hφ) y s t hs ht

end FurtherTheory
