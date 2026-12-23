/-
Layers cabled twice as blocks of stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CabledTwice
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedTowers
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower

/-!
# Blocks of cabled layers

A layer cabled by total multiplicities is replaced by the stages of the layer cabled twice, with
empty junctions between.  The shift of the block is half the difference of the crossings of odd
multiplicities, so it depends on parities only.

## Main results

* `FoamCat.isStageBlock_of_isotopyMove`: isotopic stages with equal shifts form a block.
* `FoamCat.isStageBlock_cableLayer`: **the block of a cabled layer**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r r' : ℕ}

/-- Stages with isotopic words and equal shifts form a block. -/
theorem isStageBlock_of_isotopyMove {m e : ℕ} {L Bk : List TowerStage}
    (hL : towerAfter m L = e) (hi : IsotopyMove m (stagesWord L) (stagesWord Bk))
    (hs : stagesQShift L = stagesHShift L) (hs' : stagesQShift Bk = stagesHShift Bk) :
    IsStageBlock m e L Bk where
  coarse := hL
  fine := by
    rw [← hL, ← wordAfter_stagesWord, ← wordAfter_stagesWord]
    exact hi.wordAfter_eq
  isotopy := hi
  parity := by
    obtain ⟨d, hd, -⟩ := hi.exists_isShiftEquiv (k := ℤ)
    omega
  shifts := by rw [hs, hs']; omega

variable {ρ : Option (Fin r') → Option (Fin r)} {l : TangleLayer r'} {ν : ℕ × ℕ → ℕ} {j : ℕ}
  {w W : Option (Fin r') → ℕ} {e : ℕ → List (TangleStrand r')}

/-- The strands at the two sides of a layer named by a lift. -/
theorem towerAfter_layerStage
    (hν : ∀ s σ, (layerSegments l j)[s]? = some σ → ν (j, s) = W σ.strand.1) :
    towerAfter (cabledWidth W (l.dom TangleStrand.reverse PEmpty.elim))
        [layerStage ν (renameLayer ρ l) j] =
      cabledWidth W (l.cod TangleStrand.reverse PEmpty.elim) := by
  have hlen : ∀ s σ, (layerSegments l j)[s]? = some σ →
      (((layerSegments l j)[s]?).elim [] fun σ => parallelStrands (ν (j, s)) σ.strand).length =
        W σ.strand.1 := fun s σ hs => by
    rw [hs, Option.elim_some, length_parallelStrands, hν s σ hs]
  have h := wordAfter_cableLayer
    (fun s => ((layerSegments l j)[s]?).elim [] fun σ => parallelStrands (ν (j, s)) σ.strand) l
  rw [map_bottomSlots_eq W _ l j hlen, map_topSlots_eq W _ l j hlen] at h
  rw [layerStage_renameLayer]
  simpa [towerAfter, layerStage, TowerStage.balanced, TowerStage.word, cabledWidth] using h

/-- **The block of a cabled layer**: a layer cabled by total multiplicities, and the stages of
the layer cabled twice with empty junctions between. -/
theorem isStageBlock_cableLayer
    (hν : ∀ s σ, (layerSegments l j)[s]? = some σ → ν (j, s) = W σ.strand.1)
    (he : ∀ s σ, (layerSegments l j)[s]? = some σ → cabledWidth w (e s) = W σ.strand.1) :
    IsStageBlock (cabledWidth W (l.dom TangleStrand.reverse PEmpty.elim))
        (cabledWidth W (l.cod TangleStrand.reverse PEmpty.elim))
        [layerStage ν (renameLayer ρ l) j] (regionStages w (cableLayer e l)) ∧
      2 * blockShift [layerStage ν (renameLayer ρ l) j] (regionStages w (cableLayer e l)) =
        (oddCrossings w (cableLayer e l) : ℤ) - oddCrossings W [l] := by
  have hl : layerStage ν (renameLayer ρ l) j = .balanced (cabledWord W [l]) := by
    rw [layerStage_renameLayer, layerStage_eq_balanced W ν l j hν]
  have hi : IsotopyMove (cabledWidth W (l.dom TangleStrand.reverse PEmpty.elim))
      (stagesWord [layerStage ν (renameLayer ρ l) j])
      (stagesWord (regionStages w (cableLayer e l))) := by
    rw [(shift_regionStages w _).1, hl]
    simpa [stagesWord, TowerStage.balanced, TowerStage.word, cabledWord] using
      (isotopyMove_cabledWord_cableLayer w W e l j he).symm
  have hB := isStageBlock_of_isotopyMove (towerAfter_layerStage hν) hi
    (by rw [hl]; rfl) (shift_regionStages w _).2.1
  refine ⟨hB, ?_⟩
  obtain ⟨e₁, -, h₁⟩ := shift_regionStages w (cableLayer e l)
  have h₂ := wordCrossings_cabledLayer_mod_two W l
  obtain ⟨c, hc⟩ := hB.parity
  rw [e₁, hl] at hc
  rw [blockShift, e₁, hl]
  simp only [stagesWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, stagesHShift,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, TowerStage.balanced,
    TowerStage.hShift, TowerStage.word, wordCrossings] at hc ⊢
  simp only [stagesHShift, wordCrossings] at h₁ h₂
  omega

end FoamCat

end
