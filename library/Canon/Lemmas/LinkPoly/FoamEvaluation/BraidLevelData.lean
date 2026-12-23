/-
The data of the levels of slab foams between resolutions of drawn braid closures.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting

/-!
# Data at a coloured resolution

A coloured resolution of a drawn braid closure has the references of the events of its word, the
circles of its colours and, for two colours, their circles less the thick edges with both.  With
the clockwise sense these data fit the coloured web, so the transfer weight of a slab foam between
two resolutions is the open weight for them up to the factors of the two webs.

* `GlFoam.BraidDrawing.levelData`, `GlFoam.BraidDrawing.fits_levelData`.
* `GlFoam.BraidDrawing.transferWeight_mul_levelGauge`: the transfer weight.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r : (diagram w).State}

/-- The data of a coloured resolution. -/
noncomputable def levelData (a : LevelColouring w N r) : LevelData N where
  refs i j := levelRefs w N r a i j
  mono i := strandCircles i (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1)
  bi i j := strandCircles i (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) +
    strandCircles j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1) -
      pairLetters i j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1)

/-- The data fit the coloured resolution. -/
theorem fits_levelData (a : LevelColouring w N r) :
    (levelData a).Fits (levelColouringEquiv w N r a).1 := by
  refine ⟨fun i j hij => isLevelReference_levelRefs w N r a i j hij.ne, ⟨fun i => ?_,
    fun i j hij => ?_⟩⟩
  · rw [circlesOf_colour]
    exact Even.add_self _
  · obtain ⟨n, hn⟩ := even_circlesOf_bichrome a hij.ne
    refine ⟨(n : ℤ) - pairLetters i j (wideWord w r) (a.1 0) (choicesOf (wide w r) a.1), ?_⟩
    simp only [levelData]
    zify at hn
    linarith

variable {w' : List (Fin (m - 1) × Bool)} {r' : (diagram w').State}

/-- **Transfer weights between resolutions.** -/
theorem transferWeight_mul_levelGauge (W : SlabFoam ((diagram w).resolution r)
      ((diagram w').resolution r')) (y : Colouring N W.toFoam)
    (a : LevelColouring w N r) (b : LevelColouring w' N r')
    (hb : W.bottomPigments y = (levelColouringEquiv w N r a).1)
    (ht : W.topPigments y = (levelColouringEquiv w' N r' b).1)
    (ha' : FoamBetween.IsFillable (levelColouringEquiv w N r a).1)
    (hb' : FoamBetween.IsFillable (levelColouringEquiv w' N r' b).1) :
    SlabFoam.transferWeight W y *
        SlabFoam.levelGauge (levelData a) (levelColouringEquiv w N r a).1 =
      SlabFoam.levelGauge (levelData b) (levelColouringEquiv w' N r' b).1 *
        y.openWeight (levelData a) (levelData b) := by
  have h := W.transferWeight_mul_levelGauge_of_fits (L₀ := levelData a) (L₁ := levelData b)
    y (hb ▸ ha') (ht ▸ hb') (hb ▸ fits_levelData a) (ht ▸ fits_levelData b)
  rwa [hb, ht] at h

end BraidDrawing

end GlFoam
