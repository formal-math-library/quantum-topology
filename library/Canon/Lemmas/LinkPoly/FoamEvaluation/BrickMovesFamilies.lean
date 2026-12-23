/-
Dual families and integral splittings pass through the moves of brick webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigonFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlideFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLift
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColumnWordWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingEmpty

/-!
# The moves of brick webs keep dual families and integral splittings

* `GlFoam.Brick.brickMoves_hasDualFamilies`, `GlFoam.Brick.brickMoves_hasIntegralSplitting`: the
  lift, slide, merge and switch together.
-/

namespace GlFoam

namespace Brick

/-- Having dual families passes through all moves of brick webs. -/
theorem brickMoves_hasDualFamilies (N : ℕ) :
    ColumnWord.BrickMoves N fun H => HasDualFamilies N (web H) where
  zero := hasDualFamilies_web_zero N
  lift _ _ hb hp := hasDualFamilies_web_lift hb hp
  slide _ _ _ _ hc := hasDualFamilies_slide (hasStepFoams N) hc
  merge _ _ _ _ _ _ hc h := hasDualFamilies_merge (hasStepFoams N) hc h
  switch _ _ hb hw hl h := hasDualFamilies_switch_window hb hw hl h

/-- Having an integral splitting passes through all moves of brick webs. -/
theorem brickMoves_hasIntegralSplitting (N : ℕ) :
    ColumnWord.BrickMoves N fun H => HasIntegralSplitting N (web H) where
  zero := web_zero ▸ hasIntegralSplitting_empty N
  lift _ _ hb hp := hasIntegralSplitting_web_lift hb hp
  slide _ _ _ _ hc := hasIntegralSplitting_slide (hasStepFoams N) hc
  merge _ _ _ _ _ _ hc h := hasIntegralSplitting_merge (hasStepFoams N) hc h
  switch _ _ hb hw hl h := hasIntegralSplitting_switch (hasStepFoams N) hb hw hl h

end Brick

end GlFoam
