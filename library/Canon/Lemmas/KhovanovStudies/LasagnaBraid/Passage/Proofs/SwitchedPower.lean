/-
Normalised maps between switched sides of third moves have the power of degree zero.
-/
import Canon.FoamCategories.Ball.Proofs.PowerNormal
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveDiagrams
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedShape

/-!
# Powers of maps between switched sides

The arcs of a diagram in a disc do not see which strand is over, so a diagram that is a side of
the standard third move once switched still has the shape of a third move.  A normalised map
between two such diagrams has the three strips in the oriented resolutions, hence both sides are
ranked, the map is balanced and its power is that of degree zero.

* `KhovanovStudies.LasagnaBraid.isPowerNormal_of_thirdShape`,
  `KhovanovStudies.LasagnaBraid.isPowerNormal_of_switchedSides`: the power.
-/

open GlFoam FoamCat FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

open FloerLinks in
/-- **A normalised map between two third shapes has the power of degree zero.** -/
theorem isPowerNormal_of_thirdShape (hN : 2 ≤ N) (hA : AgreeOutside D D' U m)
    (hs : IsMoveShape D U m 3 3) (hs' : IsMoveShape D' U m 3 3)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' 0}
    (hf : IsLocalMapWith U m tf f) (hn : IsNormalized U m True f) :
    LocalMaps.IsPowerNormal 0 f := by
  obtain ⟨q, hq⟩ := RootValue.exists_isRootBalanced_of_thirdShape hA hs hs' hf hn
  exact LocalMaps.isPowerNormal_of_isRootBalanced hN hA.2.2.2.1 hA.2.2.2.2.1 rfl hq

/-- A diagram that switches to a side has the shape of a third move. -/
theorem isMoveShape_of_sameInside_switchAt {l : Bool} {E : DrawnDiagram}
    {Q : Finset (Fin E.numCrossings)} (h : SameInside (side l) (switchAt E Q) disc 0 m) :
    IsMoveShape E disc m 3 3 := by
  have h' := isMoveShape_switchAt
    (FoamCat.isMoveShape_of_sameInside h (isMoveShape_side l)) Q
  rwa [switchAt_switchAt Q] at h'

/-- **A normalised map between switched sides has the power of degree zero.** -/
theorem isPowerNormal_of_switchedSides (hN : 2 ≤ N) {E E' : DrawnDiagram}
    (hA : AgreeOutside E E' disc m) {Q : Finset (Fin E.numCrossings)}
    {Q' : Finset (Fin E'.numCrossings)} {l l' : Bool}
    (hQ : SameInside (side l) (switchAt E Q) disc 0 m)
    (hQ' : SameInside (side l') (switchAt E' Q') disc 0 m)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N E E' 0}
    (hf : IsLocalMapWith disc m tf f) (hn : IsNormalized disc m True f) :
    FloerLinks.LocalMaps.IsPowerNormal 0 f :=
  isPowerNormal_of_thirdShape hN hA (isMoveShape_of_sameInside_switchAt hQ)
    (isMoveShape_of_sameInside_switchAt hQ') hf hn

end KhovanovStudies.LasagnaBraid
