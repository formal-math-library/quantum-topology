/-
The switched families of placed diagrams are homotopy equivalent by the chain maps of a matching.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeInverse
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedVariants

/-!
# Equivalences of switched families

The chain maps of a placed matching and of the matching read backwards are natural chain maps of
degree zero between the switched families, inverse up to the homotopies of the faces.

* `KhovanovStudies.LasagnaBraid.IsPlacedMatch.isEquivalencePair_first`,
  `IsPlacedMatch.isEquivalencePair_last`: the equivalences.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the corner spaces are state spaces, whose instances are slow to unify

variable {N : ℕ} {l l' : Bool}
  {m : ∀ (P : Placed) o, SplitMatch (placedCube P N l o) (placedCube P N l' o)}

namespace IsPlacedMatch

variable (hm : IsPlacedMatch m) (s u : Bool) (P : Placed)
include hm

/-- **The switched families are equivalent**, the moving crossing first in the first. -/
theorem isEquivalencePair_first : IsEquivalencePair
    (switchedFamily P N l (fun o => (placedCube P N l o).toTwoWayCube) ![s, u, u])
    (switchedFamily P N l' (fun o => (placedCube P N l' o).toTwoWayCube) ![u, u, s])
    (fun o => (m P o).firstToLastMap u s) (fun o => (m P o).symm.lastToFirstMap u s) :=
  ⟨(hm.firstToLastMap s u).isNaturalMap P _ _,
    (hm.symm.lastToFirstMap s u).isNaturalMap P _ _,
    fun o a => (m P o).firstToLastMap_diff u s a,
    fun o a => (m P o).symm.lastToFirstMap_diff u s a,
    ⟨fun o => (placedCube P N l o).firstHomotopy u,
      (isPlacedMap_firstHomotopy l s u).isNaturalMap P _ _,
      fun o a => (m P o).lastToFirstMap_firstToLastMap u s a⟩,
    ⟨fun o => (placedCube P N l' o).lastHomotopy u,
      (isPlacedMap_lastHomotopy l' s u).isNaturalMap P _ _,
      fun o a => (m P o).symm.firstToLastMap_lastToFirstMap u s a⟩⟩

/-- **The switched families are equivalent**, the moving crossing last in the first. -/
theorem isEquivalencePair_last : IsEquivalencePair
    (switchedFamily P N l (fun o => (placedCube P N l o).toTwoWayCube) ![u, u, s])
    (switchedFamily P N l' (fun o => (placedCube P N l' o).toTwoWayCube) ![s, u, u])
    (fun o => (m P o).lastToFirstMap u s) (fun o => (m P o).symm.firstToLastMap u s) :=
  ⟨(hm.lastToFirstMap s u).isNaturalMap P _ _,
    (hm.symm.firstToLastMap s u).isNaturalMap P _ _,
    fun o a => (m P o).lastToFirstMap_diff u s a,
    fun o a => (m P o).symm.firstToLastMap_diff u s a,
    ⟨fun o => (placedCube P N l o).lastHomotopy u,
      (isPlacedMap_lastHomotopy l s u).isNaturalMap P _ _,
      fun o a => (m P o).firstToLastMap_lastToFirstMap u s a⟩,
    ⟨fun o => (placedCube P N l' o).firstHomotopy u,
      (isPlacedMap_firstHomotopy l' s u).isNaturalMap P _ _,
      fun o a => (m P o).symm.lastToFirstMap_firstToLastMap u s a⟩⟩

end IsPlacedMatch

end KhovanovStudies.LasagnaBraid

end
