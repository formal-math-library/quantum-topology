/-
The braided monoidal bicategory of half-braided objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.Breen
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.OneThree
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.ThreeOne
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo

/-!
# Half-braided objects form a braided monoidal bicategory

* `FurtherProofs.EmergentFermions.CentreLaws.braided`: the half-braided objects of a monoidal
  bicategory with `CentreLaws`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions.CentreLaws

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (L : CentreLaws MC)

/-- **The braided monoidal bicategory of half-braided objects.** -/
def braided : BraidedMonoidalBicategory L.monoidal.toTensorAssociator L.monoidal.pentagonator
    L.monoidal.associahedron L.monoidal.tensorUnit L.monoidal.twoUnitors where
  braiding := L.braid
  hexagonators := L.hexagonators
  shuffleOneThree := L.shuffleOneThree
  shuffleThreeOne := L.shuffleThreeOne
  shuffleTwoTwo := L.shuffleTwoTwo
  breenPolytope := L.breenPolytope

end FurtherProofs.EmergentFermions.CentreLaws
end
