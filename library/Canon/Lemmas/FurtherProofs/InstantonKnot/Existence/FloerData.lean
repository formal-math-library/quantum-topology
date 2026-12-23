/-
The auxiliary data of instanton homology which a good perturbation gives.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# The data of a good perturbation

A closed oriented three-manifold with a closed curve which crosses a surface an odd number of times
has an admissible bundle.  So charts, a metric and a good perturbation are auxiliary data for its
instanton homology.

## Main definition

* `FurtherProofs.InstantonKnot.Marked.floerData`: the data.

## Main result

* `FurtherProofs.InstantonKnot.Marked.exists_meetsOddly`: the bundle is admissible.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- Some surface meets the curve in an odd number of points. -/
theorem Marked.exists_meetsOddly (A : Marked) :
    ∃ R : FibreSurface (𝓡 3) A.Y, MeetsOddly R A.curve :=
  ⟨.ofMap A.contMDiff_surface A.norm_surface A.regular_surface, A.isTransverseCurve, A.odd_ncard⟩

/-- The auxiliary data which consist of the atlas `B`, the metric `g` and the perturbation `π`. -/
@[simps atlas metric perturbation]
def Marked.floerData (A : Marked) {B : BifoldAtlas 3 (𝓡 3) A.Y (∅ : Set A.Y)}
    (hp : IsPositiveAtlas A.orientation B) (ho : B.IsOriented) (g : BifoldMetric B)
    {π : Perturbation B univ A.curve} (h : IsGoodUpTo g π 5) :
    FloerData A.orientation A.curve where
  t2Space := inferInstance
  compactSpace := inferInstance
  boundarylessManifold := inferInstance
  connectedSpace := inferInstance
  isAdmissible := A.exists_meetsOddly
  atlas := B
  isPositive := hp
  isOriented := ho
  metric := g
  perturbation := π
  isGood := h

end FurtherProofs.InstantonKnot
