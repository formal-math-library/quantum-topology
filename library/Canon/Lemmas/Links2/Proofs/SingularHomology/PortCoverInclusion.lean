import Canon.Lemmas.Links2.Proofs.SingularHomology.Reduced
import Canon.Lemmas.Port.Topology.SingularHomology.EulerAdditivity
import Canon.Published2.MayerVietoris

/-!
# The maps of the Mayer–Vietoris sequence of reduced homology

The maps `Port.coverInclusion` and `Port.coverSum` of reduced cycles modulo boundaries are the
official maps of the Mayer–Vietoris sequence of reduced singular homology with integral
coefficients, for every two subsets of a space and in every degree.

## Main results

* `reducedEquiv_coverInclusion`: the map from the intersection.
* `reducedEquiv_coverSum`: the map to the space.
-/

open Port

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)

/-- The map from the homology of the intersection to that of the two sets is the official one. -/
theorem reducedEquiv_coverInclusion (x : ReducedHomology ↥(U ∩ V) n) :
    ((reducedEquiv U n).prodCongr (reducedEquiv V n)) (coverInclusion U V n x) =
      MayerVietoris.difference (X := TopCat.of X) (ReducedHomology.functor ℤ n) U V
        (reducedEquiv ↥(U ∩ V) n x) :=
  Prod.ext (reducedEquiv_reducedMap _ x)
    ((map_neg (reducedEquiv V n) _).trans (congrArg Neg.neg (reducedEquiv_reducedMap _ x)))

/-- The map from the homology of the two sets to that of the space is the official one. -/
theorem reducedEquiv_coverSum (x : ReducedHomology U n × ReducedHomology V n) :
    reducedEquiv X n (coverSum U V n x) =
      MayerVietoris.sum (X := TopCat.of X) (ReducedHomology.functor ℤ n) U V
        (((reducedEquiv U n).prodCongr (reducedEquiv V n)) x) :=
  (map_add (reducedEquiv X n) _ _).trans
    (congrArg₂ _ (reducedEquiv_reducedMap _ x.1) (reducedEquiv_reducedMap _ x.2))

end Published2.Links.SingularHomology
