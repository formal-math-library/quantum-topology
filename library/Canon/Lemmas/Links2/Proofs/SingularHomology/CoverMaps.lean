import Canon.Lemmas.Links2.Proofs.SingularHomology.ReducedCycles
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Canon.Published2.MayerVietoris

/-!
# The maps of the Mayer–Vietoris sequence of reduced homology

For two subsets `U` and `V` of a space `X` the proofs use the maps `Canon.coverInclusion` and
`Canon.coverSum` between the reduced homology of `U ∩ V`, of `U` and `V`, and of `X`. They are the
official maps of the Mayer–Vietoris sequence for the functor of reduced singular homology with
integral coefficients.

## Main results

* `Published2.Links.SingularHomology.difference_reducedHomologyEquiv`: the first map.
* `Published2.Links.SingularHomology.sum_reducedHomologyEquiv`: the second map.
-/

namespace Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)

/-- **The first maps agree**: for all subsets `U` and `V` of a space and every degree,
`Canon.coverInclusion` is `Published2.MayerVietoris.difference` for reduced homology, once the
reduced homology groups are identified. -/
theorem difference_reducedHomologyEquiv (a : Canon.ReducedHomology ↥(U ∩ V) n) :
    MayerVietoris.difference (X := TopCat.of X) (ReducedHomology.functor ℤ n) U V
        (reducedHomologyEquiv ↥(U ∩ V) n a) =
      (reducedHomologyEquiv U n).prodCongr (reducedHomologyEquiv V n)
        (Canon.coverInclusion U V n a) :=
  Prod.ext (reducedHomologyEquiv_reducedMap _ a).symm
    ((congrArg Neg.neg (reducedHomologyEquiv_reducedMap _ a).symm).trans (map_neg _ _).symm)

/-- **The second maps agree**: for all subsets `U` and `V` of a space and every degree,
`Canon.coverSum` is `Published2.MayerVietoris.sum` for reduced homology, once the reduced homology
groups are identified. -/
theorem sum_reducedHomologyEquiv (a : Canon.ReducedHomology U n × Canon.ReducedHomology V n) :
    MayerVietoris.sum (X := TopCat.of X) (ReducedHomology.functor ℤ n) U V
        ((reducedHomologyEquiv U n).prodCongr (reducedHomologyEquiv V n) a) =
      reducedHomologyEquiv X n (Canon.coverSum U V n a) :=
  ((map_add (reducedHomologyEquiv X n) _ _).trans (congrArg₂ (· + ·)
    (reducedHomologyEquiv_reducedMap _ a.1) (reducedHomologyEquiv_reducedMap _ a.2))).symm

end Published2.Links.SingularHomology
