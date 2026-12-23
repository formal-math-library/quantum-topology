/-
The augmentation of integral singular chains: the two forms agree.
-/
import Canon.AlgebraicTopology.SingularHomology.Reduced
import Canon.Lemmas.Port.Topology.SingularHomology.Chains

/-!
# The augmentation of singular chains

`Port.chainAugmentation X` adds up the coefficients of an integral singular `0`-chain of `X`.  The
official augmentation `TopCat.singularAugmentation R X` is a map of modules over any coefficient
ring `R`, defined by the universal property of the coproduct of chains.  For `R = ℤ` they are the
same map of groups.

## Main results

* `Published2.Links.SingularHomology.chainAugmentation_eq`: the two maps are equal.
-/

open CategoryTheory AlgebraicTopology Simplicial

namespace Published2.Links.SingularHomology

/-- The sum of the coefficients of an integral singular `0`-chain is the official augmentation with
integral coefficients, for every space. -/
theorem chainAugmentation_eq (X : Type) [TopologicalSpace X] :
    Port.chainAugmentation X =
      (TopCat.singularAugmentation ℤ (TopCat.of X)).hom.toAddMonoidHom :=
  Port.singularChains_addHom_ext fun σ =>
    (Port.chainAugmentation_toChain σ).trans (ConcreteCategory.congr_hom
      (TopCat.ιChainComplex_singularAugmentation ℤ (TopCat.of X)
        (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm σ)) (1 : ℤ)).symm

end Published2.Links.SingularHomology
