import Canon.Bridge.Proofs.CGP.State.PantsScalar

/-!
# Weight modules of the unrolled quantum group: the proofs' versions and the official ones

For `r ≥ 2` the weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` are
the same in the proofs and in the official definitions: `CGP.Bridge.toOtherModule r` is an
equivalence of categories which is a bijection on objects, `CGP.Bridge.moduleEquiv r`. Along it the
typical modules, the one-dimensional modules, the degrees, the braidings and the twists agree.

## Main results

* `Published2.Links.UnrolledModules.moduleEquiv_typicalModule`
* `Published2.Links.UnrolledModules.lineModuleIso`
* `Published2.Links.UnrolledModules.weightDegree_iff_hasDegree`
* `Published2.Links.UnrolledModules.map_braiding`, `Published2.Links.UnrolledModules.braiding_eq`
* `Published2.Links.UnrolledModules.map_twist`,
  `Published2.Links.UnrolledModules.map_twist_balancing`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open QuantumGroup UnrolledSl2
open CGP.Bridge (moduleEquiv toOtherModule)

namespace Published2.Links.UnrolledModules

variable {r : ℕ} [r.AtLeastTwo]

/-- **The typical modules are equal**, for every `r ≥ 2` and every complex `α`: the official module
`V_α` is the proofs' module of highest weight `α + r - 1`, with the same space and the same
action. -/
theorem moduleEquiv_typicalModule (α : ℂ) :
    moduleEquiv r (typicalModule r α) = Canon.UnrolledWeightModule.highestWeightModule r α :=
  CGP.Bridge.toOtherObj_typicalModule α

/-- **The one-dimensional modules are isomorphic**, for every `r ≥ 2` and every integer `k`: the
official module of weight `k r`, on the functions on one point, and the proofs' module of that
weight, on the complex numbers. -/
def lineModuleIso (k : ℤ) :
    moduleEquiv r (oneDimModule r k) ≅ Canon.UnrolledWeightModule.lineModule r k :=
  CGP.Bridge.oneDimIso k

/-- **The degrees are equal**: a weight module has the degree `g` in `ℂ / 2ℤ` in the proofs exactly
when it has it officially. -/
theorem weightDegree_iff_hasDegree (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (X : WeightModuleB r) :
    Canon.UnrolledWeightModule.weightDegree g (moduleEquiv r X) ↔ WeightModuleB.hasDegree r g X :=
  CGP.Bridge.weightDegree_toOtherObj X g

/-- **The braidings agree**: the equivalence of the two categories of weight modules carries the
official braiding to the proofs' braiding, up to its comparison of tensor products. -/
theorem map_braiding (X Y : WeightModuleB r) :
    (toOtherModule r).map (β_ X Y).hom =
      δ (toOtherModule r) X Y ≫
        (Canon.UnrolledWeightModule.braiding (moduleEquiv r X) (moduleEquiv r Y)).hom ≫
          μ (toOtherModule r) Y X :=
  Functor.map_braiding (toOtherModule r) X Y

/-- **The braidings agree on vectors**: the comparison of tensor products being the identity, the
two braidings of two weight modules are one linear map. -/
theorem braiding_eq (X Y : WeightModuleB r) :
    (Canon.UnrolledWeightModule.braiding (moduleEquiv r X) (moduleEquiv r Y)).hom.hom.hom.hom.hom =
      (β_ X Y).hom.hom.1 :=
  TensorProduct.ext' fun x y => congrArg (TensorProduct.comm ℂ X.obj.V Y.obj.V)
    (LinearMap.congr_fun (CGP.Bridge.rMatrixAction_eq X Y) (x ⊗ₜ y))

/-- **The twists agree**: the equivalence of the two categories of weight modules carries the
official twist to the proofs' twist. -/
theorem map_twist (X : WeightModuleB r) :
    (toOtherModule r).map ((WeightModuleB.twist r).hom.app X) =
      (Canon.UnrolledWeightModule.twistIso (moduleEquiv r X)).hom :=
  CGP.Bridge.map_twist X

/-- **The twist is the balancing of the proofs**: the equivalence of the two categories of weight
modules carries the official twist to the automorphism that the proofs get from the braiding and
the pivotal element `K ^ (1 - r)`. -/
theorem map_twist_balancing (X : WeightModuleB r) :
    (toOtherModule r).map ((WeightModuleB.twist r).hom.app X) =
      (Canon.UnrolledWeightModule.balancing (moduleEquiv r X)).hom := by
  rw [map_twist, Canon.UnrolledWeightModule.twistIso_eq_balancing]

end Published2.Links.UnrolledModules

end
