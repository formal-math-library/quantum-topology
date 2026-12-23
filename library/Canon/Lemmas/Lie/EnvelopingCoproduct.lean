import Canon.Lie.EnvelopingTensorPower
import Canon.RingTheory.HopfAlgebra.Drinfeld.EnvelopingComul

/-!
# The coproduct of an enveloping algebra in the tensor square and in the second tensor power

The coproduct of `U(g)` has values in the tensor square `U(g) ⊗ U(g)`, or in the second of the
tensor powers `⨂[k] (_ : Fin n), U(g)`. Both forms agree, and so do the two counits.

## Main results

* `UniversalEnvelopingAlgebra.comul_eq_comp_comulAlgHom`: the two coproducts agree.
* `UniversalEnvelopingAlgebra.counit_eq_counitAlgHom`: the two counits agree.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The counit that belongs to the tensor powers of `U(g)` is the counit of `U(g)`. -/
theorem counit_eq_counitAlgHom : counit k g = counitAlgHom k g :=
  rfl

/-- The coproduct with values in the second tensor power is the coproduct of `U(g)`, followed by
the map from the tensor square that puts the two factors in their places. -/
theorem comul_eq_comp_comulAlgHom : comul k g =
    (Algebra.TensorProduct.lift
      (PiTensorProduct.singleAlgHom 0 : _ →ₐ[k] ⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g)
      (PiTensorProduct.singleAlgHom 1 : _ →ₐ[k] ⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g)
      (single_commute k g 2 zero_ne_one)).comp (comulAlgHom k g) := by
  refine hom_ext _ (LieHom.ext fun x => ?_)
  simp [comul, comulAlgHom, primitiveLieHom, legSum_apply, legι_apply]

end UniversalEnvelopingAlgebra
