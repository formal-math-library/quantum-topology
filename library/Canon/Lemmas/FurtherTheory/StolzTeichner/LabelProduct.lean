import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.LabelTensor

/-!
# Products of the twists of sets of labels

The tensor product of the twists of two sets of labels is the twist of the set of pairs.

## Main results

* `FurtherTheory.FermionicPowers.isProduct_labelTwist`
-/

open scoped Manifold

namespace FurtherTheory.FermionicPowers

/-- The tensor product of the twists of two sets of labels is the twist of the pairs. -/
theorem isProduct_labelTwist {F G : Type} [Finite F] [Finite G] :
    IsProduct (labelTwist F 𝓘(ℝ, Unit) Unit) (labelTwist G _ _) (labelTwist (F × G) _ _) :=
  let m := labelProduct F G 𝓘(ℝ, Unit) Unit
  ⟨m.mul, m.isTensor_mul, m.map_mul, m.glue_mul, m.mul_one, m.union_mul⟩

end FurtherTheory.FermionicPowers
