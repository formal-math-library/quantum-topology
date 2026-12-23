import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Lemmas.Hopf.SweedlerPeriod
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Primitive
import Canon.Published2.PBWFiltration
import Canon.RingTheory.HopfAlgebra.SweedlerPower

/-!
# Short products and the doubling map of an enveloping algebra

The proofs on twists of enveloping algebras filter `U(g)` by the number of factors from `g`, and
multiply the two halves of the coproduct. The first is the official PBW filtration with its index
moved by one, the second the official second Sweedler power of the Hopf algebra `U(g)`.

## Main statements

* `Published2.Links.EnvelopingPower.wordsLT_eq_filtration`: products of fewer than `n` elements.
* `Published2.Links.EnvelopingPower.doubling_eq_sweedlerPower`: the doubling map.
-/

noncomputable section

open scoped TensorProduct

namespace Published2.Links.EnvelopingPower

open Canon.FiniteType Canon.FiniteType.EnvelopingPower
open UniversalEnvelopingAlgebra (ι)

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- **Short products.** For every Lie algebra over a commutative ring the combinations of products
of fewer than `n` elements are the term of degree `n - 1` of the official PBW filtration. -/
theorem wordsLT_eq_filtration (n : ℕ) :
    wordsLT k g n = PBWFiltration.filtration k g (n - 1) := by
  simp only [wordsLT, PBWFiltration.filtration, Int.le_sub_one_iff, Nat.cast_lt]

variable {k g} in
/-- The two factors of the tensor square of `U(g)` commute. -/
theorem commute_atLeg (a b : UniversalEnvelopingAlgebra k g) :
    Commute (atLeg (0 : Fin 2) a) (atLeg 1 b) :=
  Commute.tprod (Pi.mulSingle_commute (by decide) _ _)

/-- The tensor square of the enveloping algebra, as a tensor power with two factors. -/
def toPower : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g →ₐ[k]
    Canon.FiniteType.EnvelopingPower k g 2 :=
  Algebra.TensorProduct.lift (atLeg 0) (atLeg 1) commute_atLeg

theorem toPower_tmul (a b : UniversalEnvelopingAlgebra k g) :
    toPower k g (a ⊗ₜ b) = atLeg 0 a * atLeg 1 b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- **The doubling map.** For every Lie algebra over a commutative ring the map that multiplies the
two halves of the coproduct of `U(g)` is the official second Sweedler power of the Hopf algebra
`U(g)`. -/
theorem doubling_eq_sweedlerPower :
    letI := UniversalEnvelopingAlgebra.hopfAlgebra k g
    (doubling : UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) =
      Hopf.sweedlerPower k (UniversalEnvelopingAlgebra k g) 2 := by
  let := UniversalEnvelopingAlgebra.hopfAlgebra k g
  have h1 : (toPower k g).comp (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g) = comulOne :=
    UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext k g fun x => by
      rw [AlgHom.comp_apply, UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add, comulOne_ι,
        ← atLeg_ι, ← atLeg_ι, toPower_tmul, toPower_tmul, map_one, map_one, mul_one, one_mul]
  have h2 : mulPair ∘ₗ (toPower k g).toLinearMap = LinearMap.mul' k _ :=
    TensorProduct.ext' fun a b => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toPower_tmul, mulPair_atLeg,
        LinearMap.mul'_apply]
  refine LinearMap.ext fun u => ?_
  rw [Hopf.sweedlerPower, Hopf.convPow_id_two_apply, ← h2, doubling, ← h1]
  rfl

end Published2.Links.EnvelopingPower
