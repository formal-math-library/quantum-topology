import Canon.Lemmas.Lie.PrimitiveTensors
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Tensor

/-!
# The classical Yang–Baxter equation in the enveloping algebra

The classical Yang–Baxter equation for a tensor `r` in `L ⊗ L` is often written in the third tensor
power of the enveloping algebra `U(L)`, with the commutators of `r₁₂`, `r₁₃` and `r₂₃`.  The sum of
the three commutators lies in `L ⊗ L ⊗ L`, where `LieAlgebra.IsClassicalYangBaxter` takes it.

## Main results

* `LieAlgebra.isClassicalYangBaxter_iff_legPair`: the two equations agree over a field when `L`
  embeds in `U(L)`.
* `LieAlgebra.isClassicalYangBaxter_iff_legPair_of_isKilling`: they agree when `L` has finite
  dimension and its Killing form is nondegenerate, as for a simple complex Lie algebra.
-/

open TensorProduct UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- If `L` embeds in `U(L)`, then `L ⊗ L ⊗ L` embeds in the third tensor power of `U(L)`. -/
theorem tripleLegs_injective
    (hι : Function.Injective (ι K : L → UniversalEnvelopingAlgebra K L)) :
    Function.Injective (tripleLegs (K := K) (g := L)) := by
  have h : ∀ t : L ⊗[K] (L ⊗[K] L), tripleLegs t = Algebra.TensorProduct.lift _ _
      (commute_single_zero_legs_succ K L) (TensorProduct.map
        (ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L).toLinearMap (legPair K L 2 0 1) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      rw [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, legs_apply_legPair]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  intro s t hst
  rw [h, h] at hst
  exact TensorProduct.map_injective_of_flat_flat _ _ hι (legPair_injective K L hι)
    ((bijective_lift_single_zero_legs_succ K L).injective hst)

/-- **The classical Yang–Baxter equation in the enveloping algebra**: when `L` embeds in `U(L)`, a
tensor `r` in `L ⊗ L` solves the classical Yang–Baxter equation exactly when
`[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] = 0` in the third tensor power of `U(L)`. -/
theorem isClassicalYangBaxter_iff_legPair
    (hι : Function.Injective (ι K : L → UniversalEnvelopingAlgebra K L)) (r : L ⊗[K] L) :
    IsClassicalYangBaxter K r ↔
      ⁅legPair K L 3 0 1 r, legPair K L 3 0 2 r⁆ + ⁅legPair K L 3 0 1 r, legPair K L 3 1 2 r⁆ +
        ⁅legPair K L 3 0 2 r, legPair K L 3 1 2 r⁆ = 0 := by
  simp only [Ring.lie_def]
  rw [sum_commutators_eq_tripleLegs, ← classicalYangBaxter_eq_triple,
    map_eq_zero_iff _ (tripleLegs_injective hι)]
  rfl

/-- The classical Yang–Baxter equation in the enveloping algebra, for a Lie algebra of finite
dimension with a nondegenerate Killing form. -/
theorem isClassicalYangBaxter_iff_legPair_of_isKilling [FiniteDimensional K L] [IsKilling K L]
    (r : L ⊗[K] L) : IsClassicalYangBaxter K r ↔
      ⁅legPair K L 3 0 1 r, legPair K L 3 0 2 r⁆ + ⁅legPair K L 3 0 1 r, legPair K L 3 1 2 r⁆ +
        ⁅legPair K L 3 0 2 r, legPair K L 3 1 2 r⁆ = 0 :=
  isClassicalYangBaxter_iff_legPair (ι_injective_of_isKilling K L) r

end LieAlgebra
