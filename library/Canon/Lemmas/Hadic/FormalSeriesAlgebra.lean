/-
The algebra of formal power series over `k⟦X⟧`: the Cauchy product, and Mathlib's structure.
-/
import Canon.Hadic.FormalSeries

/-!
# The action of the scalars on formal power series

* `Hadic.FormalSeries.eq_instAlgebra_iff`: the structure of algebra over `k⟦X⟧` on `S[[h]]` is the
  one in which the scalars act by the Cauchy product.
* `Hadic.FormalSeries.instAlgebra_eq_algebraPowerSeries`: for a commutative `k`-algebra it is
  Mathlib's.
-/

open PowerSeries

namespace Hadic.FormalSeries

variable {k : Type*} [CommRing k]

/-- **The scalars act by the Cauchy product**, and this determines the structure of algebra over
`k⟦X⟧` on `S[[h]]`. -/
theorem eq_instAlgebra_iff {S : Type*} [Ring S] [Algebra k S]
    (A : Algebra k⟦X⟧ (FormalSeries S)) :
    A = instAlgebra ↔ ∀ r x n, coeff n (toPowerSeries (A.toSMul.smul r x)) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 r • coeff p.2 (toPowerSeries x) := by
  have key : ∀ (r : k⟦X⟧) (x : FormalSeries S) n,
      coeff n (toPowerSeries (instAlgebra.toSMul.smul r x)) =
        ∑ p ∈ Finset.antidiagonal n, coeff p.1 r • coeff p.2 (toPowerSeries x) := fun r x n => by
    change coeff n (PowerSeries.map (algebraMap k S) r * toPowerSeries x) = _
    simp only [coeff_mul, coeff_map, Algebra.smul_def]
  refine ⟨?_, fun h => Algebra.algebra_ext _ _ fun r => ?_⟩
  · rintro rfl
    exact key
  · refine (@Algebra.algebraMap_eq_smul_one _ _ _ _ A r).trans
      (Eq.trans ?_ (@Algebra.algebraMap_eq_smul_one _ _ _ _ instAlgebra r).symm)
    exact toPowerSeries.injective (PowerSeries.ext fun n => (h r 1 n).trans (key r 1 n).symm)

/-- For a commutative `k`-algebra the structure of algebra over `k⟦X⟧` is Mathlib's. -/
theorem instAlgebra_eq_algebraPowerSeries {A : Type*} [CommRing A] [Algebra k A] :
    (instAlgebra : Algebra k⟦X⟧ (FormalSeries A)) = algebraPowerSeries :=
  Algebra.algebra_ext _ _ fun _ => rfl

end Hadic.FormalSeries
