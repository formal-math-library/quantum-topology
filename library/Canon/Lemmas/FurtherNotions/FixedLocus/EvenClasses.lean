/-
Integrals over products of spaces of stable curves, and inverses of even classes.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Mathlib.Algebra.Ring.GeomSum

/-!
# Even classes on the spaces of stable curves

Virtual localisation divides by equivariant Euler classes and integrates over products of the spaces
`M̄_{g,n}`.

## Main results

* `FurtherNotions.FixedLocus.productIntegral_prod`: integrals over products.
* `FurtherNotions.FixedLocus.inverse_algebraMap_sub`: the inverse of `ω - ψ` is a finite sum.
-/

open FurtherTheory Finset GromovWitten StableMappingClass.Moduli StableMappingClass.Recon

namespace FurtherNotions.FixedLocus

open StableNodalCurve (Moduli)

/-- **The integral over a product** of spaces of stable curves of a product of classes pulled back
from the factors is the product of their integrals. -/
theorem productIntegral_prod {N : ℕ} (gs ns : Fin N → ℕ)
    (c : ∀ i, evenRing (Moduli (gs i) (ns i))) :
    DeligneMumford.productIntegral gs ns
      (∏ i, evenPullback ⟨fun x : ∀ i, Moduli (gs i) (ns i) => x i, continuous_apply i⟩ (c i) :
        evenRing (∀ i, Moduli (gs i) (ns i))).1 =
      ∏ i, DeligneMumford.integral (gs i) (ns i) (c i).1 := by
  rw [← (DeligneMumford.existsUnique_productIntegral gs ns).choose_spec.1, ← List.prod_ofFn]
  refine congrArg _ ((map_list_prod (evenRing _).val _).trans ?_)
  rw [List.map_ofFn]
  rfl

/-- In an algebra over a field the inverse of `ω - x` for a nilpotent `x` is a finite geometric
sum. -/
theorem inverse_algebraMap_sub {k A : Type*} [Field k] [CommRing A] [Algebra k A] {x : A} {N : ℕ}
    (hx : x ^ N = 0) {ω : k} (hω : ω ≠ 0) :
    Ring.inverse (algebraMap k A ω - x) = ∑ i ∈ range N, ω⁻¹ ^ (i + 1) • x ^ i := by
  have h : (algebraMap k A ω - x) * ∑ i ∈ range N, ω⁻¹ ^ (i + 1) • x ^ i = 1 := by
    have := mul_neg_geom_sum (ω⁻¹ • x) N
    rw [smul_pow, hx, smul_zero, sub_zero] at this
    rw [← this, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_pow, pow_succ, Algebra.algebraMap_eq_smul_one, sub_mul, sub_mul, smul_mul_smul_comm,
      one_mul, one_mul, smul_mul_smul_comm, mul_smul_comm]
    congr 1
    · rw [mul_comm, mul_assoc, inv_mul_cancel₀ hω, mul_one]
    · rw [mul_comm (ω⁻¹)]
  exact Ring.inverse_unit (Units.mkOfMulEqOne _ _ h)

end FurtherNotions.FixedLocus
