/-
The virtual class of the space of stable maps as a sum over the fixed maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.LagrangeIdentity
import Canon.Lemmas.GromovWitten.VirtualClass.LocalForm

/-!
# The virtual class as a sum over the fixed maps

The virtual class of the space of stable maps to the sphere has given values at the multiples of the
classes of the fixed branch divisors.  A power of the parameter is a combination of these classes.
So the value at any class, times this power, is a sum of integrals over the fixed maps.

## Main results

* `GromovWitten.FixedMaps.HasLocalForms.T_mul_eq_sum`
-/

open AlgebraicTopology Finset StableMappingClass.Moduli StableMappingClass.Recon
open LaurentPolynomial (T)
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
  {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The virtual class as a sum over the fixed maps.**  The integrals over the maps with a fixed
branch divisor are divided by the weights of the tangent space at this divisor. -/
theorem HasLocalForms.T_mul_eq_sum (hc : HasLocalForms hd hr c) (a : MapCohomology g d) :
    T r * c a = (∑ j : Fin (r + 1), (∏ i ∈ univ.erase j, (((j : ℕ) : ℂ) - (i : ℕ)))⁻¹ •
      localForm hd j a).toLaurent := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have h := pow_mul_eq_sum_of_interpolation (m := fun j : Fin (r + 1) => ((j : ℕ) : ℂ))
    (fun j k hjk => Fin.ext (Nat.cast_injective hjk)) (t := T 1)
    (u := evenParameter (StableMap.SmallModuli g 0 d))
    (h := evenHyperplaneClass (branchMap_smul hd hr)) (c := c)
    (fun a => (congrArg c ((evenParameter _).2.commute a).eq).trans (hc.1 a)) a
  rw [LaurentPolynomial.T_pow, Fintype.card_fin, Nat.add_sub_cancel, mul_one] at h
  refine h.trans (Eq.trans (sum_congr rfl fun j _ => ?_)
    (map_sum Polynomial.toLaurentAlg _ _).symm)
  refine (congrArg (_ • ·) (Eq.trans ?_ (hc.2 j a))).trans
    (map_smul Polynomial.toLaurentAlg _ _).symm
  rw [← evenPullback_pointClass]
  exact congrArg c ((evenPullback _ (pointClass j)).2.commute a).eq

end GromovWitten.FixedMaps
