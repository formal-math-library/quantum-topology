/-
The virtual class of the space of stable maps over the fixed branch divisors.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.HurwitzNumber.FixedLocus
import Canon.Lemmas.GromovWitten.VirtualClass.LineIntegral

/-!
# The degree of the virtual class over the branch divisors

The branch map sends a stable map of genus `g` and degree `d > 0` to the sphere to its branch
divisor, of degree `r = 2 g - 2 + 2 d`.  Over `r` different points lie the covers of degree `d` with
these simple branch points.  The classes of all divisors are equal up to multiples of the parameter,
so the virtual class should have the same value over each of them: the number of these covers, one
over the number of automorphisms for each.  This file proves it for the divisors
`j [0] + (r - j) [∞]` that the multiplicative group fixes.  Only fixed maps lie over them.

## Main results

* `GromovWitten.FixedMaps.localForm_one`: the integral over the stable maps with a fixed branch
  divisor.
* `GromovWitten.FixedMaps.IsVirtualClass.apply_pointClass`: **the virtual class has the degree of
  Hurwitz** over every fixed branch divisor.
-/

open AlgebraicTopology Finset GromovWitten.TorusKnotBrane StableMappingClass.Moduli
  StableMappingClass.Recon
open scoped LaurentPolynomial Nat

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ}

/-- The integral over the stable maps with the branch divisor `j [0] + (r - j) [∞]` is the number of
covers with `r` given simple branch points.  With numbered sheets these are the sequences of `r`
transpositions of `d` letters with product one that generate a transitive group. -/
theorem localForm_one (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {j : ℕ} (hj : j ≤ r) :
    localForm hd j (1 : MapCohomology g d) =
      Polynomial.C ((factorisations (fun _ : Fin d => 1) r).ncard / d ! : ℂ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h : (sumFixedGraph g d 0 fun Γ => hurwitzWeight j Γ) = (-1) ^ k * t ^ (j + k) *
      sumFixedGraph g d 0 fun Γ =>
        if ∑ v, branchNumber Γ (.inl v) = j then lineIntegral Γ t else 0 := by
    simp only [sumFixedGraph, mul_sum, mul_div_assoc']
    refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
    split_ifs with h1
    · have h2 := sum_branchNumber_add_two hd Γ
      rw [Fintype.sum_sum_type, h1] at h2
      exact (integral_line_eq_hurwitzWeight hd Γ ht h1 (k := k) (by omega)).symm
    · rw [hurwitzWeight, if_neg h1, mul_zero]
  change Polynomial.eval t _ = Polynomial.eval t _
  rw [eval_localForm_one hd hr j ht, Polynomial.eval_C, ncard_factorisations_eq_sumFixedGraph hd hr,
    Nat.add_sub_cancel_left, h, eq_div_iff (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
  ring

/-- **The virtual class has the degree of Hurwitz** over every fixed branch divisor: its value is
the number of covers of degree `d` with `r` given simple branch points, one over the number of
automorphisms for each. -/
theorem IsVirtualClass.apply_pointClass {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
    {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} (h : IsVirtualClass hd c) (j : Fin (r + 1)) :
    c (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (pointClass j)) =
        LaurentPolynomial.C ((factorisations (fun _ : Fin d => 1) r).ncard / d ! : ℂ) := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  rw [← Polynomial.toLaurent_C, ← localForm_one hd hr (Nat.lt_succ_iff.1 j.2),
    ← ((isVirtualClass_iff_hasLocalForms hd hr).1 h).2 j 1, one_mul]

end GromovWitten.FixedMaps
