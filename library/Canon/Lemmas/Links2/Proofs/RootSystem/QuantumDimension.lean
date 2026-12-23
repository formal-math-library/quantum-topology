import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionLaurent
import Canon.RootSystem.QuantumDimension

/-!
# The quantum dimension as a sum over weights and as a product over roots

The official quantum dimension of a simple module of dominant highest weight is a product over the
positive roots in `ℚ(v)`.  `Canon.CartanDatum.dimensionLaurent` is the sum of `v ^ (μ | 2ρ)` over
the weights `μ` of a basis of the module.  By Weyl's formula they agree for the Cartan datum of
every simple Lie algebra.

## Main results

* `weylProduct_toOther`: the products over the positive roots in the two parts of the library.
* `eval₂_dimensionLaurent`: the Laurent polynomial is the quantum dimension.
-/

open QuantumGroup QuantumGroup.CartanDatum
open scoped LaurentPolynomial

noncomputable section

namespace Published2.Links.QuantumDimension

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The variable `v`, as a unit of `ℚ(v)`. -/
def var : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The product over the positive roots that stands in Weyl's formula. -/
theorem weylProduct_toOther (x : I → ℤ) :
    C.toOther.weylProduct var x =
      ∏ᶠ α ∈ C.positiveRoots,
        ((RatFunc.X : RatFunc ℚ) ^ C.form α x - RatFunc.X ^ (-C.form α x)) := by
  rw [Canon.CartanDatum.weylProduct]
  refine finprod_mem_eq_of_bijOn (fun β => ⇑β) ⟨fun β hβ => C.mem_positiveRoots_toOther.1 hβ,
    DFunLike.coe_injective.injOn, fun α hα => ⟨Finsupp.equivFunOnFinite.symm α,
      C.mem_positiveRoots_toOther.2 (by simpa using hα), by simp⟩⟩ fun β _ => ?_
  simp [weightPairing_toOther, var]

/-- **The Laurent polynomial of the weights is the official quantum dimension** of the simple module
of highest weight `n`, for the Cartan datum of a simple Lie algebra. -/
theorem eval₂_dimensionLaurent (hC : C.IsSimple) (n : I → ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) var (C.toOther.dimensionLaurent n) =
      C.quantumDimension fun i => (n i : ℤ) := by
  have hD := (C.isSimple_toOther hC).1
  have hfin := hC.1.finite_positiveRoots
  have hdom : C.IsDominant fun i => (n i : ℤ) := fun i => Int.natCast_nonneg _
  rw [hD.eval₂_dimensionLaurent, quantumDimension, if_pos ⟨hC, hdom⟩,
    finprod_mem_div_distrib _ _ hfin, ← weylProduct_toOther, ← weylProduct_toOther]
  refine eq_div_of_mul_eq ?_ (Canon.LusztigSpecialisation.trace_pivotalElement_mul_weylProduct
    var hD n)
  rw [weylProduct_toOther, finprod_mem_eq_finite_toFinset_prod _ hfin]
  refine Finset.prod_ne_zero_iff.2 fun α hα => RatFunc.X_zpow_sub_X_zpow_neg_ne_zero ?_
  have hα' := hfin.mem_toFinset.1 hα
  exact (C.form_pos hα'.2 (ne_zero_of_mem_roots hα'.1) fun _ => Int.one_pos).ne'

end Published2.Links.QuantumDimension
