import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Cone
import Canon.Published2.MonomialOrder

/-!
# The cone of the products of factors `A⁻¹`

The proofs use the set of the monomials that are products of factors `A_{i,a}⁻¹`. These are the
monomials below the trivial one, and a monomial is below another exactly if their quotient is such a
product.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.MonomialOrder

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
  {m m' : I × ℂˣ →₀ ℤ}

/-- A monomial is below another exactly if their quotient is a product of factors `A_{i,a}⁻¹`. -/
theorem sub_mem_lowerCone_iff : m - m' ∈ lowerCone C q ↔ MonomialOrder.IsBelow C q m m' := by
  have h : (Set.range fun x : I × ℂˣ => -aExponent C q x.1 x.2) =
      -Set.range fun x : I × ℂˣ => aExponent C q x.1 x.2 := Set.ext fun y => by
    simp [neg_eq_iff_eq_neg]
  rw [lowerCone, h, AddSubmonoid.mem_closure_neg, neg_sub, MonomialOrder.IsBelow]

/-- The products of factors `A_{i,a}⁻¹` are the monomials below the trivial one. -/
theorem mem_lowerCone_iff : m ∈ lowerCone C q ↔ MonomialOrder.IsBelow C q m 0 := by
  rw [← sub_mem_lowerCone_iff, sub_zero]

end Published2.Links.MonomialOrder
