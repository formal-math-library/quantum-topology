import Canon.Lemmas.Khovanov.PoincareSeries

/-!
# Two-variable Poincaré series as an iterated sum

The generating function `∑ n (i, j) t ^ i q ^ j` of a finitely supported family of natural numbers
can be written as a sum over `i` of `t ^ i` times the graded dimension `∑ n (i, j) q ^ j`.

* `PoincareSeries.finsum_C_finsum_mul_T`: the iterated sum, with the exponents of `t` and `q`
  taken through two bijections of the integers, is a sum over pairs.
* `PoincareSeries.coeff_coeff_finsum_C_finsum`: its coefficients.
-/

namespace PoincareSeries

open LaurentPolynomial

/-- The sum over `r` of `t ^ (f r)` times the sum over `m` of `n r m q ^ (g m)`, for bijections
`f` and `g` of the integers and a finitely supported family `n` of natural numbers, is the
generating function of the family `(i, j) ↦ n (f⁻¹ i) (g⁻¹ j)`. -/
theorem finsum_C_finsum_mul_T (n : ℤ → ℤ → ℕ)
    (hn : (Function.support fun p : ℤ × ℤ => n p.1 p.2).Finite) (f g : ℤ ≃ ℤ) :
    ∑ᶠ r : ℤ, C (∑ᶠ m : ℤ, n r m • (T (g m) : ℤ[T;T⁻¹])) * (T (f r) : (ℤ[T;T⁻¹])[T;T⁻¹]) =
      ∑ᶠ p : ℤ × ℤ, n (f.symm p.1) (g.symm p.2) •
        (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]) := by
  have hsupp : (Function.support fun p : ℤ × ℤ => n (f.symm p.1) (g.symm p.2) •
      (C (T p.2) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])).Finite := by
    refine (hn.image (Prod.map f g)).subset fun p hp => ?_
    simp only [Function.mem_support, ne_eq] at hp
    refine ⟨(f.symm p.1, g.symm p.2), ?_, by simp⟩
    simp only [Function.mem_support, ne_eq]
    intro h0
    exact hp (by simp [h0])
  rw [finsum_curry _ hsupp]
  refine Eq.trans ?_ (finsum_comp_equiv f)
  refine finsum_congr fun r => ?_
  have hinner : (Function.support fun m : ℤ => n r m • (T (g m) : ℤ[T;T⁻¹])).Finite := by
    refine (hn.image Prod.snd).subset fun m hm => ?_
    simp only [Function.mem_support, ne_eq] at hm
    refine ⟨(r, m), ?_, rfl⟩
    simp only [Function.mem_support, ne_eq]
    intro h0
    exact hm (by simp [h0])
  have key := map_finsum ((AddMonoidHom.mulRight (T (f r) : (ℤ[T;T⁻¹])[T;T⁻¹])).comp
    (C : ℤ[T;T⁻¹] →+* (ℤ[T;T⁻¹])[T;T⁻¹]).toAddMonoidHom) hinner
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at key
  rw [key]
  refine Eq.trans ?_ (finsum_comp_equiv g)
  refine finsum_congr fun m => ?_
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, map_nsmul, smul_mul_assoc]

/-- The coefficient of `t ^ (f i) q ^ (g j)` in the iterated sum is `n i j`. -/
theorem coeff_coeff_finsum_C_finsum (n : ℤ → ℤ → ℕ)
    (hn : (Function.support fun p : ℤ × ℤ => n p.1 p.2).Finite) (f g : ℤ ≃ ℤ) (i j : ℤ) :
    ((∑ᶠ r : ℤ, C (∑ᶠ m : ℤ, n r m • (T (g m) : ℤ[T;T⁻¹])) *
        (T (f r) : (ℤ[T;T⁻¹])[T;T⁻¹])).coeff (f i)).coeff (g j) = (n i j : ℤ) := by
  have hn' : (Function.support fun p : ℤ × ℤ => n (f.symm p.1) (g.symm p.2)).Finite := by
    refine (hn.image (Prod.map f g)).subset fun p hp => ?_
    exact ⟨(f.symm p.1, g.symm p.2), hp, by simp⟩
  rw [finsum_C_finsum_mul_T n hn f g,
    coeff_coeff_finsum (fun p => n (f.symm p.1) (g.symm p.2)) hn' (f i) (g j)]
  simp

end PoincareSeries
