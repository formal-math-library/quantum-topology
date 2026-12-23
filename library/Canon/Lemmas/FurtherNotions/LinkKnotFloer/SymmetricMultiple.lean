/-
Lemmas only: Laurent polynomials that agree up to a power of the variable.
-/
import Canon.Lemmas.LinkPoly.AlexanderSymmetry

/-!
# Symmetric Laurent polynomials

Two Laurent polynomials that agree up to a power of the variable are equal if one of them is
symmetric and the other one is symmetric up to sign.  The Euler characteristic of the knot Floer
homology of a link is symmetric up to sign, as the Conway polynomial has exponents of one parity
only.

## Main results

* `FurtherNotions.LinkKnotFloer.eq_of_eq_T_mul`: the comparison.
* `FurtherNotions.LinkKnotFloer.exists_invert_eq_of_mapDomain_eq`: symmetry up to sign.
-/

open LaurentPolynomial

namespace FurtherNotions.LinkKnotFloer

/-- **Comparison.**  A symmetric Laurent polynomial that is a power of the variable times one which
is symmetric up to sign is equal to it. -/
theorem eq_of_eq_T_mul {f g : ℤ[T;T⁻¹]} {k : ℤ} {ε : ℤˣ} (h : f = T k * g) (hf : invert f = f)
    (hg : invert g = (ε : ℤ) • g) : f = g := by
  have hfg : ∀ b, f.coeff (k + b) = g.coeff b := fun b => by
    rw [h, T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  have hshift : ∀ b, g.coeff b ≠ 0 → g.coeff (b + 2 * k) ≠ 0 := fun b hb h0 => hb <| by
    have h₁ : g.coeff b = g.coeff (-(b + 2 * k)) :=
      (hfg b).symm.trans <| (congrArg (fun q => q.coeff (k + b)) hf).symm.trans <|
        (invert_apply f _).trans <| (congrArg f.coeff (by ring)).trans (hfg _)
    have h₂ := congrArg (fun q => q.coeff (b + 2 * k)) hg
    simp only [invert_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero] at h₂
    rw [h₁, h₂]
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [h, mul_zero]
  have hs : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 =>
    hg0 (AddMonoidAlgebra.ext h0)
  have h₁ := Finset.le_max' _ _ (Finsupp.mem_support_iff.2
    (hshift _ (Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs))))
  have h₂ := Finset.min'_le _ _ (Finsupp.mem_support_iff.2
    (hshift _ (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs))))
  obtain rfl : k = 0 := by omega
  rw [h, T_zero, one_mul]

/-- A Laurent polynomial is symmetric up to sign if, with all exponents doubled, it is that of the
Euler characteristic of a link. -/
theorem exists_invert_eq_of_mapDomain_eq {χ : ℤ[T;T⁻¹]} {m : ℕ} {D : Diagram.PD} {o : D.Orientation}
    (h : AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) χ =
      (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o) :
    ∃ ε : ℤˣ, invert χ = (ε : ℤ) • χ := by
  obtain ⟨ε, hε⟩ := LinkPoly.exists_invert_symmetrizedAlexander D o
  have hcoeff : ∀ i : ℤ, ((T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o).coeff
      (2 * i) = χ.coeff i := fun i => by
    rw [← h, AddMonoidAlgebra.coeff_mapDomain]
    exact Finsupp.mapDomain_apply (mul_right_injective₀ two_ne_zero) _ i
  have hp : invert ((T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o) =
      (((-1) ^ m * ε : ℤˣ) : ℤ) •
        ((T (-1) - T 1 : ℤ[T;T⁻¹]) ^ m * LinkPoly.symmetrizedAlexander D o) := by
    rw [_root_.map_mul, map_pow, map_sub, invert_T, invert_T, neg_neg, hε, ← neg_sub (T (-1)) (T 1),
      neg_pow, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  refine ⟨(-1) ^ m * ε, LaurentPolynomial.ext fun i => ?_⟩
  have h₁ := congrArg (fun q => q.coeff (2 * i)) hp
  simp only [invert_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h₁ ⊢
  rw [← hcoeff, ← hcoeff, ← h₁, mul_neg]

end FurtherNotions.LinkKnotFloer
