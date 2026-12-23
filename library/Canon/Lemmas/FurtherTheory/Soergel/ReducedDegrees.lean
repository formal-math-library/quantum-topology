import Canon.Lemmas.Soergel.Yified.Lefschetz.Symmetry
import Canon.Lemmas.Soergel.Yified.ReducedRanks
import Canon.Lemmas.Soergel.Yified.TautologicalStabilisation
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Ranks of reduced homology and sums of monomials

A Poincaré polynomial is a sum of monomials whose coefficients are ranks, and the ranks are found
from it again.  The `a`-degrees of reduced homology obey the inequality of Morton and of Franks and
Williams, and a crossing of either sign on two strands has the ranks of the unknot.

## Main results

* `FurtherTheory.coeff_coeff_finsum`: the coefficients of a sum of monomials.
* `FurtherTheory.reducedPiece_eq_bot`: the inequality of Morton, Franks and Williams.
* `FurtherTheory.finrank_reducedPiece_crossing`: the ranks for one crossing on two strands.
-/

open LaurentPolynomial (T C)
open Soergel

noncomputable section

namespace FurtherTheory

/-- The coefficients of the monomial `c a^i t^l` at `x = (i, l)`. -/
theorem coeff_coeff_smul_monomial (c : ℕ) (i l : ℤ) (x : ℤ × ℤ) :
    ((c • (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))).coeff l).coeff i =
      if x = (i, l) then (c : ℤ) else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases h1 : x.2 = l <;> by_cases h2 : x.1 = i <;> simp [h1, h2, Prod.ext_iff]

/-- The coefficients of a sum of monomials, finitely many of which are not zero. -/
theorem coeff_coeff_finsum {c : ℤ × ℤ → ℕ} (h : (Function.support fun x : ℤ × ℤ =>
      c x • (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))).Finite) (i l : ℤ) :
    ((∑ᶠ x : ℤ × ℤ, c x • (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))).coeff
      l).coeff i = c (i, l) := by
  rw [finsum_eq_sum _ h, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_coeff_smul_monomial]
  rw [Finset.sum_eq_single (i, l) (fun x _ hx => if_neg hx) fun hx => ?_, if_pos rfl]
  rw [Set.Finite.mem_toFinset, Function.notMem_support] at hx
  exact (coeff_coeff_smul_monomial _ i l (i, l)).symm.trans
    (congrArg (fun p : LaurentPolynomial (LaurentPolynomial ℤ) => (p.coeff l).coeff i) hx)

/-- If a sum of monomials is a single monomial, then so are its terms. -/
theorem eq_ite_of_finsum_eq {c : ℤ × ℤ → ℕ} {x : ℤ × ℤ}
    (h : ∑ᶠ y : ℤ × ℤ, c y • (C (T y.1) * T y.2 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (T x.1) * T x.2) (y : ℤ × ℤ) : c y = if x = y then 1 else 0 := by
  have hx := coeff_coeff_smul_monomial 1 y.1 y.2 x
  rw [one_smul, ← h, coeff_coeff_finsum (by_contra fun hs => ?_)] at hx
  · exact_mod_cast hx
  · have h1 := coeff_coeff_smul_monomial 1 x.1 x.2 x
    rw [one_smul, ← h, finsum_of_infinite_support hs, if_pos rfl] at h1
    exact zero_ne_one h1

/-- Monomials in `a` and `t` differ when their exponents do. -/
theorem monomial_injective : Function.Injective fun x : ℤ × ℤ =>
    (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ)) := fun x y h => by
  have hx := coeff_coeff_smul_monomial 1 y.1 y.2 x
  rw [one_smul, show C (T x.1) * T x.2 = C (T y.1) * T y.2 from h,
    ← one_smul ℕ (C (T y.1) * T y.2), coeff_coeff_smul_monomial, if_pos rfl] at hx
  by_contra hne
  rw [if_neg hne] at hx
  exact one_ne_zero hx

/-- **The inequality of Morton, Franks and Williams**: for a braid on `n` strands with exponent sum
`e` the `a`-degrees of reduced homology lie between `e - n + 1` and `e + n - 1`. -/
theorem reducedPiece_eq_bot {k : Type} [Field k] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (r : Fin n) {e : ℤ} (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e)
    {a q t : ℤ} (h : a < e - n + 1 ∨ e + n - 1 < a) : reducedPiece k n w r a q t = ⊥ := by
  simp only [reducedPiece, iSup_eq_bot, he]
  exact fun a' j b ha _ _ => basepointPiece_erase_eq_bot r a' j b (by omega)

/-- The right-handed trefoil has one class of quantum degree `-2`, of degree `(2, -2, 0)`. -/
theorem finsum_finrank_trefoil {R : Type} [AddCommMonoid R] (g : ℤ × ℤ → R) :
    ∑ᶠ x : ℤ × ℤ, Module.finrank ℚ
      (reducedPiece ℚ 2 (List.replicate 3 (0, true)) 0 x.1 (-2) x.2) • g x = g (2, 0) := by
  rw [finsum_eq_single _ ((2, 0) : ℤ × ℤ) fun x hx => by
    rw [finrank_reducedPiece_trefoil, if_neg, zero_smul]
    simp only [Prod.ext_iff, ne_eq] at hx ⊢
    omega, finrank_reducedPiece_trefoil, if_pos (Or.inl rfl), one_smul]

/-- A crossing of either sign on two strands has the ranks of the unknot. -/
theorem finrank_reducedPiece_crossing (k : Type) [Field k] [CharZero k] (b : Bool) (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 2 [(0, b)] 0 a q t) =
      if (a, q, t) = (0, 0, 0) then 1 else 0 := by
  have hσ : ∀ i, (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), b)])))⁻¹.SameCycle (0 : Fin 2) i := fun i => by
    rw [← Braid.strandPerm_eq_toPerm_inv]
    fin_cases i
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by cases b <;> decide⟩
  obtain ⟨e, -, he⟩ := exists_reducedPieceEquiv_of_tautologicalRel k _ _
    (tautologicalRel_stabilisation k 1 one_pos [] b (fun _ => (0 : Fin 1)) fun _ => 0) 0
    hσ 0 fun i => (Subsingleton.elim 0 i) ▸ Equiv.Perm.SameCycle.refl _ _
  exact ((e.submoduleMap _).finrank_eq.trans
    (congrArg (fun S : Submodule k _ => Module.finrank k S) (he a q t))).trans
      (finrank_reducedPiece_unknot k a q t)

end FurtherTheory
