import Canon.Lemmas.FurtherTheory.Soergel.FiniteParts
import Canon.Lemmas.FurtherTheory.Soergel.ReducedDegrees
import Canon.Soergel.ReducedPoincare

/-!
# Symmetry and values of the reduced Poincaré series

The coefficients of the series are the ranks of reduced homology, so a finite set of degrees with
rank one gives the series as a sum of monomials, among them that of the right-handed trefoil.
Equal ranks in the degrees `(a, q, t)` and `(a, -q, t - q)` make the series fixed by
`q ↦ q⁻¹ t⁻¹`, coefficient by coefficient; a crossing of either sign on two strands has the series
`1` of the unknot.

## Main results

* `FurtherTheory.coeff_reducedPoincareSeries`.
* `FurtherTheory.reducedPoincareSeries_eq_sum`.
* `FurtherTheory.reducedPoincareSeries_coeff_neg`.
* `FurtherTheory.reducedPoincareSeries_trefoil`.
* `FurtherTheory.reducedPoincareSeries_crossing`.
-/

open LaurentPolynomial (T C)
open Soergel

noncomputable section

namespace FurtherTheory

variable {k : Type} [Field k] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {r : Fin n}

/-- In each power of `q` only finitely many monomials occur. -/
theorem finite_support_reducedPoincareSeries (w : List (Fin (n - 1) × Bool))
    (r : Fin n) (j : ℤ) : (Function.support fun x : ℤ × ℤ =>
      Module.finrank k (reducedPiece k n w r x.1 j x.2) •
        (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))).Finite :=
  (finite_reducedPiece w r j).subset fun x hx hb => hx (by
    change Module.finrank k (reducedPiece k n w r x.1 j x.2) • _ = _
    rw [hb, finrank_bot, zero_smul])

/-- The coefficient of `a^i q^j t^l` is the rank of the part of degree `(i, j, l)` of the reduced
homology. -/
theorem coeff_reducedPoincareSeries (w : List (Fin (n - 1) × Bool)) (r : Fin n) (i j l : ℤ) :
    (((reducedPoincareSeries k n w r).coeff j).coeff l).coeff i =
      Module.finrank k (reducedPiece k n w r i j l) := by
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow]
  exact coeff_coeff_finsum (finite_support_reducedPoincareSeries w r j) i l

/-- If reduced homology has rank one in the degrees of a finite set and vanishes in the others, the
Poincaré series is the sum of the monomials of these degrees. -/
theorem reducedPoincareSeries_eq_sum (S : Finset (ℤ × ℤ × ℤ)) (h : ∀ a q t : ℤ,
      Module.finrank k ↥(reducedPiece k n w r a q t) = if (a, q, t) ∈ S then 1 else 0) :
    reducedPoincareSeries k n w r =
      ∑ x ∈ S, HahnSeries.single x.2.1 (C (T x.1) * T x.2.2) := by
  refine HahnSeries.ext (funext fun j => ?_)
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_sum,
    finsum_eq_finsetSum_of_support_subset _
      (s := (S.filter fun x => x.2.1 = j).image fun x => (x.1, x.2.2)) fun x hx => ?_,
    Finset.sum_image fun x hx y hy hxy => ?_, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [HahnSeries.coeff_single]
    by_cases hj : j = x.2.1
    · subst hj
      rw [h, if_pos rfl, if_pos rfl, if_pos hx, one_smul]
    · rw [if_neg hj, if_neg (Ne.symm hj)]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hx hy hxy
    exact Prod.ext hxy.1 (Prod.ext (hx.2.trans hy.2.symm) hxy.2)
  · have hx' : Module.finrank k ↥(reducedPiece k n w r x.1 j x.2) ≠ 0 := left_ne_zero_of_smul hx
    rw [h] at hx'
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(x.1, j, x.2), Finset.mem_filter.2 ⟨(ite_ne_right_iff.1 hx').1, rfl⟩, rfl⟩)

/-- If the ranks of reduced homology agree in the degrees `(a, q, t)` and `(a, -q, t - q)`, then
the coefficient of `q ^ m` is that of `q ^ (-m)` times `t ^ m`. -/
theorem reducedPoincareSeries_coeff_neg
    (h : ∀ a q t : ℤ, Module.finrank k ↥(reducedPiece k n w r a q t) =
      Module.finrank k ↥(reducedPiece k n w r a (-q) (t - q))) (m : ℤ) :
    (reducedPoincareSeries k n w r).coeff m =
      (reducedPoincareSeries k n w r).coeff (-m) * T m := by
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow, finsum_mul]
  refine finsum_eq_of_bijective (fun x => (x.1, x.2 - m))
    ((Equiv.refl ℤ).prodCongr (Equiv.subRight m)).bijective fun x => ?_
  rw [h x.1 m x.2, smul_mul_assoc, mul_assoc (C _), ← LaurentPolynomial.T_add, sub_add_cancel]

/-- The series of the unknot is `1`. -/
theorem reducedPoincareSeries_unknot : reducedPoincareSeries ℚ 1 [] 0 = 1 := by
  rw [reducedPoincareSeries_eq_sum {(0, 0, 0)} fun a q t => by
    rw [finrank_reducedPiece_unknot]; simp]
  simp

/-- The series of the right-handed trefoil is `a² q⁻² + a² q² t² + a⁴ t³`. -/
theorem reducedPoincareSeries_trefoil :
    reducedPoincareSeries ℚ 2 (List.replicate 3 (0, true)) 0 =
      HahnSeries.single (-2) (C (T 2)) + HahnSeries.single 2 (C (T 2) * T 2) +
        HahnSeries.single 0 (C (T 4) * T 3) := by
  rw [reducedPoincareSeries_eq_sum {(2, -2, 0), (2, 2, 2), (4, 0, 3)} fun a q t => by
    rw [finrank_reducedPiece_trefoil]; simp]
  simp [add_assoc]

/-- A crossing of either sign on two strands has the series of the unknot. -/
theorem reducedPoincareSeries_crossing (b : Bool) :
    reducedPoincareSeries ℚ 2 [(0, b)] 0 = reducedPoincareSeries ℚ 1 [] 0 := by
  rw [reducedPoincareSeries_unknot, reducedPoincareSeries_eq_sum {(0, 0, 0)} fun a q t => by
    rw [finrank_reducedPiece_crossing]; simp]
  simp

end FurtherTheory
