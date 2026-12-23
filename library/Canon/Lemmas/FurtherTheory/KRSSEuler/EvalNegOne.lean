/-
The Poincaré polynomial of reduced coloured homology at `t = -1`.
-/
import Canon.Lemmas.FurtherTheory.ColouredEulerOne
import Canon.Lemmas.FurtherTheory.KRSSEuler.Compare
import Canon.Lemmas.FurtherTheory.KRSSInvariance.ColouredValue

/-!
# The coloured value at `t = -1`

For a word of exponent sum zero on an odd number `n` of strands, with finite reduced coloured
homology, let `Θ` map `ℚ(a, q)` to the field of the series by `a ↦ A`, `q ↦ p = -Q⁻¹`.  Then `Θ`
of the Poincaré polynomial at `t = -1` is `(A / p) ^ (r (n - 1)) p ^ (-r (r - 1))` times the
series of the cable, and, times the trace of the symmetriser of `r` strands, it is the trace of
the cable with the symmetriser on its first block.

## Main results

* `FurtherTheory.KRSSEuler.map_eval_colouredValue`: with the series.
* `FurtherTheory.KRSSEuler.map_eval_colouredValue_mul`: with the trace.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel KnotsQuivers Module Homfly QuiverSeries.SkeinModel Homfly.ColumnColoured
open LaurentPolynomial (T)

variable {k : Type} [Field k] {N : ℕ} {M : BimoduleComplex k N} {r : ℕ}

/-- **Finitely many degrees.**  The series is then a finite sum of monomials. -/
theorem blockEuler_eq_sum (s : Finset (ℤ × ℤ × ℤ))
    (hs : ∀ x ∉ s, finrank k (ReducedBlockHomology M r x.1 x.2.1 x.2.2) = 0) :
    blockEuler M r = ∑ x ∈ s, HahnSeries.single (x.1 + 2 * x.2.1)
      ((((x.2.1 + x.2.2).negOnePow : ℤ) *
        (finrank k (ReducedBlockHomology M r x.1 x.2.1 x.2.2) : ℤ)) •
          (T (-2 * x.2.1) : LaurentPolynomial ℤ)) := by
  classical
  have hrow : ∀ p : ℤ, eulerRow M r p = ∑ x ∈ s.filter (fun x => x.1 + 2 * x.2.1 = p),
      (((x.2.1 + x.2.2).negOnePow : ℤ) *
        (finrank k (ReducedBlockHomology M r x.1 x.2.1 x.2.2) : ℤ)) •
          (T (-2 * x.2.1) : LaurentPolynomial ℤ) := by
    intro p
    unfold eulerRow
    rw [finsum_eq_sum_of_support_subset _
      (s := (s.filter fun x => x.1 + 2 * x.2.1 = p).image Prod.snd) ?_, Finset.sum_image]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [show p - 2 * x.2.1 = x.1 by linear_combination -(Finset.mem_filter.1 hx).2]
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      refine Prod.ext ?_ hxy
      have h1 := congrArg Prod.fst hxy
      omega
    · intro x hx
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p - 2 * x.1, x.1, x.2),
        Finset.mem_filter.2 ⟨?_, by ring⟩, rfl⟩)
      by_contra h
      refine hx ?_
      simp only
      rw [hs _ h]
      simp
  have hb : BddBelow (Function.support (eulerRow M r)) :=
    ((s.image fun x => x.1 + 2 * x.2.1).finite_toSet.subset fun p hp => by
      rw [Function.mem_support, hrow] at hp
      obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.1 hx⟩).bddBelow
  apply HahnSeries.ext
  funext p
  rw [blockEuler, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow, hrow, HahnSeries.coeff_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [HahnSeries.coeff_single]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

variable {F : Type*} [Field F] {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} {A Q : Fˣ}
  {K : (l : ℕ) → BimoduleComplex ℚ l} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {Θ : AQField →+* F}

/-- **The value at `t = -1` and the series.** -/
theorem map_eval_colouredValue (hA : (A : F) = ι (HahnSeries.C (T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) (hΘa : Θ AQField.a = A)
    (hΘq : Θ AQField.q = ((-Q⁻¹ : Fˣ) : F))
    (he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = 0) (hn : Even ((n : ℤ) - 1))
    (hfin : {x : ℤ × ℤ × ℤ |
      Nontrivial (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2)}.Finite) :
    Θ (RatFunc.eval (RingHom.id AQField) (-1) (colouredValue K r w)) =
      ((A : F) / ((-Q⁻¹ : Fˣ) : F)) ^ ((r : ℤ) * (n - 1)) *
        ((-Q⁻¹ : Fˣ) : F) ^ (-((r : ℤ) * (r - 1))) *
          ι (braidSeries K r (Braid.BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)))) := by
  classical
  set s := hfin.toFinset with hs
  let R : ℤ × ℤ × ℤ → ℕ := fun x =>
    finrank ℚ (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2)
  have hR : ∀ x, x ∉ s → R x = 0 := fun x hx => by
    have : Subsingleton (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2) :=
      not_nontrivial_iff_subsingleton.1 fun h => hx (hfin.mem_toFinset.2 h)
    exact finrank_zero_of_subsingleton
  rw [colouredValue, he,
    finsum_eq_sum_of_support_subset _ (s := s) (fun x hx => Finset.mem_coe.2 (by
    by_contra hx'
    exact hx (show R x • _ = 0 by rw [hR x hx', zero_smul])))]
  rw [Finset.sum_congr rfl (g := fun x => RatFunc.C ((R x : AQField) *
      ((AQField.a : AQField) ^ ((r : ℤ) * (n - 1) - 2 * x.2.1) *
        (AQField.q : AQField) ^ (-(x.1 + 2 * x.2.1 + r * (n - 1) + r * (r - 1))))) *
      RatFunc.X ^ (x.1 + x.2.1 + x.2.2 + (r : ℤ) * (n - 1))) (fun x _ => by
    rw [nsmul_eq_mul, map_mul, map_mul, map_natCast, map_zpow₀, map_zpow₀, colouredMonomial,
      mul_zero, sub_zero, sub_zero, zero_add, mul_one]
    simp only [mul_assoc]
    rfl),
    ColouredEulerOne.eval_neg_one_sum_zpow, map_sum, braidSeries_mk,
    show braidTerm K r (n * r) (cableWord r w) = colouredComplex K r w from rfl,
    blockEuler_eq_sum s hR, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_single_zsmul_T hA hQ]
  simp only [map_mul, map_zpow₀, map_natCast, map_neg, map_one, hΘa, hΘq, R]
  push_cast
  rw [Int.cast_negOnePow]
  set p : F := ((Q : F))⁻¹ with hp
  have hQ0 : (Q : F) ≠ 0 := Q.ne_zero
  have hA0 : (A : F) ≠ 0 := A.ne_zero
  have h1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hev : (-1 : F) ^ ((r : ℤ) * ((n : ℤ) - 1)) = 1 := (hn.mul_left _).neg_one_zpow
  have hev2 : (-1 : F) ^ (-((r : ℤ) * ((r : ℤ) - 1))) = 1 :=
    (Int.even_mul_pred_self _).neg.neg_one_zpow
  rw [neg_eq_neg_one_mul p, mul_zpow, mul_zpow, div_zpow, mul_zpow,
    hev, hev2, one_mul, one_mul, hp, inv_zpow', inv_zpow', inv_zpow', neg_neg, div_eq_mul_inv,
    ← zpow_neg, neg_neg]
  rw [show (-1 : F) ^ (-(x.1 + 2 * x.2.1 + (r : ℤ) * ((n : ℤ) - 1) + (r : ℤ) * ((r : ℤ) - 1))) =
      (-1 : F) ^ x.1 by
    rw [zpow_neg, zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1, hev,
      (Int.even_mul_pred_self (r : ℤ)).neg_one_zpow, (even_two_mul x.2.1).neg_one_zpow, mul_one,
      mul_one, mul_one, ← inv_zpow, inv_neg_one]]
  rw [zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1, hev, mul_one, zpow_add₀ h1]
  have hsq : (-1 : F) ^ x.1 * (-1 : F) ^ x.1 = 1 := by
    rw [← mul_zpow]
    simp
  rw [zpow_sub₀ hA0, neg_neg, show -2 * x.2.1 = -(2 * x.2.1) by ring, zpow_neg (A : F),
    zpow_add₀ hQ0, zpow_add₀ hQ0, zpow_add₀ hQ0]
  field_simp
  linear_combination
    (finrank ℚ (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2) : F) * hsq

/-- **The value at `t = -1` and the trace.** -/
theorem map_eval_colouredValue_mul (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) (hn0 : 1 ≤ n)
    (hι : Function.Injective ι) (hA : (A : F) = ι (HahnSeries.C (T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) (hΘa : Θ AQField.a = A)
    (hΘq : Θ AQField.q = ((-Q⁻¹ : Fˣ) : F))
    (he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = 0) (hn : Even ((n : ℤ) - 1))
    (hfin : {x : ℤ × ℤ × ℤ |
      Nontrivial (ReducedBlockHomology (colouredComplex K r w) r x.1 x.2.1 x.2.2)}.Finite) :
    Θ (RatFunc.eval (RingHom.id AQField) (-1) (colouredValue K r w)) *
        skeinTrace 1 A⁻¹ (-Q⁻¹) r (rowSym (-Q⁻¹) r) =
      symTrace A⁻¹ (-Q⁻¹) r (n * r)
        (Braid.BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w))) := by
  have h := mul_map_braidSeries hK hr hι hA hQ (Nat.le_mul_of_pos_left r hn0)
    (Braid.BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)))
  rw [map_eval_colouredValue hA hQ hΘa hΘq he hn hfin]
  have hp : ((-Q⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hAp : (A : F) / ((-Q⁻¹ : Fˣ) : F) ≠ 0 := div_ne_zero A.ne_zero hp
  refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero ((r : ℕ) : ℤ) hAp)
    (zpow_ne_zero ((r : ℤ) * (r - 1)) hp)) ?_
  rw [zpow_natCast, ← h, ← zpow_natCast _ (n * r), show ((n * r : ℕ) : ℤ) = r + (r : ℤ) * (n - 1) by
    push_cast; ring, zpow_add₀ hAp, zpow_natCast, zpow_neg _ ((r : ℤ) * (r - 1))]
  field_simp

end FurtherTheory.KRSSEuler
