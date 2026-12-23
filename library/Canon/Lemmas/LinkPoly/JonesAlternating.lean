/-
The signs of the coefficients of the Jones polynomial of an alternating diagram.
-/
import Canon.Diagram.Alternating
import Canon.Graph.Tutte
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Graph.TutteDeletionContraction
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The signs of the Jones polynomial of an alternating diagram

By Thistlethwaite's theorem the Jones polynomial of a connected alternating diagram is, up to a
sign and a power of the variable, the Tutte polynomial of a graph at `(-t, -t⁻¹)`.  The
coefficients of a Tutte polynomial are not negative (`Graph.coeff_tuttePolynomial_nonneg`), so
the coefficients of the Jones polynomial alternate in sign: in the variable `T = t ^ (1 / 2)` the
exponents of its terms differ by even numbers, and the signs of two coefficients agree when the
exponents differ by a multiple of `4` and are opposite otherwise.

## Main results

* `LinkPoly.jones_eq_aeval_tuttePolynomial_stateGraph`: Thistlethwaite's theorem, from the
  comparison of the state sum with the rank-nullity expansion of the Tutte polynomial.
* `LinkPoly.coeff_aeval_neg_T_two`: the substitution of `(-T², -T⁻²)` in a polynomial in two
  variables with coefficients that are not negative.
* `LinkPoly.exists_sign_coeff_jones_of_isAlternating`: the signs of the coefficients of the Jones
  polynomial of a connected alternating diagram.
* `LinkPoly.coeff_jones_mul_nonneg_of_isAlternating`: two coefficients whose exponents differ by a
  multiple of `4` do not have opposite signs.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **The Jones polynomial of a connected alternating diagram is a value of the Tutte polynomial**
of the state graph of its all-`B` state, up to a sign `ε` and a power `T ^ k` of the variable
`T = t ^ (1 / 2)`: the state sum of the Jones polynomial is compared, state by state, with the
expansion of the Tutte polynomial over the sets of edges (`Graph.tuttePolynomial_eq_sum_univ`),
through the rank and the nullity of a set of crossings (`Diagram.PD.rank_nullity_stateGraph`) and
the comparison of one term (`LinkPoly.jones_term_eq_tutte_term`). -/
theorem jones_eq_aeval_tuttePolynomial_stateGraph (D : PD) (o : D.Orientation) (hp : D.IsPlanar)
    (hc : D.IsConnected) (ha : D.IsAlternating) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ k : ℤ,
      jones D o = C ε * T k *
        MvPolynomial.aeval ![-T 2, -T (-2)]
          (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB := by
  refine ⟨(-1) ^ D.numCrossings, ?_,
    ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card + D.numCrossings -
      Nat.card (D.Circle fun _ => true) + 1, ?_⟩
  · rcases Nat.even_or_odd D.numCrossings with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hfin : (D.stateGraph fun _ => true).vertexSet.Finite := Set.toFinite _
  rw [Graph.tuttePolynomial_eq_sum_univ _ hfin rfl, map_sum, Finset.mul_sum]
  unfold jones jonesAt
  rw [inv_unit_T, IsUnit.unit_spec, Finset.mul_sum, ← (D.aSetEquiv).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk1, hkc, hN, hr, hn⟩ := D.rank_nullity_stateGraph hp hc ha s
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hr, hn, D.card_filter_true_aSet s]
  have key := jones_term_eq_tutte_term D.numCrossings
    (Finset.univ.filter fun c => D.sign o c = 1).card
    (Finset.univ.filter fun c => D.sign o c = -1).card (D.aSetEquiv s).card (D.numCircles s) k
    (Nat.card (D.Circle fun _ => true))
    (by simpa using Finset.card_le_univ (D.aSetEquiv s)) hk1 hkc hN
  rw [map_pow] at key
  exact key

/-- The coefficients of the Laurent polynomial `a T ^ n`. -/
theorem coeff_C_mul_T (a n k : ℤ) : (C a * T n : ℤ[T;T⁻¹]).coeff k = if n = k then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **The substitution of `(-T², -T⁻²)` in a polynomial with coefficients that are not negative.**
The result has no term of odd exponent, and its coefficient of `T ^ (2 j)` is not negative for
even `j` and not positive for odd `j`. -/
theorem coeff_aeval_neg_T_two (p : MvPolynomial (Fin 2) ℤ) (hp : ∀ m, 0 ≤ p.coeff m) (n : ℤ) :
    (¬ 2 ∣ n → (MvPolynomial.aeval ![-T 2, -T (-2)] p : ℤ[T;T⁻¹]).coeff n = 0) ∧
      ∀ j : ℤ, n = 2 * j →
        0 ≤ (j.negOnePow : ℤ) * (MvPolynomial.aeval ![-T 2, -T (-2)] p : ℤ[T;T⁻¹]).coeff n := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_induction _
    (fun q : ℤ[T;T⁻¹] => (¬ 2 ∣ n → q.coeff n = 0) ∧
      ∀ j : ℤ, n = 2 * j → 0 ≤ (j.negOnePow : ℤ) * q.coeff n) ?_ ?_ ?_
  · rintro q q' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun hn => ?_, fun j hj => ?_⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1 hn, h1' hn, add_zero]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
      exact add_nonneg (h2 j hj) (h2' j hj)
  · refine ⟨fun _ => rfl, fun j _ => ?_⟩
    rw [show (0 : ℤ[T;T⁻¹]).coeff n = 0 from rfl, mul_zero]
  · intro m _
    have hterm : algebraMap ℤ ℤ[T;T⁻¹] (p.coeff m) * ∏ i, ![-T 2, -T (-2)] i ^ m i =
        C (p.coeff m * (-1) ^ (m 0 + m 1)) * T (2 * ((m 0 : ℤ) - m 1)) := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [neg_pow, neg_pow (T (-2) : ℤ[T;T⁻¹]), T_pow, T_pow, ← C_eq_algebraMap]
      have h1 : ((-1 : ℤ[T;T⁻¹]) ^ m 0) * T (↑(m 0) * 2) * ((-1) ^ m 1 * T (↑(m 1) * -2)) =
          (-1) ^ (m 0 + m 1) * (T (↑(m 0) * 2) * T (↑(m 1) * -2)) := by
        rw [pow_add]
        ring
      have h2 : (C (p.coeff m * (-1) ^ (m 0 + m 1)) : ℤ[T;T⁻¹]) =
          C (p.coeff m) * (-1) ^ (m 0 + m 1) := by
        rw [RingHom.map_mul, RingHom.map_pow, RingHom.map_neg, RingHom.map_one]
      have h3 : (m 0 : ℤ) * 2 + (m 1 : ℤ) * -2 = 2 * ((m 0 : ℤ) - m 1) := by ring
      rw [h1, ← T_add, h2, h3, mul_assoc]
    rw [hterm, coeff_C_mul_T]
    refine ⟨fun hn => if_neg fun h => hn ⟨_, h.symm⟩, fun j hj => ?_⟩
    split_ifs with h
    · have hj' : j = (m 0 : ℤ) - m 1 := by omega
      have hs : (j.negOnePow : ℤ) * (-1) ^ (m 0 + m 1) = 1 := by
        have h2 : ((m 0 + m 1 : ℕ) : ℤ).negOnePow = j.negOnePow := by
          rw [Int.negOnePow_eq_iff, hj']
          exact ⟨m 1, by push_cast; ring⟩
        rw [← Int.coe_negOnePow_natCast, h2, ← Units.val_mul, ← Int.negOnePow_add,
          Int.negOnePow_even _ ⟨j, rfl⟩, Units.val_one]
      rw [mul_comm (p.coeff m), ← mul_assoc, hs, one_mul]
      exact hp m
    · rw [mul_zero]

/-- **The signs of the coefficients of the Jones polynomial of an alternating diagram.**  For a
connected alternating diagram in the plane there are a sign `ε` and an exponent `k` such that the
Jones polynomial, in the variable `T = t ^ (1 / 2)`, has terms of the exponents `k + 2 j` only,
and `ε (-1) ^ j` times its coefficient of `T ^ (k + 2 j)` is not negative. -/
theorem exists_sign_coeff_jones_of_isAlternating (D : PD) (o : D.Orientation) (hp : D.IsPlanar)
    (hc : D.IsConnected) (ha : D.IsAlternating) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ k : ℤ, ∀ n : ℤ,
      (¬ 2 ∣ n - k → (jones D o).coeff n = 0) ∧
        ∀ j : ℤ, n = k + 2 * j → 0 ≤ ε * (j.negOnePow : ℤ) * (jones D o).coeff n := by
  obtain ⟨ε, hε, k, hk⟩ := jones_eq_aeval_tuttePolynomial_stateGraph D o hp hc ha
  refine ⟨ε, hε, k, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := coeff_aeval_neg_T_two
    (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB
    (Graph.coeff_tuttePolynomial_nonneg _) (n - k)
  have hcoeff : (jones D o).coeff n = ε *
      (MvPolynomial.aeval ![-T 2, -T (-2)]
        (D.stateGraph fun _ : Fin D.numCrossings => true).tuttePolynomialB : ℤ[T;T⁻¹]).coeff
          (n - k) := by
    rw [hk, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]
    congr 2
    ring
  rw [hcoeff]
  refine ⟨fun hn => by rw [h1 hn, mul_zero], fun j hj => ?_⟩
  have h3 := h2 j (by omega)
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  calc (0 : ℤ) ≤ (j.negOnePow : ℤ) * _ := h3
    _ = ε * (j.negOnePow : ℤ) * (ε * _) := by
      rw [mul_mul_mul_comm, hεε, one_mul]

/-- Two coefficients of the Jones polynomial of a connected alternating diagram in the plane whose
exponents, in the variable `T = t ^ (1 / 2)`, differ by a multiple of `4` do not have opposite
signs. -/
theorem coeff_jones_mul_nonneg_of_isAlternating (D : PD) (o : D.Orientation) (hp : D.IsPlanar)
    (hc : D.IsConnected) (ha : D.IsAlternating) {a b : ℤ} (h : 4 ∣ b - a) :
    0 ≤ (jones D o).coeff a * (jones D o).coeff b := by
  obtain ⟨ε, hε, k, hk⟩ := exists_sign_coeff_jones_of_isAlternating D o hp hc ha
  by_cases ha2 : 2 ∣ a - k
  · obtain ⟨j, hj⟩ := ha2
    obtain ⟨l, hl⟩ := h
    have h1 := (hk a).2 j (by omega)
    have h2 := (hk b).2 (j + 2 * l) (by omega)
    have hs : ((j + 2 * l).negOnePow : ℤ) = (j.negOnePow : ℤ) := by
      rw [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    rw [hs] at h2
    have hu : (ε * (j.negOnePow : ℤ)) * (ε * (j.negOnePow : ℤ)) = 1 := by
      have h3 : (j.negOnePow : ℤ) * (j.negOnePow : ℤ) = 1 := by
        rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨j, rfl⟩, Units.val_one]
      have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      rw [mul_mul_mul_comm, h3, h4, one_mul]
    calc (0 : ℤ) ≤ (ε * (j.negOnePow : ℤ) * (jones D o).coeff a) *
        (ε * (j.negOnePow : ℤ) * (jones D o).coeff b) := mul_nonneg h1 h2
      _ = (jones D o).coeff a * (jones D o).coeff b := by
        rw [mul_mul_mul_comm, hu, one_mul]
  · rw [(hk a).1 ha2, zero_mul]

end LinkPoly
