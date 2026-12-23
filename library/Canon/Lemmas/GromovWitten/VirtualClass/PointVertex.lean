/-
The polynomials near the end of a cover.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.RootSums
import Canon.Lemmas.GromovWitten.BranchMap.PolarVector

/-!
# The end of one cover

Near a point where one cover of degree `d` ends, a map to the sphere is a monic polynomial of
degree `d`.  A translation removes its term of degree `d - 1`.  The other coefficients are
coordinates.  The branch points are the critical values.  Their power sums are continuous in the
coefficients, and they are all zero for the power `z ^ d` only.

## Main definitions

* `GromovWitten.criticalValues`: the critical values of a polynomial.
* `GromovWitten.centredPolynomial`: the polynomial with given coefficients.

## Main results

* `GromovWitten.continuous_powerSum_criticalValues`: continuity.
* `GromovWitten.criticalValues_centredPolynomial`: homogeneity.
* `GromovWitten.eq_zero_of_criticalValues`: all critical values are zero for the power only.
-/

open Polynomial Finset

noncomputable section

namespace GromovWitten

/-- The **critical values** of a polynomial, with their multiplicities. -/
def criticalValues (P : ℂ[X]) : Multiset ℂ :=
  P.derivative.roots.map P.eval

theorem card_criticalValues (P : ℂ[X]) :
    Multiset.card (criticalValues P) = P.natDegree - 1 := by
  rw [criticalValues, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, natDegree_derivative]

/-- The critical values when the roots are multiplied. -/
theorem criticalValues_scaleRoots (P : ℂ[X]) {s : ℂ} (hs : s ≠ 0) :
    criticalValues (P.scaleRoots s) = (criticalValues P).map (s ^ P.natDegree * ·) := by
  rw [criticalValues, criticalValues, derivative_scaleRoots, roots_scaleRoots _ hs.isUnit,
    Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ => scaleRoots_eval_mul P w s

/-- If zero is the only critical value, the polynomial is a power. -/
theorem exists_eq_pow_of_criticalValues {P : ℂ[X]} (hP : P.Monic) (hd : 0 < P.natDegree)
    (h : ∀ b ∈ criticalValues P, b = 0) : ∃ w, P = (X - C w) ^ P.natDegree := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 hd).ne'
  have h1 := eq_X_pow_of_eval_roots_derivative (hP.comp_X_add_C w) (by simpa using hw)
    fun z hz => by
      have hz' := isRoot_of_mem_roots hz
      rw [derivative_comp, IsRoot, eval_mul, eval_comp] at hz'
      have hz0 : P.derivative ≠ 0 := fun h0 => hd.ne' (derivative_eq_zero.1 h0)
      rw [eval_comp]
      exact h _ (Multiset.mem_map_of_mem _ ((mem_roots hz0).2 (by simpa using hz')))
  refine ⟨w, ?_⟩
  have h2 := congrArg (fun Q => Q.comp (X - C w)) h1
  simpa [comp_assoc, natDegree_comp] using h2

variable {T : Type*} [TopologicalSpace T]

/-- The coefficients of the powers of a polynomial are continuous in its coefficients. -/
theorem continuous_coeff_pow {P : T → ℂ[X]} (hP : ∀ j, Continuous fun x => (P x).coeff j)
    (m j : ℕ) : Continuous fun x => (P x ^ m).coeff j := by
  induction m generalizing j with
  | zero => simpa only [pow_zero] using continuous_const
  | succ m ih =>
    simp only [pow_succ, coeff_mul]
    exact continuous_finsetSum _ fun a _ => (ih a.1).mul (hP a.2)

/-- The sum of the values of a polynomial at the roots of another one. -/
theorem sum_map_eval (Q : ℂ[X]) (B : Multiset ℂ) {N : ℕ} (hN : Q.natDegree ≤ N) :
    (B.map Q.eval).sum = ∑ j ∈ range (N + 1), Q.coeff j * powerSum j B := by
  simp only [powerSum_apply, ← Multiset.sum_map_mul_left]
  rw [← Multiset.sum_map_sum]
  exact congrArg _ (Multiset.map_congr rfl fun w _ => eval_eq_sum_range' (Nat.lt_succ_of_le hN) w)

/-- **Continuity** of the power sums of the critical values. -/
theorem continuous_powerSum_criticalValues {P : T → ℂ[X]} {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, (P x).natDegree = d) (hmonic : ∀ x, (P x).Monic)
    (hP : ∀ j, Continuous fun x => (P x).coeff j) (m : ℕ) :
    Continuous fun x => powerSum m (criticalValues (P x)) := by
  have h1 : ∀ j, Continuous fun x => powerSum j (P x).derivative.roots := fun j =>
    continuous_powerSum_roots (d := d - 1) (c := d) (Nat.cast_ne_zero.2 hd.ne')
      (fun x => by rw [natDegree_derivative, hdeg])
      (fun x => by
        rw [leadingCoeff, natDegree_derivative, hdeg, coeff_derivative, Nat.sub_add_cancel hd,
          ← hdeg x, (hmonic x).coeff_natDegree, one_mul]
        rw [hdeg]
        push_cast [Nat.cast_sub hd]
        ring)
      (fun j => by
        simp only [coeff_derivative]
        exact (hP (j + 1)).mul continuous_const) j
  have h2 : ∀ x, powerSum m (criticalValues (P x)) =
      ∑ j ∈ range (m * d + 1), (P x ^ m).coeff j * powerSum j (P x).derivative.roots := fun x => by
    rw [← sum_map_eval _ _ ((natDegree_pow_le (p := P x) (n := m)).trans_eq (by rw [hdeg])),
      criticalValues, powerSum_apply, Multiset.map_map]
    simp only [Function.comp_def, eval_pow]
  simp only [h2]
  exact continuous_finsetSum _ fun j _ => (continuous_coeff_pow hP m j).mul (h1 j)

/-- The monic polynomial of degree `d` without a term of degree `d - 1` in which `a i` is the
coefficient of `X ^ i`. -/
def centredPolynomial (d : ℕ) (a : Fin (d - 1) → ℂ) : ℂ[X] :=
  X ^ d + ∑ i : Fin (d - 1), C (a i) * X ^ (i : ℕ)

variable {d : ℕ}

theorem coeff_centredPolynomial (a : Fin (d - 1) → ℂ) (l : ℕ) :
    (centredPolynomial d a).coeff l =
      if l = d then 1 else if h : l < d - 1 then a ⟨l, h⟩ else 0 := by
  rw [centredPolynomial, coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hl : l = d
  · rw [if_pos hl, if_pos hl, sum_eq_zero, add_zero]
    exact fun j _ => if_neg (by omega)
  · rw [if_neg hl, if_neg hl, zero_add]
    split_ifs with h
    · exact (sum_eq_single ⟨l, h⟩ (fun j _ hj => if_neg fun h' => hj (Fin.ext h'.symm))
        fun h => absurd (mem_univ _) h).trans (if_pos rfl)
    · exact sum_eq_zero fun j _ => if_neg (by omega)

/-- The degree of the polynomial. -/
theorem natDegree_centredPolynomial (a : Fin (d - 1) → ℂ) : (centredPolynomial d a).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun l hl => by
    rw [coeff_centredPolynomial, if_neg (by omega), dif_neg (by omega)]) (by
    rw [coeff_centredPolynomial, if_pos rfl]
    exact one_ne_zero)

theorem monic_centredPolynomial (a : Fin (d - 1) → ℂ) : (centredPolynomial d a).Monic := by
  rw [Monic, leadingCoeff, natDegree_centredPolynomial, coeff_centredPolynomial, if_pos rfl]

/-- The polynomial with scaled roots. -/
theorem scaleRoots_centredPolynomial (a : Fin (d - 1) → ℂ) (s : ℂ) :
    (centredPolynomial d a).scaleRoots s = centredPolynomial d fun j => s ^ (d - j) * a j := by
  ext l
  rw [coeff_scaleRoots, natDegree_centredPolynomial, coeff_centredPolynomial,
    coeff_centredPolynomial]
  split_ifs with h h'
  · simp [h]
  · rw [mul_comm]
  · exact zero_mul _

/-- The polynomial with the coefficients zero. -/
theorem centredPolynomial_zero : centredPolynomial d 0 = X ^ d := by
  simp [centredPolynomial]

/-- Zero is the only critical value of a power. -/
theorem criticalValues_X_pow (hd : 0 < d) : criticalValues (X ^ d) = .replicate (d - 1) 0 := by
  rw [criticalValues, derivative_X_pow, roots_C_mul _ (Nat.cast_ne_zero.2 hd.ne'),
    roots_X_pow, Multiset.nsmul_singleton, Multiset.map_replicate, eval_pow, eval_X,
    zero_pow hd.ne']

/-- **Homogeneity** of the critical values. -/
theorem criticalValues_centredPolynomial (hd : 0 < d) (a : Fin (d - 1) → ℂ) (s : ℂ) :
    criticalValues (centredPolynomial d fun j => s ^ (d - j) * a j) =
      (criticalValues (centredPolynomial d a)).map (s ^ d * ·) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h : (fun j : Fin (d - 1) => (0 : ℂ) ^ (d - (j : ℕ)) * a j) = 0 := funext fun j => by
      rw [zero_pow (by omega), zero_mul]
      rfl
    rw [h, centredPolynomial_zero, criticalValues_X_pow hd, zero_pow hd.ne']
    simp [card_criticalValues, natDegree_centredPolynomial]
  · rw [← scaleRoots_centredPolynomial, criticalValues_scaleRoots _ hs, natDegree_centredPolynomial]

/-- **Zero is the only critical value** of a power only. -/
theorem eq_zero_of_criticalValues (hd : 0 < d) {a : Fin (d - 1) → ℂ}
    (h : criticalValues (centredPolynomial d a) = .replicate (d - 1) 0) : a = 0 := by
  obtain ⟨w, hw⟩ := exists_eq_pow_of_criticalValues (monic_centredPolynomial a)
    (by rwa [natDegree_centredPolynomial]) fun b hb => Multiset.eq_of_mem_replicate (h ▸ hb)
  rw [natDegree_centredPolynomial] at hw
  obtain rfl | hd := Nat.eq_or_lt_of_le hd
  · exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
  have h1 := congrArg (fun P => P.coeff (d - 1)) hw
  simp only [coeff_centredPolynomial, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at h1
  rw [if_neg (by omega), dif_neg (lt_irrefl _), Nat.sub_sub_self hd.le, pow_one, zero_eq_mul,
    neg_eq_zero, or_iff_left (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')] at h1
  rw [h1, C_0, sub_zero] at hw
  funext j
  have h2 := congrArg (fun P => P.coeff j) hw
  simpa [coeff_centredPolynomial, coeff_X_pow, show (j : ℕ) ≠ d by omega] using h2

end GromovWitten
