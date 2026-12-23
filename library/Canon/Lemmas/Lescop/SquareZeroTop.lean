/-
The coefficient of the product of all the variables and the solution of `H = E + E y H`.
-/
import Canon.Lemmas.Lescop.BorderedDet
import Canon.Lemmas.Lescop.SquareFreeSum

/-!
# Variables of square zero, one at a time

For variables `y` of square zero the solution of `H = E + E y H` and `det (1 - y E)` depend on the
variable `y j` through a rank one term, so that `det (1 - y E) · H a j` and
`det (1 - y E) · H j a` do not depend on it.

## Main definitions

* `Lescop.topCoeff`: the coefficient of the product of all the variables in the square-zero ring.
* `Lescop.killHom`: the endomorphism of the square-zero ring that removes one variable.

## Main results

* `Lescop.resolvent_unique`, `Lescop.resolvent_symm`
* `Lescop.resolvent_eq_update`, `Lescop.det_one_sub_mul_eq_update`: the rank one term.
* `Lescop.topCoeff_mul_det_mul_resolvent`: a product without the variable `j` has top
  coefficient zero.
-/

noncomputable section

namespace Lescop

open Finset

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R] {y : κ → R}
  {E H : Matrix κ κ R}

/-- The solution of `H = E + E y H` is unique, also up to a factor that does not see the
difference of two variables. -/
theorem resolvent_unique (hy : ∀ i, y i * y i = 0) {y' : κ → R} {H' : Matrix κ κ R}
    (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j)
    (hH' : ∀ i j, H' i j = E i j + ∑ m, E i m * y' m * H' m j) {c : R}
    (hc : ∀ m, c * y' m = c * y m) (i j : κ) : c * H i j = c * H' i j := by
  have h0 : ∀ i, c * H i j - c * H' i j = ∑ m, E i m * (y m * (c * H m j - c * H' m j)) := by
    intro i
    rw [hH, hH', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination (-(E i m * H' m j)) * hc m
  have hz : ∀ m, y m * (c * H m j - c * H' m j) = 0 :=
    eq_zero_of_eq_mul_sum hy (fun i m => E i m) fun i => by rw [← h0 i]
  refine sub_eq_zero.1 ((h0 i).trans (Finset.sum_eq_zero fun m _ => ?_))
  rw [hz, mul_zero]

/-- The equation in matrices. -/
theorem resolvent_matrix_eq (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j) :
    H = E + E * Matrix.diagonal y * H := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, hH i j]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => by rw [Matrix.mul_diagonal])

/-- The solution for a symmetric matrix is symmetric. -/
theorem resolvent_symm (hy : ∀ i, y i * y i = 0) (hE : ∀ i j, E i j = E j i)
    (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j) (i j : κ) : H i j = H j i := by
  have hd := resolvent_matrix_eq hH
  have ht : H.transpose = E + H.transpose * Matrix.diagonal y * E := by
    conv_lhs => rw [hd]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, show E.transpose = E from Matrix.ext fun i j => hE j i,
      ← Matrix.mul_assoc]
  have hcomm : E * Matrix.diagonal y * H.transpose = H.transpose * Matrix.diagonal y * E := by
    have hu : IsUnit (1 - E * Matrix.diagonal y).det := by
      rw [Matrix.det_one_sub_mul_comm]
      exact isUnit_det_one_sub_mul hy E
    have hu' : IsUnit (1 - Matrix.diagonal y * E).det := isUnit_det_one_sub_mul hy E
    have h1 : H.transpose * (1 - Matrix.diagonal y * E) = E := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_iff_eq_add]
      exact ht
    have h2 : (1 - E * Matrix.diagonal y) * E = E * (1 - Matrix.diagonal y * E) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have h3 : (1 - E * Matrix.diagonal y) * H.transpose * (1 - Matrix.diagonal y * E) =
        E * (1 - Matrix.diagonal y * E) := by
      rw [Matrix.mul_assoc, h1, h2]
    have h4 : (1 - E * Matrix.diagonal y) * H.transpose = E := by
      have h5 := congrArg (fun M => M * (1 - Matrix.diagonal y * E)⁻¹) h3
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu', Matrix.mul_one] using h5
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h4
    exact (add_left_cancel (h4.symm.trans ht))
  have := resolvent_unique hy hH (H' := H.transpose) (y' := y) (c := 1) (fun i j => ?_)
    (fun _ => rfl) i j
  · simpa using this
  · have e := congrFun (congrFun (ht.trans (congrArg (E + ·) hcomm.symm)) i) j
    rw [Matrix.add_apply, Matrix.mul_apply] at e
    simpa only [Matrix.mul_diagonal] using e

/-- The solution with one variable put back. -/
theorem resolvent_eq_update (hy : ∀ i, y i * y i = 0)
    (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j) (j : κ) {H' : Matrix κ κ R}
    (hH' : ∀ a b, H' a b = E a b + ∑ m, E a m * Function.update y j 0 m * H' m b) (a b : κ) :
    H a b = H' a b + H' a j * y j * H' j b := by
  have hsplit : ∀ (a : κ) (z : κ → R), ∑ m, E a m * y m * z m =
      (∑ m, E a m * Function.update y j 0 m * z m) + E a j * y j * z j := fun a z => by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j
      (fun m _ hm => by rw [Function.update_of_ne hm, sub_self]) (by simp)]
    simp
  have := resolvent_unique hy hH
    (H' := fun a b => H' a b + H' a j * y j * H' j b) (y' := y) (c := 1) (fun a b => ?_)
    (fun _ => rfl) a b
  · simpa using this
  rw [hsplit a fun m => H' m b + H' m j * y j * H' j b]
  simp only [mul_add, Finset.sum_add_distrib]
  have hs : ∑ m, E a m * Function.update y j 0 m * (H' m j * y j * H' j b) =
      (∑ m, E a m * Function.update y j 0 m * H' m j) * (y j * H' j b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  linear_combination hH' a b + (y j * H' j b) * hH' a j - E a j * H' j j * H' j b * hy j

/-- The determinant with one variable put back. -/
theorem det_one_sub_mul_eq_update (j : κ) {H' : Matrix κ κ R}
    (hH' : ∀ a b, H' a b = E a b + ∑ m, E a m * Function.update y j 0 m * H' m b) :
    (1 - Matrix.diagonal y * E).det =
      (1 - Matrix.diagonal (Function.update y j 0) * E).det * (1 - H' j j * y j) := by
  rw [← Matrix.det_one_sub_mul_comm E, ← Matrix.det_one_sub_mul_comm E]
  have h : 1 - E * Matrix.diagonal y = (1 - E * Matrix.diagonal (Function.update y j 0)) *
      (1 + Matrix.replicateCol Unit (fun a => -(H' a j) * y j) *
        Matrix.replicateRow Unit (Pi.single j (1 : R))) := by
    ext a b
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, ← Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.sub_apply, Matrix.one_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, sub_mul,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul,
      Finset.sum_sub_distrib, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq']
    have hs : ∑ m, E a m * Function.update y j 0 m * (-(H' m j) * y j) =
        -(H' a j - E a j) * y j := by
      rw [hH' a j, add_sub_cancel_left, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hs]
    rcases eq_or_ne b j with rfl | hb
    · rw [Function.update_self, Pi.single_eq_same]; ring
    · rw [Function.update_of_ne hb, Pi.single_eq_of_ne hb]; ring
  rw [h, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [single_dotProduct, one_mul, neg_mul, ← sub_eq_add_neg]

/-- The determinant and the diagonal of the solution when one diagonal entry changes by `r`. -/
theorem det_and_diag_resolvent_add (hy : ∀ i, y i * y i = 0)
    (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j) {o : κ} {r : R}
    {E₁ H₁ : Matrix κ κ R} (hE₁ : ∀ a b, E₁ a b = E a b + if a = o ∧ b = o then r else 0)
    (hH₁ : ∀ i j, H₁ i j = E₁ i j + ∑ m, E₁ i m * y m * H₁ m j) :
    (1 - Matrix.diagonal y * E₁).det = (1 - Matrix.diagonal y * E).det * (1 - r * y o) ∧
      (∀ m ≠ o, H₁ m m = H m m) ∧ y o * H₁ o o = y o * (H o o + r) := by
  have hy' : ∀ i, Function.update y o 0 i * Function.update y o 0 i = 0 := fun i => by
    rcases eq_or_ne i o with rfl | h <;> simp [*]
  obtain ⟨K, hK⟩ := exists_resolvent hy' E
  obtain ⟨K₁, hK₁def⟩ : ∃ K₁ : Matrix κ κ R,
      ∀ a b, K₁ a b = K a b + if a = o ∧ b = o then r else 0 :=
    ⟨fun a b => K a b + if a = o ∧ b = o then r else 0, fun _ _ => rfl⟩
  have hK₁ : ∀ a b, K₁ a b = E₁ a b + ∑ m, E₁ a m * Function.update y o 0 m * K₁ m b := by
    intro a b
    rw [hK₁def, hE₁, hK a b, add_right_comm]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rcases eq_or_ne m o with rfl | h
    · simp
    · rw [hE₁, hK₁def, if_neg (fun hc => h hc.2), if_neg (fun hc => h hc.1), add_zero, add_zero]
  have hdiag : Matrix.diagonal (Function.update y o 0) * E₁ =
      Matrix.diagonal (Function.update y o 0) * E := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, hE₁]
    rcases eq_or_ne a o with rfl | h <;> simp [*]
  refine ⟨?_, fun m hm => ?_, ?_⟩
  · rw [det_one_sub_mul_eq_update o hK, det_one_sub_mul_eq_update o hK₁, hdiag, hK₁def,
      if_pos ⟨rfl, rfl⟩]
    linear_combination
      (-((1 - Matrix.diagonal (Function.update y o 0) * E).det * K o o * r)) * hy o
  · rw [resolvent_eq_update hy hH o hK, resolvent_eq_update hy hH₁ o hK₁]
    simp [hK₁def, hm]
  · rw [resolvent_eq_update hy hH o hK, resolvent_eq_update hy hH₁ o hK₁, hK₁def,
      if_pos ⟨rfl, rfl⟩]
    linear_combination (2 * K o o * r + r * r) * hy o

/-- The product of the determinant and the solution does not see the variable of the column. -/
theorem det_mul_resolvent_eq_update (hy : ∀ i, y i * y i = 0)
    (hH : ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j) (j : κ) {H' : Matrix κ κ R}
    (hH' : ∀ a b, H' a b = E a b + ∑ m, E a m * Function.update y j 0 m * H' m b) (a : κ) :
    (1 - Matrix.diagonal y * E).det * H a j =
      (1 - Matrix.diagonal (Function.update y j 0) * E).det * H' a j := by
  rw [det_one_sub_mul_eq_update j hH', resolvent_eq_update hy hH j hH' a j]
  linear_combination
    (-(1 - Matrix.diagonal (Function.update y j 0) * E).det * H' a j * H' j j * H' j j) * hy j

/-! ### The square-zero ring -/

variable (κ) in
/-- The coefficient of the product of all the variables. -/
def topCoeff : SquareZeroRing κ →ₗ[ℚ] ℚ :=
  ((Ideal.span (Set.range fun i : κ => (MvPolynomial.X i : MvPolynomial κ ℚ) ^ 2)).restrictScalars
      ℚ).liftQ (MvPolynomial.lcoeff ℚ (squareFree univ)) (fun p hp => by
        rw [Submodule.restrictScalars_mem, Ideal.span,
          Submodule.mem_span_range_iff_exists_fun] at hp
        obtain ⟨c, rfl⟩ := hp
        rw [LinearMap.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPolynomial.lcoeff_apply, smul_eq_mul, pow_two, ← mul_assoc,
          MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
        split_ifs with h1 h2 <;>
          simp [Finsupp.mem_support_iff, squareFree_apply] at *) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℚ _).symm.toLinearMap

theorem topCoeff_mk (p : MvPolynomial κ ℚ) :
    topCoeff κ (Ideal.Quotient.mk _ p) = MvPolynomial.coeff (squareFree univ) p := rfl

theorem topCoeff_algebraMap_mul (c : ℚ) (x : SquareZeroRing κ) :
    topCoeff κ (algebraMap ℚ _ c * x) = c * topCoeff κ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

open MvPolynomial in
/-- The top coefficient of a product of two sums of square-free monomials. -/
theorem topCoeff_mul_sum (f g : Finset κ → ℚ) :
    topCoeff κ ((∑ S, (∏ i ∈ S, squareZeroVar i) * algebraMap ℚ _ (f S)) *
        ∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ _ (g J)) =
      ∑ J, f Jᶜ * g J := by
  simp only [prod_squareZeroVar_mul, ← map_sum, ← map_mul, topCoeff_mk]
  simp only [Finset.mul_sum, Finset.sum_mul, coeff_sum, monomial_mul, coeff_monomial,
    squareFree_add_eq_univ_iff]
  simp

/-- The top coefficient of a monomial times a sum of square-free monomials. -/
theorem topCoeff_prod_mul_sum (T : Finset κ) (f : Finset κ → ℚ) :
    topCoeff κ ((∏ i ∈ T, squareZeroVar i) *
        ∑ S, (∏ i ∈ S, squareZeroVar i) * algebraMap ℚ _ (f S)) = f Tᶜ := by
  have h := topCoeff_mul_sum f fun J => if J = T then 1 else 0
  simp only [apply_ite (algebraMap ℚ (SquareZeroRing κ)), map_one, map_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [mul_comm, h]

/-- The endomorphism that sends the variable `j` to zero. -/
def killHom (j : κ) : SquareZeroRing κ →ₐ[ℚ] SquareZeroRing κ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (Function.update squareZeroVar j 0)) fun p hp => by
    have hle : Ideal.span (Set.range fun i : κ => (MvPolynomial.X i : MvPolynomial κ ℚ) ^ 2) ≤
        RingHom.ker (MvPolynomial.aeval (R := ℚ)
          (Function.update (squareZeroVar (ι := κ)) j 0)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | h
      · simp [RingHom.mem_ker, pow_two]
      · simp [RingHom.mem_ker, pow_two, h, squareZeroVar_mul_self]
    exact hle hp

omit [Fintype κ] in
theorem killHom_var (j i : κ) :
    killHom j (squareZeroVar i) = Function.update squareZeroVar j 0 i :=
  MvPolynomial.aeval_X _ i

omit [Fintype κ] in
theorem killHom_mk (j : κ) (p : MvPolynomial κ ℚ) :
    killHom j (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (Function.update squareZeroVar j 0) p := rfl

omit [Fintype κ] in
theorem killHom_killHom (j : κ) (x : SquareZeroRing κ) : killHom j (killHom j x) = killHom j x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [killHom_mk, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases eq_or_ne i j with rfl | h <;> simp [*, killHom_var]

/-- What does not contain the variable `j` has top coefficient zero. -/
theorem topCoeff_killHom (j : κ) (x : SquareZeroRing κ) : topCoeff κ (killHom j x) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : killHom j (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (killVar j p) := by
    rw [killHom_mk, killVar]
    have : (MvPolynomial.aeval (R := ℚ) (Function.update (squareZeroVar (ι := κ)) j 0)) =
        (Ideal.Quotient.mkₐ ℚ _).comp (MvPolynomial.aeval fun i =>
          if i = j then (0 : MvPolynomial κ ℚ) else MvPolynomial.X i) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rcases eq_or_ne i j with rfl | h <;> simp [*, squareZeroVar]
    rw [this]
    rfl
  rw [h, topCoeff_mk, coeff_killVar, if_neg (by simp [squareFree_apply])]

/-- A map that removes the variable `j` takes the solution to that without the variable. -/
theorem resolvent_map [Algebra ℚ R] (g : R →ₐ[ℚ] R) {j : κ}
    (hg : ∀ m, g (y m) = Function.update y j 0 m) (A : Matrix κ κ ℚ)
    (hH : ∀ a b, H a b = algebraMap ℚ R (A a b) + ∑ m, algebraMap ℚ R (A a m) * y m * H m b)
    (a b : κ) : g (H a b) = algebraMap ℚ R (A a b) +
      ∑ m, algebraMap ℚ R (A a m) * Function.update y j 0 m * g (H m b) := by
  conv_lhs => rw [hH a b]
  simp only [map_add, map_sum, map_mul, AlgHom.commutes, hg]

/-- The determinant and the solution through their images under a map that removes the
variable `j`. -/
theorem det_and_resolvent_eq_map [Algebra ℚ R] (g : R →ₐ[ℚ] R) (hy : ∀ i, y i * y i = 0)
    {j : κ} (hg : ∀ m, g (y m) = Function.update y j 0 m) (A : Matrix κ κ ℚ)
    (hH : ∀ a b, H a b = algebraMap ℚ R (A a b) + ∑ m, algebraMap ℚ R (A a m) * y m * H m b) :
    let d := (1 - Matrix.diagonal y * A.map (algebraMap ℚ R)).det
    d = g d * (1 - g (H j j) * y j) ∧ (∀ a, d * H a j = g d * g (H a j)) ∧
      ∀ a b, H a b = g (H a b) + g (H a j) * y j * g (H j b) := by
  intro d
  have hH' := resolvent_map g hg A hH
  have hdet : g d =
      (1 - Matrix.diagonal (Function.update y j 0) * A.map (algebraMap ℚ R)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext a b
    simp [Matrix.one_apply, Matrix.diagonal_mul, apply_ite g, hg]
  refine ⟨?_, fun a => ?_, resolvent_eq_update (E := A.map (algebraMap ℚ R)) hy hH j hH'⟩
  · rw [hdet]
    exact det_one_sub_mul_eq_update (E := A.map (algebraMap ℚ R)) j hH'
  · rw [hdet]
    exact det_mul_resolvent_eq_update (E := A.map (algebraMap ℚ R)) hy hH j hH' a

/-- The solution for a symmetric rational matrix is symmetric. -/
theorem resolvent_symm_map [Algebra ℚ R] (hy : ∀ i, y i * y i = 0) {A : Matrix κ κ ℚ}
    (hA : ∀ i j, A i j = A j i)
    (hH : ∀ a b, H a b = algebraMap ℚ R (A a b) + ∑ m, algebraMap ℚ R (A a m) * y m * H m b)
    (i j : κ) : H i j = H j i :=
  resolvent_symm (E := A.map (algebraMap ℚ R)) hy
    (fun p q => congrArg (algebraMap ℚ R) (hA p q)) hH i j

omit [Fintype κ] in
theorem killHom_algebraMap_mul_var {u : κ → ℚ} {Y : κ → SquareZeroRing κ}
    (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m) (j m : κ) :
    killHom j (Y m) = Function.update Y j 0 m := by
  rw [hY, map_mul, AlgHom.commutes, killHom_var]
  rcases eq_or_ne m j with rfl | h
  · simp
  · simp [h, hY]

/-- A factor without the variable `j` times `det (1 - y E) · H a j` has top coefficient zero. -/
theorem topCoeff_mul_det_mul_resolvent {u : κ → ℚ} (A : Matrix κ κ ℚ)
    {Y : κ → SquareZeroRing κ} (hY : ∀ m, Y m = algebraMap ℚ _ (u m) * squareZeroVar m)
    {H : Matrix κ κ (SquareZeroRing κ)}
    (hH : ∀ a b, H a b = algebraMap ℚ _ (A a b) + ∑ m, algebraMap ℚ _ (A a m) * Y m * H m b)
    {x : SquareZeroRing κ} {j : κ} (hx : killHom j x = x) (a : κ) :
    topCoeff κ (x * ((1 - Matrix.diagonal Y * A.map (algebraMap ℚ _)).det * H a j)) = 0 := by
  have hy : ∀ m, Y m * Y m = 0 := fun m => by
    rw [hY, mul_mul_mul_comm, squareZeroVar_mul_self, mul_zero]
  rw [(det_and_resolvent_eq_map (killHom j) hy (killHom_algebraMap_mul_var hY j) A hH).2.1 a]
  nth_rw 1 [← hx]
  rw [← map_mul, ← map_mul, topCoeff_killHom]

end Lescop
