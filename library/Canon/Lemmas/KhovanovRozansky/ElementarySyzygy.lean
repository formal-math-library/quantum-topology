import Canon.Lemmas.RingTheory.MvPolynomial.MonicRegular
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Relations between differences of elementary symmetric polynomials

Let `z_0, …, z_{m-1}` be distinct variables of a polynomial ring and `U` a finite set of other
variables.  The differences `s_i = e_{i+1}(U) - e_{i+1}(z)`, `i < m`, of the elementary symmetric
polynomials in the two sets of variables form a regular sequence, and so the only relations
`∑ c_i s_i = 0` between them are the obvious ones: `c = B s` for a skew-symmetric matrix `B`
(`ElementarySyzygy.exists_skew_dif`).

The proof writes the generating function `∑ e_i t^i` of each set of variables as the product of
the factors `1 + x t`.  Multiplying by the truncated inverse
`N_j = ∏_{i ≥ j} (1 - z_i t + ⋯ ± (z_i t)^{j+1})` of `∏_{i ≥ j} (1 + z_i t)` gives combinations
`F_j = s_j + ∑_{i < j} (N_j)_{j-i} s_i` in which the variables `z_0, …, z_{j-1}` do not occur and
which are, up to a sign, monic in `z_j`.  A sequence of this kind is regular, the relations
between the members of a regular sequence are given by skew-symmetric matrices, and this
property passes from the `F_j` to the `s_i` because the two are related by an invertible matrix.
-/

open Finset

namespace ElementarySyzygy

section Generic

open Matrix

/-- Koszul syzygies: if each member of a sequence is not a zero divisor modulo the later members,
then every relation `∑ c_i r_i = 0` has the form `c = B r` for a skew-symmetric matrix `B`. -/
theorem exists_skew_of_dotProduct_eq_zero {A : Type*} [CommRing A] :
    ∀ (m : ℕ) (rs : Fin m → A),
      (∀ (i : Fin m) (x : A), rs i * x ∈ Ideal.span (rs '' {j | i < j}) →
        x ∈ Ideal.span (rs '' {j | i < j})) →
      ∀ c : Fin m → A, c ⬝ᵥ rs = 0 →
        ∃ B : Matrix (Fin m) (Fin m) A, Bᵀ = -B ∧ c = B *ᵥ rs := by
  intro m
  induction m with
  | zero =>
    intro rs _ c _
    exact ⟨0, by simp, funext fun i => i.elim0⟩
  | succ m ih =>
    intro rs H c hc
    have himg : ∀ i : Fin m, (fun j : Fin m => rs j.succ) '' {j | i < j} =
        rs '' {j | i.succ < j} := by
      intro i
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj0 : j ≠ 0 := fun h => by
          rw [h] at hj
          exact absurd hj (Fin.not_lt_zero _)
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
        exact ⟨j', Fin.succ_lt_succ_iff.1 hj, rfl⟩
    have hrange : rs '' {j | (0 : Fin (m + 1)) < j} = Set.range fun j : Fin m => rs j.succ := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hj)
        exact ⟨j', rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.succ, Fin.succ_pos j, rfl⟩
    have hsum : c 0 * rs 0 + ∑ j : Fin m, c j.succ * rs j.succ = 0 := by
      rw [← hc, dotProduct, Fin.sum_univ_succ]
    have h1 : rs 0 * c 0 ∈ Ideal.span (rs '' {j | (0 : Fin (m + 1)) < j}) := by
      have e : rs 0 * c 0 = -∑ j : Fin m, c j.succ * rs j.succ := by
        rw [eq_neg_iff_add_eq_zero, mul_comm]
        exact hsum
      rw [e]
      refine neg_mem (sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_)
      exact Ideal.subset_span ⟨j.succ, Fin.succ_pos j, rfl⟩
    have h2 := H 0 _ h1
    rw [hrange] at h2
    obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 h2
    have hc' : (fun j : Fin m => c j.succ + b j * rs 0) ⬝ᵥ (fun j : Fin m => rs j.succ) = 0 := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib]
      have e : ∑ j : Fin m, b j * rs 0 * rs j.succ = rs 0 * ∑ j : Fin m, b j * rs j.succ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hb, mul_comm (rs 0), add_comm]
      exact hsum
    obtain ⟨B', hB', hcB'⟩ := ih (fun j => rs j.succ)
      (fun i x hx => by rw [himg] at hx ⊢; exact H i.succ x hx) _ hc'
    refine ⟨Matrix.of fun i j => Fin.cases (Fin.cases (0 : A) (fun j' => b j') j)
      (fun i' => Fin.cases (-b i') (fun j' => B' i' j') j) i, ?_, ?_⟩
    · ext i j
      have hB'' : ∀ i' j', B' j' i' = -B' i' j' := fun i' j' => congrFun (congrFun hB' i') j'
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp
      · simp
      · simpa using hB'' i' j'
    · funext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [mulVec, dotProduct, of_apply, Fin.cases_zero, Fin.sum_univ_succ, zero_mul,
          zero_add, Fin.cases_succ]
        exact hb.symm
      · have e := congrFun hcB' i'
        simp only [mulVec, dotProduct] at e
        simp only [mulVec, dotProduct, of_apply, Fin.cases_succ, Fin.sum_univ_succ, Fin.cases_zero]
        rw [← e]
        ring

/-- If every relation between the members of `T s` is given by a skew-symmetric matrix and `T` is
invertible, then every relation between the members of `s` is given by a skew-symmetric matrix. -/
theorem exists_skew_of_mulVec {A : Type*} [CommRing A] {m : ℕ} (T : Matrix (Fin m) (Fin m) A)
    (hT : IsUnit T.det) (s : Fin m → A)
    (h : ∀ c : Fin m → A, c ⬝ᵥ (T *ᵥ s) = 0 →
      ∃ B : Matrix (Fin m) (Fin m) A, Bᵀ = -B ∧ c = B *ᵥ (T *ᵥ s))
    (c : Fin m → A) (hc : c ⬝ᵥ s = 0) :
    ∃ B : Matrix (Fin m) (Fin m) A, Bᵀ = -B ∧ c = B *ᵥ s := by
  have h1 : (c ᵥ* T⁻¹) ⬝ᵥ (T *ᵥ s) = 0 := by
    rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ hT, vecMul_one, hc]
  obtain ⟨B, hB, hcB⟩ := h _ h1
  refine ⟨Tᵀ * B * T, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hB]
    simp [Matrix.mul_assoc]
  · have e : c = (c ᵥ* T⁻¹) ᵥ* T := by rw [vecMul_vecMul, nonsing_inv_mul _ hT, vecMul_one]
    rw [e, hcB, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec]

end Generic

variable {k : Type*} [CommRing k] {ι : Type*}

/-- The polynomial `1 + x t` in `t`, for a variable `x`. -/
noncomputable def lin (x : ι) : Polynomial (MvPolynomial ι k) :=
  1 + Polynomial.C (MvPolynomial.X x) * Polynomial.X

/-- The truncated geometric series `∑_{r ≤ J} (-x t)^r`. -/
noncomputable def geo (J : ℕ) (x : ι) : Polynomial (MvPolynomial ι k) :=
  ∑ r ∈ range (J + 1), (-(Polynomial.C (MvPolynomial.X x : MvPolynomial ι k) * Polynomial.X)) ^ r

/-- The truncated geometric series times `1 + x t` is `1 - (-x t)^(J+1)`. -/
theorem geo_mul_lin (J : ℕ) (x : ι) :
    geo (k := k) J x * lin x =
      1 - (-(Polynomial.C (MvPolynomial.X x : MvPolynomial ι k) * Polynomial.X)) ^ (J + 1) := by
  rw [geo, lin, ← geom_sum_mul_neg, sub_neg_eq_add]

/-- The coefficients of the truncated geometric series. -/
theorem coeff_geo (J : ℕ) (x : ι) (a : ℕ) :
    (geo (k := k) J x).coeff a = if a ≤ J then (-MvPolynomial.X x) ^ a else 0 := by
  have e : ∀ r : ℕ, (-(Polynomial.C (MvPolynomial.X x : MvPolynomial ι k) * Polynomial.X)) ^ r =
      Polynomial.C ((-MvPolynomial.X x) ^ r) * Polynomial.X ^ r := by
    intro r
    rw [Polynomial.C_pow, Polynomial.C_neg]
    ring
  simp only [geo, e, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- The coefficient of `t^i` in `∏_{x ∈ s} (1 + x t)` is the elementary symmetric polynomial of
degree `i` in the variables of `s`. -/
theorem coeff_prod_lin [DecidableEq ι] (s : Finset ι) (i : ℕ) :
    (∏ x ∈ s, lin (k := k) x).coeff i = ∑ t ∈ powersetCard i s, ∏ x ∈ t, MvPolynomial.X x := by
  have e : ∀ t : Finset ι, ∏ x ∈ t, (Polynomial.C (MvPolynomial.X x : MvPolynomial ι k) *
      Polynomial.X) = Polynomial.C (∏ x ∈ t, MvPolynomial.X x) * Polynomial.X ^ t.card := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  simp only [lin, Finset.prod_one_add, e, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [powersetCard_eq_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => by simp [eq_comm]

/-- `1 + x t` has degree at most one in `t`. -/
theorem natDegree_lin_le (x : ι) : (lin (k := k) x).natDegree ≤ 1 := by
  rw [lin]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- The constant coefficient of `1 + x t` is one. -/
theorem coeff_zero_lin (x : ι) : (lin (k := k) x).coeff 0 = 1 := by
  simp [lin]

/-- The constant coefficient of the truncated geometric series is one. -/
theorem coeff_zero_geo (J : ℕ) (x : ι) : (geo (k := k) J x).coeff 0 = 1 := by
  rw [coeff_geo]
  simp

/-- A product of factors `1 - t^(J+1) a` is `1 + t^(J+1) b`. -/
theorem exists_prod_eq_one_add {α : Type*} [DecidableEq α] (s : Finset α) (J : ℕ)
    (a : α → Polynomial (MvPolynomial ι k)) :
    ∃ b, ∏ i ∈ s, (1 - Polynomial.X ^ (J + 1) * a i) = 1 + Polynomial.X ^ (J + 1) * b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b - a i - Polynomial.X ^ (J + 1) * a i * b, ?_⟩
    rw [Finset.prod_insert hi, hb]
    ring

/-- The truncated geometric series times `1 + x t` is `1 - t^(J+1) (-x)^(J+1)`. -/
theorem geo_mul_lin' (J : ℕ) (x : ι) :
    geo (k := k) J x * lin x =
      1 - Polynomial.X ^ (J + 1) * Polynomial.C ((-MvPolynomial.X x) ^ (J + 1)) := by
  rw [geo_mul_lin, Polynomial.C_pow, Polynomial.C_neg]
  ring

/-- The polynomials in `t` whose coefficients involve only the variables of `S`. -/
noncomputable def coeffSub (S : Set ι) : Subalgebra k (Polynomial (MvPolynomial ι k)) :=
  (Polynomial.mapAlgHom (MvPolynomial.supported k S).val).range

/-- The coefficients of a member of `coeffSub S` involve only the variables of `S`. -/
theorem coeff_mem_of_mem_coeffSub {S : Set ι} {p : Polynomial (MvPolynomial ι k)}
    (hp : p ∈ coeffSub S) (i : ℕ) : p.coeff i ∈ MvPolynomial.supported k S := by
  obtain ⟨q, rfl⟩ := hp
  simp

/-- A variable of `S`, as a constant polynomial in `t`, lies in `coeffSub S`. -/
theorem C_X_mem_coeffSub {S : Set ι} {x : ι} (hx : x ∈ S) :
    Polynomial.C (MvPolynomial.X x : MvPolynomial ι k) ∈ coeffSub S :=
  ⟨Polynomial.C ⟨MvPolynomial.X x, Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩, by simp⟩

/-- The variable `t` lies in `coeffSub S`. -/
theorem X_mem_coeffSub (S : Set ι) :
    (Polynomial.X : Polynomial (MvPolynomial ι k)) ∈ coeffSub S :=
  ⟨Polynomial.X, by simp⟩

/-- `1 + x t` lies in `coeffSub S` for a variable `x` of `S`. -/
theorem lin_mem_coeffSub {S : Set ι} {x : ι} (hx : x ∈ S) : lin (k := k) x ∈ coeffSub S :=
  add_mem (one_mem _) (mul_mem (C_X_mem_coeffSub hx) (X_mem_coeffSub S))

/-- The truncated geometric series of a variable of `S` lies in `coeffSub S`. -/
theorem geo_mem_coeffSub {S : Set ι} (J : ℕ) {x : ι} (hx : x ∈ S) :
    geo (k := k) J x ∈ coeffSub S :=
  sum_mem fun _ _ => pow_mem (neg_mem (mul_mem (C_X_mem_coeffSub hx) (X_mem_coeffSub S))) _

section Main

variable {m : ℕ} (z : Fin m → ι) (U : Finset ι)

/-- The truncated inverse `N_j = ∏_{i ≥ j} ∑_{r ≤ j+1} (-z_i t)^r` of `∏_{i ≥ j} (1 + z_i t)`. -/
noncomputable def num (j : Fin m) : Polynomial (MvPolynomial ι k) :=
  ∏ i ∈ univ.filter (fun i : Fin m => j ≤ i), geo ((j : ℕ) + 1) (z i)

/-- The triangular system `F_j`: the coefficient of `t^(j+1)` in `N_j ∏_{x ∈ U} (1 + x t)`. -/
noncomputable def tri (j : Fin m) : MvPolynomial ι k :=
  (num (k := k) z j * ∏ x ∈ U, lin x).coeff ((j : ℕ) + 1)

/-- The differences `e_{i+1}(U) - e_{i+1}(z)` of elementary symmetric polynomials, as coefficients
of the difference of the two generating functions. -/
noncomputable def dif (i : Fin m) : MvPolynomial ι k :=
  (∏ x ∈ U, lin (k := k) x - ∏ i : Fin m, lin (z i)).coeff ((i : ℕ) + 1)

/-- The unitriangular matrix of the coefficients of the `N_j`, which takes the differences to the
triangular system. -/
noncomputable def mat : Matrix (Fin m) (Fin m) (MvPolynomial ι k) :=
  Matrix.of fun j i => if i ≤ j then (num (k := k) z j).coeff ((j : ℕ) - i) else 0

/-- The constant coefficient of the truncated inverse `N_j` is one. -/
theorem coeff_zero_num (j : Fin m) : (num (k := k) z j).coeff 0 = 1 := by
  rw [num, Polynomial.coeff_zero_prod]
  exact Finset.prod_eq_one fun i _ => coeff_zero_geo _ _

/-- The coefficient of `t^(j+1)` in `N_j ∏_i (1 + z_i t)` is zero. -/
theorem coeff_num_mul_prod (j : Fin m) :
    (num (k := k) z j * ∏ i : Fin m, lin (z i)).coeff ((j : ℕ) + 1) = 0 := by
  have hsplit : ∏ i : Fin m, lin (k := k) (z i) =
      (∏ i ∈ univ.filter (fun i : Fin m => j ≤ i), lin (z i)) *
        ∏ i ∈ univ.filter (fun i : Fin m => ¬ j ≤ i), lin (z i) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  obtain ⟨b, hb⟩ := exists_prod_eq_one_add (k := k) (univ.filter fun i : Fin m => j ≤ i) (j + 1)
    (fun i => Polynomial.C ((-MvPolynomial.X (z i)) ^ ((j : ℕ) + 1 + 1)))
  have hQ : (∏ i ∈ univ.filter (fun i : Fin m => ¬ j ≤ i), lin (k := k) (z i)).coeff
      ((j : ℕ) + 1) = 0 := by
    refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      ((Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_card_nsmul _ _ 1 fun i _ => natDegree_lin_le _)) ?_)
    have e : univ.filter (fun i : Fin m => ¬ j ≤ i) = Finset.Iio j := by
      ext i
      simp
    rw [e, Fin.card_Iio]
    simp
  rw [hsplit, ← mul_assoc, num, ← Finset.prod_mul_distrib]
  simp only [geo_mul_lin']
  rw [hb, add_mul, one_mul, Polynomial.coeff_add, hQ, zero_add, mul_assoc,
    Polynomial.coeff_X_pow_mul', if_neg (by omega)]

/-- The triangular system is the image of the differences under the unitriangular matrix. -/
theorem tri_eq_mulVec : tri (k := k) z U = (mat z).mulVec (dif z U) := by
  funext j
  set D : Polynomial (MvPolynomial ι k) := ∏ x ∈ U, lin x - ∏ i : Fin m, lin (z i) with hD
  have h0 : D.coeff 0 = 0 := by
    rw [hD, Polynomial.coeff_sub, Polynomial.coeff_zero_prod, Polynomial.coeff_zero_prod,
      Finset.prod_eq_one fun i _ => coeff_zero_lin _,
      Finset.prod_eq_one fun i _ => coeff_zero_lin _, sub_self]
  have h1 : tri (k := k) z U j = (D * num z j).coeff ((j : ℕ) + 1) := by
    rw [tri, hD, sub_mul, Polynomial.coeff_sub, mul_comm _ (num z j), mul_comm _ (num z j),
      coeff_num_mul_prod, sub_zero]
  have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => D.coeff a * (num (k := k) z j).coeff b) ((j : ℕ) + 1)
  rw [h1, Polynomial.coeff_mul, h2, Finset.sum_range_succ', h0, zero_mul, add_zero]
  have h3 : (mat (k := k) z).mulVec (dif z U) j = ∑ i : Fin m,
      (fun i : ℕ => (if i ≤ (j : ℕ) then (num (k := k) z j).coeff ((j : ℕ) - i) else 0) *
        D.coeff (i + 1)) i := by
    simp only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply, dif, Fin.le_def, hD]
  have h4 := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (if i ≤ (j : ℕ) then (num (k := k) z j).coeff ((j : ℕ) - i) else 0) *
      D.coeff (i + 1)) m
  rw [h3, h4]
  have hj : (j : ℕ) + 1 ≤ m := j.2
  rw [← Finset.sum_range_add_sum_Ico _ hj]
  rw [Finset.sum_eq_zero (s := Finset.Ico ((j : ℕ) + 1) m) fun i hi => by
    rw [if_neg (by have := (Finset.mem_Ico.1 hi).1; omega), zero_mul], add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos (by have := Finset.mem_range.1 hi; omega), Nat.succ_sub_succ, mul_comm]

/-- The unitriangular matrix has determinant one. -/
theorem det_mat : (mat (k := k) z).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun j _ => ?_
    simp [mat, coeff_zero_num]
  · intro j i hji
    have h : ¬ i ≤ j := not_le.2 hji
    simp [mat, h]

variable {z U}

/-- The variable `z_j` does not occur in `F_{j'}` for `j < j'`. -/
theorem tri_mem_supported (hz : Function.Injective z) (hU : ∀ i, z i ∉ U) {j j' : Fin m}
    (h : j < j') : tri (k := k) z U j' ∈ MvPolynomial.supported k {l | l ≠ z j} := by
  refine coeff_mem_of_mem_coeffSub (mul_mem (prod_mem fun i hi => geo_mem_coeffSub _ ?_)
    (prod_mem fun x hx => lin_mem_coeffSub ?_)) _
  · have hi' : j' ≤ i := (Finset.mem_filter.1 hi).2
    exact fun e => absurd (hz e) (ne_of_gt (lt_of_lt_of_le h hi'))
  · exact fun e => hU j (e ▸ hx)

/-- Up to the sign `(-1)^(j+1)`, the polynomial `F_j` is monic of degree `j + 1` in `z_j`, with
coefficients in which `z_j` does not occur. -/
theorem exists_monic_tri (hz : Function.Injective z) (hU : ∀ i, z i ∉ U) (j : Fin m) :
    ∃ c : Fin ((j : ℕ) + 1) → MvPolynomial ι k,
      (∀ e, c e ∈ MvPolynomial.supported k {l | l ≠ z j}) ∧
      (-1) ^ ((j : ℕ) + 1) * tri z U j =
        MvPolynomial.X (z j) ^ ((j : ℕ) + 1) + ∑ e, c e * MvPolynomial.X (z j) ^ (e : ℕ) := by
  set M : Polynomial (MvPolynomial ι k) :=
    (∏ i ∈ univ.filter (fun i : Fin m => j < i), geo ((j : ℕ) + 1) (z i)) * ∏ x ∈ U, lin x
    with hM
  have hMmem : M ∈ coeffSub (k := k) {l | l ≠ z j} :=
    mul_mem (prod_mem fun i hi => geo_mem_coeffSub _
      (fun e => absurd (hz e) (ne_of_gt (Finset.mem_filter.1 hi).2)))
      (prod_mem fun x hx => lin_mem_coeffSub (fun e => hU j (e ▸ hx)))
  have hM0 : M.coeff 0 = 1 := by
    rw [hM, Polynomial.mul_coeff_zero, Polynomial.coeff_zero_prod, Polynomial.coeff_zero_prod,
      Finset.prod_eq_one (fun i _ => coeff_zero_geo _ _),
      Finset.prod_eq_one (fun i _ => coeff_zero_lin _), one_mul]
  have hnum : num (k := k) z j = geo ((j : ℕ) + 1) (z j) *
      ∏ i ∈ univ.filter (fun i : Fin m => j < i), geo ((j : ℕ) + 1) (z i) := by
    have e : univ.filter (fun i : Fin m => j ≤ i) =
        insert j (univ.filter fun i : Fin m => j < i) := by
      ext i
      simp [le_iff_eq_or_lt, eq_comm]
    rw [num, e, Finset.prod_insert (by simp)]
  have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (geo (k := k) ((j : ℕ) + 1) (z j)).coeff a * M.coeff b) ((j : ℕ) + 1)
  have htri : tri (k := k) z U j = ∑ a ∈ range ((j : ℕ) + 1 + 1),
      (-MvPolynomial.X (z j)) ^ a * M.coeff ((j : ℕ) + 1 - a) := by
    rw [tri, hnum, mul_assoc, ← hM, Polynomial.coeff_mul, h2]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeff_geo, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
  refine ⟨fun e => (-1) ^ ((j : ℕ) + 1) * (-1) ^ (e : ℕ) * M.coeff ((j : ℕ) + 1 - e),
    fun e => ?_, ?_⟩
  · exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem (neg_mem (one_mem _)) _))
      (coeff_mem_of_mem_coeffSub hMmem _)
  · have h4 := Fin.sum_univ_eq_sum_range (fun a : ℕ => (-1) ^ ((j : ℕ) + 1) * (-1) ^ a *
      M.coeff ((j : ℕ) + 1 - a) * MvPolynomial.X (z j) ^ a) ((j : ℕ) + 1)
    rw [htri, Finset.sum_range_succ, Nat.sub_self, hM0, mul_one, mul_add, ← mul_pow, neg_one_mul,
      neg_neg, add_comm, Finset.mul_sum, h4]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [neg_pow]
    ring

/-- The triangular system `F_j` is a regular sequence, read from the last member to the first:
`F_j` is not a zero divisor modulo the later members. -/
theorem mem_span_tri (hz : Function.Injective z) (hU : ∀ i, z i ∉ U) (j : Fin m)
    (x : MvPolynomial ι k)
    (h : tri z U j * x ∈ Ideal.span (tri (k := k) z U '' {j' | j < j'})) :
    x ∈ Ideal.span (tri (k := k) z U '' {j' | j < j'}) := by
  obtain ⟨c, hc, hmon⟩ := exists_monic_tri (k := k) hz hU j
  have hG : tri (k := k) z U '' {j' | j < j'} ⊆ MvPolynomial.supported k {l | l ≠ z j} := by
    rintro _ ⟨j', hj', rfl⟩
    exact tri_mem_supported hz hU hj'
  have hsq : ((-1 : MvPolynomial ι k) ^ ((j : ℕ) + 1)) * (-1) ^ ((j : ℕ) + 1) = 1 := by
    rw [← mul_pow]
    simp
  have h' : (MvPolynomial.X (z j) ^ ((j : ℕ) + 1) + ∑ e, c e * MvPolynomial.X (z j) ^ (e : ℕ)) *
      ((-1) ^ ((j : ℕ) + 1) * x) ∈ Ideal.span (tri (k := k) z U '' {j' | j < j'}) := by
    rw [← hmon]
    have e : (-1) ^ ((j : ℕ) + 1) * tri z U j * ((-1) ^ ((j : ℕ) + 1) * x) =
        ((-1) ^ ((j : ℕ) + 1) * (-1) ^ ((j : ℕ) + 1)) * (tri z U j * x) :=
      mul_mul_mul_comm _ _ _ _
    rw [e, hsq, one_mul]
    exact h
  have h2 := MvPolynomial.mem_span_of_monic_mul_mem (z j) hG hc h'
  have e : x = (-1) ^ ((j : ℕ) + 1) * ((-1) ^ ((j : ℕ) + 1) * x) := by
    rw [← mul_assoc, hsq, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ h2

/-- Every relation `∑ c_i s_i = 0` between the differences `s_i = e_{i+1}(U) - e_{i+1}(z)` of
elementary symmetric polynomials has the form `c = B s` for a skew-symmetric matrix `B`. -/
theorem exists_skew_dif (hz : Function.Injective z) (hU : ∀ i, z i ∉ U)
    (c : Fin m → MvPolynomial ι k) (hc : c ⬝ᵥ dif z U = 0) :
    ∃ B : Matrix (Fin m) (Fin m) (MvPolynomial ι k), B.transpose = -B ∧
      c = B.mulVec (dif z U) := by
  refine exists_skew_of_mulVec (mat z) (by rw [det_mat]; exact isUnit_one) (dif z U)
    (fun c' hc' => ?_) c hc
  rw [← tri_eq_mulVec] at hc' ⊢
  exact exists_skew_of_dotProduct_eq_zero m _ (mem_span_tri hz hU) c' hc'

end Main

end ElementarySyzygy
