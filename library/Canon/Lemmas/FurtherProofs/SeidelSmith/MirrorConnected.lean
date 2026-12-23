import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Conjugation.Mirror
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Points of a symmetric fibre that are their own mirror images

Let a configuration be symmetric to the imaginary axis and have no point on it.  The points of its
fibre that are their own mirror images are the products of `n` linear factors `x - A`, where `A` has
the values `a` and `-conj a` on orthogonal vectors.  So they form a connected set.

## Main results

* `FurtherTheory.SymplecticKhovanov.isConnected_mirror_eq`
-/

open Set Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

/-- The mirror image of a polynomial of `2 × 2` matrices of degree `m`. -/
private def turn (m : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Matrix.of fun a b =>
    (-1) ^ (m + a.val + b.val) * ((P a.rev b.rev).map (starRingEnd ℂ)).comp (-X)

/-- The mirror image of a product. -/
private theorem turn_mul (m k : ℕ) (P Q : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    turn (m + k) (P * Q) = turn m P * turn k Q := by
  ext1 a b
  fin_cases a <;> fin_cases b <;>
    simp [turn, Matrix.mul_apply, Fin.sum_univ_two, pow_add, Fin.rev] <;> ring

/-- The matrix with the left eigenvector `w`, a unit vector, for the value `a` and an orthogonal one
for the value `-conj a`. -/
private def factor (a : ℂ) (w : EuclideanSpace ℂ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a * (w 0 * conj (w 0)) - conj a * (w 1 * conj (w 1)), (a + conj a) * conj (w 0) * w 1;
    (a + conj a) * conj (w 1) * w 0, a * (w 1 * conj (w 1)) - conj a * (w 0 * conj (w 0))]

/-- The linear factor is its own mirror image. -/
private theorem turn_factor (a : ℂ) (w : EuclideanSpace ℂ (Fin 2)) :
    turn 1 (Matrix.scalar (Fin 2) X - (factor a w).map C) =
      Matrix.scalar (Fin 2) X - (factor a w).map C := by
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, factor, Fin.rev] <;> ring

/-- The determinant of the linear factor. -/
private theorem det_factor (a : ℂ) {w : EuclideanSpace ℂ (Fin 2)}
    (hw : w 0 * conj (w 0) + w 1 * conj (w 1) = 1) :
    (Matrix.scalar (Fin 2) X - (factor a w).map C).det = (X - C a) * (X + C (conj a)) := by
  have h : C (w 0) * C (conj (w 0)) + C (w 1) * C (conj (w 1)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_add, hw, C_1]
  simp [Matrix.det_fin_two, factor]
  linear_combination (- X * (C a - C (conj a)) - C a * C (conj a) *
    (C (w 0) * C (conj (w 0)) + C (w 1) * C (conj (w 1)) + 1)) * h

/-- The coefficients of a polynomial of matrices. -/
private def coeffs (P : Matrix (Fin 2) (Fin 2) ℂ[X]) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P.map fun p => p.coeff k

/-- The lowest coefficient of a product with a linear factor. -/
private theorem coeffs_zero_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    coeffs ((Matrix.scalar (Fin 2) X - A.map C) * P) 0 = -(A * coeffs P 0) := by
  ext i j
  fin_cases i <;> simp [coeffs, Matrix.mul_apply, Fin.sum_univ_two, sub_mul, mul_coeff_zero]

/-- The other coefficients of a product with a linear factor. -/
private theorem coeffs_succ_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ[X])
    (k : ℕ) : coeffs ((Matrix.scalar (Fin 2) X - A.map C) * P) (k + 1) =
      coeffs P k - A * coeffs P (k + 1) := by
  ext i j
  fin_cases i <;> simp [coeffs, Matrix.mul_apply, Fin.sum_univ_two, sub_mul, coeff_X_mul]

/-- The monic polynomials of `2 × 2` matrices that are their own mirror images and have the
determinant `∏ (x - a) (x + conj a)` for a list of numbers `a`. -/
private def symmetric (l : List ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ[X]) :=
  {P | coeffs P l.length = 1 ∧ (∀ k, l.length < k → coeffs P k = 0) ∧ turn l.length P = P ∧
    P.det = (l.map fun a => (X - C a) * (X + C (conj a))).prod}

/-- A product with a linear factor. -/
private theorem factor_mul_mem (a : ℂ) {l : List ℂ} {w : EuclideanSpace ℂ (Fin 2)}
    (hw : w 0 * conj (w 0) + w 1 * conj (w 1) = 1) {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hP : P ∈ symmetric l) :
    (Matrix.scalar (Fin 2) X - (factor a w).map C) * P ∈ symmetric (a :: l) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨?_, fun k hk => ?_, ?_, ?_⟩
  · rw [List.length_cons, coeffs_succ_mul, h1, h2 _ (Nat.lt_succ_self _), mul_zero, sub_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hk)
    rw [List.length_cons] at hk
    rw [zero_add, coeffs_succ_mul, h2 _ (by omega), h2 _ (by omega), mul_zero, sub_zero]
  · rw [List.length_cons, add_comm, turn_mul, turn_factor, h3]
  · rw [Matrix.det_mul, det_factor a hw, h4, List.map_cons, List.prod_cons]

/-- A factor of non-zero determinant can be cancelled. -/
private theorem mul_left_cancel_of_det {B P Q : Matrix (Fin 2) (Fin 2) ℂ[X]} (hB : B.det ≠ 0)
    (h : B * P = B * Q) : P = Q := by
  have h1 := congrArg (B.adjugate * ·) h
  simp only [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at h1
  exact smul_right_injective _ hB h1

/-- A left null vector at a zero of the determinant. -/
private theorem exists_eigenvector {a : ℂ} {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (h : P.det.eval a = 0) : ∃ w : EuclideanSpace ℂ (Fin 2), ‖w‖ = 1 ∧
      ∀ j, w 0 * (P 0 j).eval a + w 1 * (P 1 j).eval a = 0 := by
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff (M := P.map (eval a)).2 (by
    simpa [Matrix.det_fin_two] using h)
  have h0 : WithLp.toLp 2 v ≠ 0 := fun h => hv (by simpa using h)
  refine ⟨(‖WithLp.toLp 2 v‖⁻¹ : ℂ) • WithLp.toLp 2 v, ?_, fun j => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · have h1 := congrFun hv' j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h1
    simp
    linear_combination (‖WithLp.toLp 2 v‖⁻¹ : ℂ) * h1

/-- The values of a polynomial that is its own mirror image. -/
private theorem eval_of_turn_eq {m : ℕ} {P : Matrix (Fin 2) (Fin 2) ℂ[X]} (h : turn m P = P)
    (a : ℂ) (i j : Fin 2) : (P i j).eval (-conj a) =
      (-1) ^ (m + i.val + j.val) * conj ((P i.rev j.rev).eval a) := by
  conv_lhs => rw [← h]
  simp [turn, eval_comp, eval_map, eval₂_at_apply]

/-- The entries of a unit vector. -/
private theorem sum_mul_conj {w : EuclideanSpace ℂ (Fin 2)} (hw : ‖w‖ = 1) :
    w 0 * conj (w 0) + w 1 * conj (w 1) = 1 := by
  have h := EuclideanSpace.norm_sq_eq w
  rw [hw, Fin.sum_univ_two] at h
  rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← h]
  simp

/-- A linear factor can be split off. -/
private theorem exists_factor {a : ℂ} (ha : a.re ≠ 0) {l : List ℂ}
    {P : Matrix (Fin 2) (Fin 2) ℂ[X]} (hP : P ∈ symmetric (a :: l)) :
    ∃ w : EuclideanSpace ℂ (Fin 2), ‖w‖ = 1 ∧ ∃ Q ∈ symmetric l,
      (Matrix.scalar (Fin 2) X - (factor a w).map C) * Q = P := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  rw [List.map_cons, List.prod_cons] at h4
  obtain ⟨w, hw, hv⟩ := exists_eigenvector (a := a) (P := P) (by simp [h4])
  have hw' := sum_mul_conj hw
  obtain ⟨B, hB⟩ : ∃ B, B = Matrix.scalar (Fin 2) X - (factor a w).map C := ⟨_, rfl⟩
  have hdet : B.det = (X - C a) * (X + C (conj a)) := hB ▸ det_factor a hw'
  have h0 : B.det ≠ 0 := hdet ▸ mul_ne_zero (X_sub_C_ne_zero a) (X_add_C_ne_zero _)
  have hdvd : ∀ i j, B.det ∣ (B.adjugate * P) i j := fun i j => by
    have hc : IsCoprime (X - C a) (X + C (conj a)) := by
      rw [← sub_neg_eq_add, ← C_neg]
      refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => ha ?_).isUnit
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [hdet]
    refine hc.mul_dvd (dvd_iff_isRoot.2 ?_) ?_
    · fin_cases i <;> simp [hB, Matrix.adjugate_fin_two, Matrix.mul_apply, factor]
      · linear_combination (a + conj a) * conj (w 0) * hv j - a * (P 0 j).eval a * hw'
      · linear_combination (a + conj a) * conj (w 1) * hv j - a * (P 1 j).eval a * hw'
    · rw [← sub_neg_eq_add, ← C_neg]
      refine dvd_iff_isRoot.2 ?_
      have hv' := congrArg conj (hv j.rev)
      rw [map_add, map_mul, map_mul, map_zero] at hv'
      have e := eval_of_turn_eq h3 a
      fin_cases i <;> simp [hB, Matrix.adjugate_fin_two, Matrix.mul_apply, factor, e, pow_add]
      · linear_combination (-1) ^ l.length * (-1) ^ j.val * ((a + conj a) * w 1 * hv' -
          conj a * conj ((P 1 j.rev).eval a) * hw')
      · linear_combination -(-1) ^ l.length * (-1) ^ j.val * ((a + conj a) * w 0 * hv' -
          conj a * conj ((P 0 j.rev).eval a) * hw')
  choose Q hQ using hdvd
  have hQ' : B.adjugate * P = B.det • Matrix.of Q := Matrix.ext hQ
  have hBQ : B * Matrix.of Q = P := by
    refine smul_right_injective _ h0 ?_
    change B.det • (B * Matrix.of Q) = B.det • P
    rw [← Matrix.mul_smul, ← hQ', ← mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, one_mul]
  have htop : ∀ k, l.length < k → coeffs (Matrix.of Q) k = 0 := by
    obtain ⟨N, hN⟩ : ∃ N, ∀ i j, (Q i j).natDegree < N :=
      ⟨(Finset.univ.sup fun p : Fin 2 × Fin 2 => (Q p.1 p.2).natDegree) + 1, fun i j =>
        Nat.lt_succ_of_le (Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (Q p.1 p.2).natDegree)
          (Finset.mem_univ (i, j)))⟩
    have h : ∀ d k, N ≤ k + d → l.length < k → coeffs (Matrix.of Q) k = 0 := fun d => by
      induction d with
      | zero => exact fun k hk _ => Matrix.ext fun i j =>
          coeff_eq_zero_of_natDegree_lt ((hN i j).trans_le hk)
      | succ d ih =>
        intro k hk hk'
        have h5 := coeffs_succ_mul (factor a w) (Matrix.of Q) k
        rw [← hB, hBQ, h2 _ (Nat.succ_lt_succ hk'), ih (k + 1) (by omega) (by omega), mul_zero,
          sub_zero] at h5
        exact h5.symm
    exact fun k => h N k (Nat.le_add_left _ _)
  refine ⟨w, hw, Matrix.of Q, ⟨?_, ?_, ?_, ?_⟩, hB ▸ hBQ⟩
  · rw [← h1, ← hBQ, hB, List.length_cons, coeffs_succ_mul, htop _ (Nat.lt_succ_self _), mul_zero,
      sub_zero]
  · exact htop
  · refine mul_left_cancel_of_det h0 ?_
    rw [hBQ, ← h3, List.length_cons, add_comm, ← hBQ, turn_mul, hB, turn_factor]
  · refine mul_left_cancel₀ h0 ?_
    rw [← Matrix.det_mul, hBQ, h4, hdet]

/-- The linear factor depends continuously on the vector. -/
private theorem continuous_factor (a : ℂ) : Continuous (factor a) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [factor] <;> fun_prop

/-- The products of linear factors form a connected set. -/
private theorem isConnected_coeffs {l : List ℂ} (hl : ∀ a ∈ l, a.re ≠ 0) :
    IsConnected (coeffs '' symmetric l) := by
  induction l with
  | nil =>
    refine ⟨⟨_, 1, ⟨?_, fun k hk => ?_, ?_, by simp⟩, rfl⟩, Subsingleton.isPreconnected ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [coeffs]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [coeffs, coeff_one, (Nat.zero_lt_of_lt hk).ne']
    · ext1 i j
      fin_cases i <;> fin_cases j <;> simp [turn, Fin.rev]
    · rintro _ ⟨P, ⟨h1, h2, -⟩, rfl⟩ _ ⟨Q, ⟨h3, h4, -⟩, rfl⟩
      funext k
      rcases k.eq_zero_or_pos with rfl | hk
      · exact h1.trans h3.symm
      · exact (h2 k hk).trans (h4 k hk).symm
  | cons a l ih =>
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_real_of_complex, finrank_euclideanSpace,
        Fintype.card_fin]
      exact_mod_cast (by norm_num : 1 < 2 * 2)
    have h := ((isConnected_sphere hr 0 zero_le_one).prod
      (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))).image
      (fun p k => Nat.casesOn k 0 p.2 - factor a p.1 * p.2 k) ?_
    · convert h using 1
      ext c
      constructor
      · rintro ⟨P, hP, rfl⟩
        obtain ⟨w, hw, Q, hQ, rfl⟩ := exists_factor (hl a List.mem_cons_self) hP
        refine ⟨(w, coeffs Q), ⟨by simpa using hw, Q, hQ, rfl⟩, funext fun k => ?_⟩
        rcases k with _ | k
        · rw [coeffs_zero_mul]
          exact zero_sub _
        · exact (coeffs_succ_mul _ _ _).symm
      · rintro ⟨⟨w, _⟩, ⟨hw, Q, hQ, rfl⟩, rfl⟩
        refine ⟨_, factor_mul_mem a (sum_mul_conj (by simpa using hw)) hQ, funext fun k => ?_⟩
        rcases k with _ | k
        · rw [coeffs_zero_mul]
          exact (zero_sub _).symm
        · exact coeffs_succ_mul _ _ _
    · refine (continuous_pi fun k => Continuous.sub ?_ (((continuous_factor a).comp
        continuous_fst).matrix_mul ((continuous_apply k).comp continuous_snd))).continuousOn
      rcases k with _ | k
      · exact continuous_const
      · exact (continuous_apply k).comp continuous_snd

/-- The product over a symmetric configuration. -/
private theorem prod_of_symmetric {n : ℕ} {μ : Fin (2 * n) → ℂ}
    (hs : ∀ k, μ k.rev = -conj (μ k)) : ((List.ofFn fun j : Fin n =>
      μ (Fin.castLE (Nat.le_mul_of_pos_left n two_pos) j)).map fun a =>
        (X - C a) * (X + C (conj a))).prod = ∏ k, (X - C (μ k)) := by
  rw [List.map_ofFn, List.prod_ofFn, ← (finCongr (two_mul n).symm).prod_comp, Fin.prod_univ_add,
    ← Equiv.prod_comp Fin.revPerm fun j => X - C (μ (finCongr (two_mul n).symm (Fin.natAdd n j))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_
  rw [show finCongr (two_mul n).symm (Fin.natAdd n (Fin.revPerm j)) =
    (Fin.castLE (Nat.le_mul_of_pos_left n two_pos) j).rev from Fin.ext (by simp; omega), hs, C_neg,
    sub_neg_eq_add]

/-- The coordinates of a point as coefficients. -/
private theorem coeff_of_monic {n : ℕ} (y : Slice n) (i : Fin n) (a b : Fin 2) :
    -coeffs (blockPolynomial y) (n - 1 - i) a b = y.1 (i, a, b) := by
  have h : (Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a b).coeff (n - 1 - i) = 0 := by
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [coeff_X_pow, if_neg (by omega)]
    · exact coeff_zero _
  rw [coeffs, Matrix.map_apply, blockPolynomial, Matrix.sub_apply, coeff_sub, h, coeff_tail,
    zero_sub, neg_neg]

/-- A monic polynomial of matrices comes from a point of the slice. -/
private theorem exists_blockPolynomial_eq {n : ℕ} {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0)
    {P : Matrix (Fin 2) (Fin 2) ℂ[X]} (h1 : coeffs P n = 1) (h2 : ∀ k, n < k → coeffs P k = 0)
    (h3 : P.det = ∏ k, (X - C (μ k))) : ∃ y : Slice n, blockPolynomial y = P := by
  obtain ⟨T, hT⟩ : ∃ T, T = Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) - P := ⟨_, rfl⟩
  have hc : ∀ a b k, n ≤ k → (T a b).coeff k = 0 := fun a b k hk => by
    have h : (P a b).coeff k = coeffs P k a b := rfl
    rw [hT, Matrix.sub_apply, coeff_sub, h, Matrix.scalar_apply, Matrix.diagonal_apply]
    rcases hk.eq_or_lt with rfl | hk
    · rw [h1, Matrix.one_apply]
      split_ifs <;> simp
    · rw [h2 k hk]
      split_ifs <;> simp [coeff_X_pow, hk.ne']
  have ht : (T 0 0).coeff (n - 1) + (T 1 1).coeff (n - 1) = 0 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [hc _ _ _ (Nat.zero_le _), hc _ _ _ (Nat.zero_le _), add_zero]
    · have hd : ∀ a b c d, (T a b * T c d).coeff (n - 1 + n) = 0 := fun a b c d => by
        have h : ∀ a b, (T a b).natDegree ≤ n - 1 := fun a b =>
          natDegree_le_iff_coeff_eq_zero.2 fun k hk => hc a b k (by omega)
        exact coeff_eq_zero_of_natDegree_lt
          ((natDegree_mul_le_of_le (h a b) (h c d)).trans_lt (by omega))
      have h4 : P.det =
          X ^ (n + n) - X ^ n * (T 0 0 + T 1 1) + (T 0 0 * T 1 1 - T 0 1 * T 1 0) := by
        rw [Matrix.det_fin_two, hT]
        simp
        ring
      have h5 := coeff_prod_X_sub_C hn hμ
      rw [← h3, h4, show 2 * n - 1 = n - 1 + n by omega, coeff_add, coeff_sub, coeff_sub, hd, hd,
        coeff_X_pow, if_neg (by omega), mul_comm, coeff_mul_X_pow, coeff_add] at h5
      linear_combination -h5
  obtain ⟨y, hy⟩ := exists_tail_eq (fun a b => (degree_lt_iff_coeff_zero _ _).2 (hc a b)) ht
  exact ⟨y, by rw [blockPolynomial, hy, hT, sub_sub_cancel]⟩

/-- The points of a fibre over a configuration symmetric to the imaginary axis that are their own
mirror images form a connected set. -/
theorem isConnected_mirror_eq {n : ℕ} {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0)
    (hs : ∀ k, μ k.rev = -conj (μ k)) (hr : ∀ k, (μ k).re ≠ 0) :
    IsConnected {y | y ∈ fibre n μ ∧ mirror n y = y} := by
  obtain ⟨l, hl⟩ : ∃ l, l = List.ofFn fun j : Fin n =>
    μ (Fin.castLE (Nat.le_mul_of_pos_left n two_pos) j) := ⟨_, rfl⟩
  have hn : l.length = n := by rw [hl, List.length_ofFn]
  have hp := prod_of_symmetric hs
  rw [← hl] at hp
  have h := (isConnected_coeffs (l := l) fun a ha => by
    rw [hl, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact hr _).image (fun c => (WithLp.toLp 2 fun p => -c (n - 1 - p.1) p.2.1 p.2.2 :
      EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2))) ?_
  · have h1 : ∀ y : Slice n, (WithLp.toLp 2 fun p => -coeffs (blockPolynomial y) (n - 1 - p.1)
        p.2.1 p.2.2 : EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2)) = y.1 := fun y =>
      PiLp.ext fun p => coeff_of_monic y _ _ _
    have h2 : ∀ y : Slice n, turn n (blockPolynomial y) = blockPolynomial (mirror n y) := fun y =>
      Matrix.ext fun a b => (blockPolynomial_mirror y a b).symm
    have h3 : {y | y ∈ fibre n μ ∧ mirror n y = y} = {y | blockPolynomial y ∈ symmetric l} := by
      ext y
      rw [mem_ofPred_eq, mem_ofPred_eq, mem_fibre_iff hμ, ← hp, symmetric, mem_ofPred_eq, hn, h2]
      refine ⟨fun h => ⟨Matrix.ext fun a b => ?_, fun k hk => Matrix.ext fun a b => ?_,
        congrArg _ h.2, h.1⟩, fun h => ⟨h.2.2.2, Subtype.ext ?_⟩⟩
      · exact (coeff_blockPolynomial y a b).trans (Matrix.one_apply).symm
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_blockPolynomial_le y a b).trans_lt hk)
      · rw [← h1, h.2.2.1, h1]
    have h4 : Subtype.val '' {y : Slice n | blockPolynomial y ∈ symmetric l} =
        (fun c : ℕ → Matrix (Fin 2) (Fin 2) ℂ => (WithLp.toLp 2 fun p =>
          -c (n - 1 - p.1) p.2.1 p.2.2 : EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2))) ''
          (coeffs '' symmetric l) := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨_, hy, rfl⟩, h1 y⟩
      · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
        obtain ⟨y, rfl⟩ := exists_blockPolynomial_eq hμ (hn ▸ hP.1) (hn ▸ hP.2.1) (hp ▸ hP.2.2.2)
        exact ⟨y, hP, (h1 y).symm⟩
    rw [← h4] at h
    rw [h3]
    exact ⟨h.nonempty.of_image,
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected⟩
  · fun_prop

end FurtherTheory.SymplecticKhovanov
