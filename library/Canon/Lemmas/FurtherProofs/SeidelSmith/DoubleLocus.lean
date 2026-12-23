/-
The loci of matrices with a double eigenvalue.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily

/-!
# Double eigenvalues with two eigenvectors

The eigenvectors of a matrix of the slice for the eigenvalue `d` correspond to the kernel of the
value at `d` of its polynomial of `2 × 2` matrices.  So the matrices with a two-dimensional
eigenspace are those whose polynomial is divisible by `x - d`.

## Main results

* `FurtherProofs.SeidelSmith.mem_doubleLocus_iff`
* `FurtherProofs.SeidelSmith.IsMonicOfDegree.exists_tail`: directions with a given value at `d`.
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The product of a matrix of the slice with a vector. -/
theorem sliceMatrix_mulVec (y : Slice (n + 1)) (w : Fin (n + 1) × Fin 2 → ℂ) (i : Fin (n + 1))
    (a : Fin 2) : (sliceMatrix y *ᵥ w) (i, a) = ∑ b, y.1 (i, a, b) * w (0, b) +
      if h : i.val + 1 < n + 1 then w (⟨i.val + 1, h⟩, a) else 0 := by
  have h1 : ∑ q : Fin (n + 1) × Fin 2, (if q.1.val = 0 then y.1 (i, a, q.2) else 0) * w q =
      ∑ b, y.1 (i, a, b) * w (0, b) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single 0 (fun j _ hj => ?_) (by simp)]
    · simp
    · exact Finset.sum_eq_zero fun b _ => by
        rw [if_neg (show (j, b).1.val ≠ 0 from fun h => hj (Fin.ext h)), zero_mul]
  have h2 : ∑ q : Fin (n + 1) × Fin 2, (if i.val + 1 = q.1.val ∧ a = q.2 then 1 else 0) * w q =
      if h : i.val + 1 < n + 1 then w (⟨i.val + 1, h⟩, a) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩, a) (fun q _ hq => ?_) (by simp)]
      · simp
      · rw [if_neg fun h => hq (Prod.ext (Fin.ext h.1.symm) h.2.symm), zero_mul]
    · exact Finset.sum_eq_zero fun q _ => by
        rw [if_neg (by have := q.1.2; omega), zero_mul]
  rw [← h1, ← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [← add_mul]; rfl

/-- The polynomials with the entries of a vector as coefficients. -/
def vectorPolynomial (w : Fin (n + 1) × Fin 2 → ℂ) (a : Fin 2) : ℂ[X] :=
  ∑ i : Fin (n + 1), monomial (n - i) (w (i, a))

/-- Its coefficients. -/
theorem coeff_vectorPolynomial (w : Fin (n + 1) × Fin 2 → ℂ) (a : Fin 2) (i : Fin (n + 1)) :
    (vectorPolynomial w a).coeff (n - i) = w (i, a) := by
  rw [vectorPolynomial, finsetSum_coeff, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
    coeff_monomial, if_pos rfl]
  rw [coeff_monomial, if_neg fun h => hj (Fin.ext (by omega))]

/-- Its higher coefficients vanish. -/
theorem coeff_vectorPolynomial_of_lt (w : Fin (n + 1) × Fin 2 → ℂ) (a : Fin 2) {k : ℕ}
    (hk : n < k) : (vectorPolynomial w a).coeff k = 0 := by
  rw [vectorPolynomial, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial, if_neg (by omega)]

/-- **Eigenvectors** as solutions of a linear equation between polynomials. -/
theorem mulVec_eq_zero_iff (y : Slice (n + 1)) (d : ℂ) (w : Fin (n + 1) × Fin 2 → ℂ) :
    (d • (1 : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ) - sliceMatrix y) *ᵥ w = 0 ↔
      ∀ a, (X - C d) * vectorPolynomial w a = ∑ b, blockPolynomial y a b * C (w (0, b)) := by
  have h1 : ∀ a (i : Fin (n + 1)), ((X - C d) * vectorPolynomial w a).coeff (n - i) =
      (if h : i.val + 1 < n + 1 then w (⟨i.val + 1, h⟩, a) else 0) - d * w (i, a) := fun a i => by
    rw [sub_mul, coeff_sub, coeff_C_mul, coeff_vectorPolynomial]
    congr 1
    split_ifs with h
    · rw [← coeff_vectorPolynomial w a ⟨i.val + 1, h⟩,
        show n - i.val = n - (i.val + 1) + 1 by omega, coeff_X_mul]
    · rw [show n - i.val = 0 by omega, mul_coeff_zero, coeff_X_zero, zero_mul]
  have h2 : ∀ a (i : Fin (n + 1)), (∑ b, blockPolynomial y a b * C (w (0, b))).coeff (n - i) =
      -∑ b, y.1 (i, a, b) * w (0, b) := fun a i => by
    rw [finsetSum_coeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : (Matrix.scalar (Fin 2) (X ^ (n + 1) : ℂ[X]) a b).coeff (n - i) = 0 := by
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [coeff_X_pow, show n - i.val ≠ n + 1 by omega]
    have h' := coeff_tail y a b i
    rw [Nat.add_sub_cancel] at h'
    rw [coeff_mul_C, blockPolynomial, Matrix.sub_apply, coeff_sub, h, h', zero_sub, neg_mul]
  have h3 : ∀ a, ((X - C d) * vectorPolynomial w a).coeff (n + 1) =
      (∑ b, blockPolynomial y a b * C (w (0, b))).coeff (n + 1) := fun a => by
    have h := coeff_vectorPolynomial w a 0
    rw [Fin.val_zero, Nat.sub_zero] at h
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, h,
      coeff_vectorPolynomial_of_lt w a n.lt_succ_self, finsetSum_coeff]
    simp [coeff_blockPolynomial]
  have h4 : ∀ a k, n + 1 < k → ((X - C d) * vectorPolynomial w a).coeff k =
      (∑ b, blockPolynomial y a b * C (w (0, b))).coeff k := fun a k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [sub_mul, coeff_sub, Nat.succ_eq_add_one, coeff_X_mul, coeff_C_mul,
      coeff_vectorPolynomial_of_lt w a (by omega), coeff_vectorPolynomial_of_lt w a (by omega),
      finsetSum_coeff, mul_zero, sub_zero]
    exact (Finset.sum_eq_zero fun b _ => by
      rw [coeff_mul_C, coeff_eq_zero_of_natDegree_lt
        ((natDegree_blockPolynomial_le y a b).trans_lt hk), zero_mul]).symm
  have h5 : ∀ i a, ((d • (1 : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ) -
      sliceMatrix y) *ᵥ w) (i, a) = (∑ b, blockPolynomial y a b * C (w (0, b))).coeff (n - i) -
        ((X - C d) * vectorPolynomial w a).coeff (n - i) := fun i a => by
    rw [h1, h2, Matrix.sub_mulVec, Pi.sub_apply, sliceMatrix_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun h a => ?_, fun h => funext fun p => ?_⟩
  · ext k
    rcases lt_trichotomy k (n + 1) with hk | rfl | hk
    · have h6 := (h5 ⟨n - k, by omega⟩ a).symm
      rw [h, Pi.zero_apply, sub_eq_zero] at h6
      simpa [show n - (n - k) = k by omega] using h6.symm
    · exact h3 a
    · exact h4 a k hk
  · rw [h5, h, sub_self, Pi.zero_apply]

/-- A monic polynomial of matrices with a zero is divisible by a linear factor. -/
theorem IsMonicOfDegree.exists_eq_mul {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hP : IsMonicOfDegree (n + 1) P) {d : ℂ} (h : ∀ a b, (P a b).eval d = 0) :
    ∃ Q, IsMonicOfDegree n Q ∧ ∀ a b, P a b = (X - C d) * Q a b := by
  have h1 : ∀ a b, P a b = (X - C d) * (P a b /ₘ (X - C d)) := fun a b =>
    (mul_divByMonic_eq_iff_isRoot.2 (h a b)).symm
  have h2 : ∀ a b, (P a b /ₘ (X - C d)).natDegree ≤ n := fun a b => by
    have := hP.natDegree_le a b
    rw [natDegree_divByMonic _ (monic_X_sub_C d), natDegree_X_sub_C]
    omega
  refine ⟨Matrix.of fun a b => P a b /ₘ (X - C d), ⟨h2, fun a b => ?_⟩, h1⟩
  have h3 := hP.coeff_eq a b
  rwa [h1, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((h2 a b).trans_lt n.lt_succ_self), mul_zero, sub_zero] at h3

/-- **Two-dimensional eigenspaces** are zeros of the polynomial of matrices. -/
theorem two_le_finrank_ker_iff (y : Slice (n + 1)) (d : ℂ) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
      (d • (1 : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ) - sliceMatrix y))) ↔
        ∀ a b, (blockPolynomial y a b).eval d = 0 := by
  set K := LinearMap.ker (Matrix.toLin'
    (d • (1 : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ) - sliceMatrix y)) with hK
  have hmem : ∀ w, w ∈ K ↔ ∀ a, (X - C d) * vectorPolynomial w a =
      ∑ b, blockPolynomial y a b * C (w (0, b)) := fun w => by
    rw [hK, LinearMap.mem_ker, Matrix.toLin'_apply, mulVec_eq_zero_iff]
  refine ⟨fun h a b => ?_, fun h => ?_⟩
  · let f : K →ₗ[ℂ] (Fin 2 → ℂ) :=
      LinearMap.funLeft ℂ ℂ (fun a : Fin 2 => ((0 : Fin (n + 1)), a)) ∘ₗ K.subtype
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun w hw => by
      refine Subtype.ext (funext fun p => ?_)
      have h1 := (hmem w).1 w.2 p.2
      rw [Finset.sum_eq_zero fun b _ => by
        rw [show w.1 (0, b) = 0 from congrFun hw b, C_0, mul_zero]] at h1
      rw [← coeff_vectorPolynomial w.1 p.2 p.1,
        (mul_eq_zero.1 h1).resolve_left (X_sub_C_ne_zero d), coeff_zero]
      rfl
    have h2 := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_fin_fun] at h2
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((le_antisymm h2 h).trans (Module.finrank_fin_fun ℂ).symm)).1 hf (Pi.single b 1)
    have h1 := congrArg (eval d) ((hmem w).1 w.2 a)
    rw [Finset.sum_eq_single b (fun c _ hc => by
      rw [show w.1 (0, c) = 0 from (congrFun hw c).trans (Pi.single_eq_of_ne hc 1), C_0, mul_zero])
      (by simp), show w.1 (0, b) = 1 from (congrFun hw b).trans (Pi.single_eq_same b 1)] at h1
    simpa using h1.symm
  · obtain ⟨Q, hQ, hPQ⟩ := (isMonicOfDegree_blockPolynomial y).exists_eq_mul h
    let w : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) × Fin 2 → ℂ) :=
      { toFun := fun u p => ∑ b, (Q p.2 b).coeff (n - p.1) * u b
        map_add' := fun u v => funext fun p => by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => funext fun p => by
          simp [mul_left_comm, mul_add] }
    have h1 : ∀ u b, w u (0, b) = u b := fun u b => by
      change ∑ c, (Q b c).coeff (n - 0) * u c = u b
      simp [hQ.coeff_eq]
    have h2 : ∀ u a, vectorPolynomial (w u) a = ∑ b, Q a b * C (u b) := fun u a => by
      ext k
      rw [finsetSum_coeff]
      simp only [coeff_mul_C]
      by_cases hk : k ≤ n
      · have h3 := coeff_vectorPolynomial (w u) a ⟨n - k, by omega⟩
        rw [show n - (⟨n - k, by omega⟩ : Fin (n + 1)).val = k from Nat.sub_sub_self hk] at h3
        rw [h3]
        change ∑ b, (Q a b).coeff (n - (n - k)) * u b = _
        rw [Nat.sub_sub_self hk]
      · rw [coeff_vectorPolynomial_of_lt _ _ (not_le.1 hk)]
        exact (Finset.sum_eq_zero fun b _ => by rw [coeff_eq_zero_of_natDegree_lt
          ((hQ.natDegree_le a b).trans_lt (not_le.1 hk)), zero_mul]).symm
    have h3 : ∀ u, w u ∈ K := fun u => (hmem _).2 fun a => by
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [h1, hPQ, mul_assoc]
    have h4 := LinearMap.finrank_le_finrank_of_injective (f := w.codRestrict K h3)
      fun u v huv => funext fun b => by
        rw [← h1 u, ← h1 v]
        exact congrFun (congrArg Subtype.val huv) (0, b)
    rwa [Module.finrank_fin_fun] at h4

/-- **The double loci.** -/
theorem mem_doubleLocus_iff (y : Slice (n + 1)) (d : ℂ) (others : Fin (2 * n) → ℂ) :
    y ∈ doubleLocus n d others ↔ ∃ Q, IsMonicOfDegree n Q ∧
      (∀ a b, blockPolynomial y a b = (X - C d) * Q a b) ∧ Q.det = ∏ k, (X - C (others k)) := by
  have h1 : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, blockPolynomial y a b = (X - C d) * Q a b) →
      (blockPolynomial y).det = (X - C d) ^ 2 * Q.det := fun Q h => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, h, h, h, h]
    ring
  rw [doubleLocus, Set.mem_ofPred_eq, two_le_finrank_ker_iff, charpoly_sliceMatrix]
  refine ⟨fun h => ?_, fun ⟨Q, hQ, hPQ, hdet⟩ => ⟨by rw [h1 Q hPQ, hdet], fun a b => ?_⟩⟩
  · obtain ⟨Q, hQ, hPQ⟩ := (isMonicOfDegree_blockPolynomial y).exists_eq_mul h.2
    exact ⟨Q, hQ, hPQ, mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero d))
      ((h1 Q hPQ).symm.trans h.1)⟩
  · rw [hPQ, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- The polarised determinant with a constant matrix. -/
theorem IsMonicOfDegree.natDegree_mixedDet_map_le {Q : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hQ : IsMonicOfDegree n Q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (mixedDet Q (A.map C)).natDegree ≤ n := by
  have h : ∀ a b c d, (Q a b * A.map C c d).natDegree ≤ n := fun a b c d =>
    (natDegree_mul_C_le _ _).trans (hQ.natDegree_le a b)
  exact (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (h _ _ _ _)
    (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)).trans (by simp)

/-- **Directions with a given value at one point.** -/
theorem IsMonicOfDegree.exists_tail {Q : Matrix (Fin 2) (Fin 2) ℂ[X]} (hQ : IsMonicOfDegree n Q)
    (hQ0 : ∀ z, ∃ a b, (Q a b).eval z ≠ 0) {d : ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ} {q : ℂ[X]}
    (hq : q.degree < (2 * n : ℕ)) (hA : (mixedDet Q (A.map C)).eval d = q.eval d) :
    ∃ v : Slice (n + 1), (∀ a b, (tail v a b).eval d = A a b) ∧ mixedDet Q (tail v) = q := by
  have h0 : ∀ (S : ℂ[X]) (a : ℂ) (k : ℕ), (C a + (X - C d) * S).coeff (k + 1) =
      S.coeff k - d * S.coeff (k + 1) := fun S a k => by
    rw [coeff_add, coeff_C_succ, zero_add, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  obtain ⟨S, hS, hS0, hS1⟩ : ∃ S : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, (S a b).degree < n) ∧
      (C (A 0 0) + (X - C d) * S 0 0).coeff n + (C (A 1 1) + (X - C d) * S 1 1).coeff n = 0 ∧
        (X - C d) * mixedDet Q S = q - mixedDet Q (A.map C) := by
    rcases n with _ | n
    · have h1 : ∀ a b, Q a b = C (if a = b then 1 else 0) := fun a b => by
        rw [← hQ.coeff_eq, ← eq_C_of_natDegree_le_zero (hQ.natDegree_le a b)]
      have h2 : q = 0 := degree_eq_bot.1 (by simpa using hq)
      subst h2
      have h3 : A 0 0 + A 1 1 = 0 := by simpa [mixedDet, h1, add_comm] using hA
      refine ⟨0, by simp, by simpa using h3, ?_⟩
      simp [mixedDet, h1, ← C_add, add_comm (A 1 1), h3]
    · have h1 := natDegree_sub_le_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
        (degree_lt_iff_coeff_zero q _).1 hq k (by omega : 2 * n + 1 < k))
          (hQ.natDegree_mixedDet_map_le A)
      obtain ⟨S, hS, hS0, hS1⟩ := hQ.exists_mixedDet_eq (by omega) hQ0
        (q := (q - mixedDet Q (A.map C)) /ₘ (X - C d)) (by
          refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
          rw [natDegree_divByMonic _ (monic_X_sub_C d), natDegree_X_sub_C]
          omega)
      have h2 : ∀ a, (S a a).coeff (n + 1) = 0 := fun a =>
        (degree_lt_iff_coeff_zero _ _).1 (hS a a) _ le_rfl
      refine ⟨S, hS, ?_, by rw [hS1, mul_divByMonic_eq_iff_isRoot.2 (by simp [hA])]⟩
      rw [h0, h0, h2, h2, mul_zero, sub_zero, sub_zero]
      exact hS0
  obtain ⟨v, hv⟩ := exists_tail_eq (n := n + 1)
    (T := Matrix.of fun a b => C (A a b) + (X - C d) * S a b) (fun a b => by
      refine (degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Matrix.of_apply, Nat.succ_eq_add_one, h0,
        (degree_lt_iff_coeff_zero _ _).1 (hS a b) k (by omega),
        (degree_lt_iff_coeff_zero _ _).1 (hS a b) (k + 1) (by omega), mul_zero, sub_zero]) (by
      rw [Nat.add_sub_cancel]
      exact hS0)
  refine ⟨v, fun a b => by simp [hv], ?_⟩
  rw [← add_sub_cancel (mixedDet Q (A.map C)) q, ← hS1, hv]
  simp only [mixedDet, Matrix.of_apply, Matrix.map_apply]
  ring

end FurtherProofs.SeidelSmith
