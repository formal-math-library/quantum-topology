/-
The regular values of the adjoint quotient on the slice.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.BlockPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The regular values of the adjoint quotient

The fibre over a configuration consists of the points whose polynomial of `2 × 2` matrices has the
configuration as the roots of its determinant.  The differential of the adjoint quotient is onto at
the points where this polynomial has no zero, so on the whole fibre exactly for distinct roots.

## Main results

* `FurtherProofs.SeidelSmith.mem_fibre_iff`
* `FurtherProofs.SeidelSmith.surjective_fderiv_adjointQuotient_iff`
* `FurtherProofs.SeidelSmith.forall_surjective_fderiv_iff`
-/

open Matrix Polynomial SymplecticKhovanov

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The points of a fibre. -/
theorem mem_fibre_iff {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) (y : Slice n) :
    y ∈ fibre n μ ↔ (blockPolynomial y).det = ∏ k, (X - C (μ k)) := by
  rw [fibre, Set.mem_ofPred_eq, charpoly_sliceMatrix, hμ]
  simp only [zero_div, sub_zero]

/-- The entries of the monic polynomial of matrices. -/
theorem coeff_blockPolynomial (y : Slice n) (a b : Fin 2) :
    (blockPolynomial y a b).coeff n = if a = b then 1 else 0 := by
  rw [blockPolynomial, Matrix.sub_apply, coeff_sub,
    coeff_eq_zero_of_degree_lt (degree_tail_lt y a b), sub_zero, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The entries of the monic polynomial of matrices have degree at most `n`. -/
theorem natDegree_blockPolynomial_le (y : Slice n) (a b : Fin 2) :
    (blockPolynomial y a b).natDegree ≤ n := by
  refine natDegree_le_iff_degree_le.2
    ((degree_sub_le _ _).trans (max_le ?_ (degree_tail_lt y a b).le))
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The polynomial `P` of `2 × 2` matrices is monic of degree `n`. -/
structure IsMonicOfDegree (n : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ[X]) : Prop where
  natDegree_le : ∀ a b, (P a b).natDegree ≤ n
  coeff_eq : ∀ a b, (P a b).coeff n = if a = b then 1 else 0

/-- The polynomials of matrices of the slice are monic. -/
theorem isMonicOfDegree_blockPolynomial (y : Slice n) : IsMonicOfDegree n (blockPolynomial y) :=
  ⟨natDegree_blockPolynomial_le y, coeff_blockPolynomial y⟩

/-- Matrices of polynomials without a common zero generate the unit ideal. -/
theorem exists_mixedDet_eq_of_forall_eval_ne_zero {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hP : ∀ z, ∃ a b, (P a b).eval z ≠ 0) (q : ℂ[X]) : ∃ M, mixedDet P M = q := by
  let I : Ideal ℂ[X] := Ideal.span (Set.range fun p : Fin 2 × Fin 2 => P p.1 p.2)
  have hI : I = ⊤ := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
    have hg' : ∀ a b, g ∣ P a b := fun a b => by
      have h : P a b ∈ I := Ideal.subset_span ⟨(a, b), rfl⟩
      rw [hg] at h
      exact Ideal.mem_span_singleton.1 h
    rw [hg]
    refine Ideal.span_singleton_eq_top.2 (by_contra fun hu => ?_)
    obtain ⟨z, hz⟩ : ∃ z, g.IsRoot z := by
      by_cases h0 : g.degree = 0
      · exact absurd (isUnit_iff_degree_eq_zero.2 h0) hu
      · exact IsAlgClosed.exists_root g h0
    obtain ⟨a, b, hab⟩ := hP z
    exact hab (hz.dvd (hg' a b))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hI ▸ Submodule.mem_top : q ∈ I)
  refine ⟨!![c (1, 1), -c (1, 0); -c (0, 1), c (0, 0)], ?_⟩
  rw [← hc, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, mixedDet]
  simp
  ring

namespace IsMonicOfDegree

variable {P : Matrix (Fin 2) (Fin 2) ℂ[X]} (hP : IsMonicOfDegree n P)

include hP

/-- The degree of the determinant. -/
theorem natDegree_det_le : P.det.natDegree ≤ n + n := by
  rw [Matrix.det_fin_two]
  exact (natDegree_sub_le_of_le
    (natDegree_mul_le.trans (add_le_add (hP.natDegree_le 0 0) (hP.natDegree_le 1 1)))
    (natDegree_mul_le.trans (add_le_add (hP.natDegree_le 0 1) (hP.natDegree_le 1 0)))).trans
      (max_self _).le

/-- The highest coefficient of the determinant. -/
theorem coeff_det : P.det.coeff (n + n) = 1 := by
  rw [Matrix.det_fin_two, coeff_sub,
    coeff_mul_add_eq_of_natDegree_le (hP.natDegree_le 0 0) (hP.natDegree_le 1 1),
    coeff_mul_add_eq_of_natDegree_le (hP.natDegree_le 0 1) (hP.natDegree_le 1 0)]
  simp [hP.coeff_eq]

/-- The determinant is monic. -/
theorem monic_det : P.det.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ hP.natDegree_det_le hP.coeff_det

/-- The determinant has degree `2 n`. -/
theorem natDegree_det : P.det.natDegree = n + n :=
  natDegree_eq_of_le_of_coeff_ne_zero hP.natDegree_det_le (by simp [hP.coeff_det])

variable (hn : 1 ≤ n) {R : Matrix (Fin 2) (Fin 2) ℂ[X]} (hR : ∀ a b, (R a b).degree < n)

include hn hR

/-- The degree of the polarised determinant. -/
theorem natDegree_mixedDet_le : (mixedDet P R).natDegree ≤ n + (n - 1) := by
  have h : ∀ a b c d, (P a b * R c d).natDegree ≤ n + (n - 1) := fun a b c d =>
    natDegree_mul_le.trans (add_le_add (hP.natDegree_le a b)
      (natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
        (degree_lt_iff_coeff_zero _ _).1 (hR c d) k (by omega)))
  exact (natDegree_sub_le_of_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (h _ _ _ _)
    (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)).trans (by simp)

/-- The highest coefficient of the polarised determinant. -/
theorem coeff_mixedDet : (mixedDet P R).coeff (n + (n - 1)) =
    (R 0 0).coeff (n - 1) + (R 1 1).coeff (n - 1) := by
  have h : ∀ a b c d, (P a b * R c d).coeff (n + (n - 1)) =
      (if a = b then 1 else 0) * (R c d).coeff (n - 1) := fun a b c d => by
    rw [coeff_mul_add_eq_of_natDegree_le (hP.natDegree_le a b)
      (natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
        (degree_lt_iff_coeff_zero _ _).1 (hR c d) k (by omega)), hP.coeff_eq]
  rw [mixedDet, coeff_sub, coeff_sub, coeff_add, h, h, h, h]
  simp [add_comm]

omit hR in
/-- Polynomials of low degree are polarised determinants with matrices of lower degree. -/
theorem exists_mixedDet_eq (hy : ∀ z, ∃ a b, (P a b).eval z ≠ 0) {q : ℂ[X]}
    (hq : q.degree < (2 * n - 1 : ℕ)) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ[X], (∀ a b, (R a b).degree < n) ∧
      (R 0 0).coeff (n - 1) + (R 1 1).coeff (n - 1) = 0 ∧ mixedDet P R = q := by
  obtain ⟨M, hM⟩ := exists_mixedDet_eq_of_forall_eval_ne_zero hy q
  have hp : (matPolyEquiv P).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    ext a b
    rw [matPolyEquiv_coeff_apply, coeff_eq_zero_of_natDegree_lt ((hP.natDegree_le a b).trans_lt hk),
      Matrix.zero_apply]
  have hp' : (matPolyEquiv P).Monic := monic_of_natDegree_le_of_coeff_eq_one n hp <| by
    ext a b
    rw [matPolyEquiv_coeff_apply, hP.coeff_eq, Matrix.one_apply]
  have hR : ∀ a b, (matPolyEquiv.symm (matPolyEquiv M %ₘ matPolyEquiv P) a b).degree < n :=
    fun a b => (degree_lt_iff_coeff_zero _ _).2 fun k hk => by
      rw [matPolyEquiv_symm_apply_coeff, coeff_eq_zero_of_degree_lt, Matrix.zero_apply]
      exact ((degree_modByMonic_lt _ hp').trans_le (natDegree_le_iff_degree_le.1 hp)).trans_le
        (Nat.cast_le.2 hk)
  have hMR : matPolyEquiv.symm (matPolyEquiv M %ₘ matPolyEquiv P) +
      P * matPolyEquiv.symm (matPolyEquiv M /ₘ matPolyEquiv P) = M := by
    have h := congrArg matPolyEquiv.symm (modByMonic_add_div (matPolyEquiv M) (matPolyEquiv P))
    rwa [map_add, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
  generalize matPolyEquiv.symm (matPolyEquiv M %ₘ matPolyEquiv P) = R at hR hMR
  generalize matPolyEquiv.symm (matPolyEquiv M /ₘ matPolyEquiv P) = N at hMR
  have h1 : q = mixedDet P R + P.det * N.trace := by
    rw [← hM, ← hMR, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [mixedDet, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h2 : N.trace = 0 := by
    by_contra h
    have h5 := hP.monic_det.natDegree_mul' h
    rw [hP.natDegree_det, ← sub_eq_of_eq_add' h1] at h5
    have h6 : (q - mixedDet P R).natDegree ≤ n + (n - 1) :=
      (natDegree_sub_le_of_le
        (natDegree_le_iff_degree_le.2 (hq.le.trans (Nat.cast_le.2 (by omega))))
        (hP.natDegree_mixedDet_le hn hR)).trans (max_self _).le
    omega
  rw [h2, mul_zero, add_zero] at h1
  have h3 : q.coeff (n + (n - 1)) = 0 :=
    coeff_eq_zero_of_degree_lt (hq.trans_le (Nat.cast_le.2 (by omega)))
  rw [h1, hP.coeff_mixedDet hn hR] at h3
  exact ⟨R, hR, h3, h1.symm⟩

end IsMonicOfDegree

/-- The polarised determinants with points of the slice have low degree. -/
theorem degree_mixedDet_tail_lt (hn : 1 ≤ n) (y v : Slice n) :
    (mixedDet (blockPolynomial y) (tail v)).degree < (2 * n - 1 : ℕ) := by
  have h := (isMonicOfDegree_blockPolynomial y).coeff_mixedDet hn (degree_tail_lt v)
  have h1 : ∀ a, (tail v a a).coeff (n - 1) = v.1 (⟨0, hn⟩, a, a) := fun a => by
    simpa using coeff_tail v a a ⟨0, hn⟩
  rw [h1, h1, v.2 ⟨0, hn⟩ rfl] at h
  refine (degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_
  rcases hk.eq_or_lt with hk | hk
  · rwa [← hk, show 2 * n - 1 = n + (n - 1) by omega]
  · exact coeff_eq_zero_of_natDegree_lt
      (((isMonicOfDegree_blockPolynomial y).natDegree_mixedDet_le hn (degree_tail_lt v)).trans_lt
        (by omega))

/-- **The regular points.** -/
theorem surjective_fderiv_adjointQuotient_iff (hn : 1 ≤ n) (y : Slice n) :
    Function.Surjective (fderiv ℂ (adjointQuotient n) y) ↔
      ∀ z, ∃ a b, (blockPolynomial y a b).eval z ≠ 0 := by
  refine ⟨fun h z => ?_, fun h c => ?_⟩
  · by_contra! hz
    obtain ⟨v, hv⟩ := h (Pi.single ⟨0, by omega⟩ 1)
    have h1 : mixedDet (blockPolynomial y) (tail v) = -1 := by
      ext k
      by_cases hk : k < 2 * n - 1
      · have h2 := congrFun hv ⟨k, hk⟩
        rw [fderiv_adjointQuotient_apply] at h2
        refine (neg_eq_iff_eq_neg.1 h2).trans ?_
        rw [coeff_neg, coeff_one, Pi.single_apply]
        simp [Fin.ext_iff]
      · rw [coeff_eq_zero_of_degree_lt ((degree_mixedDet_tail_lt hn y v).trans_le
          (Nat.cast_le.2 (not_lt.1 hk))), coeff_neg, coeff_one, if_neg (by omega), neg_zero]
    have h2 := congrArg (eval z) h1
    simp [mixedDet, hz] at h2
  · obtain ⟨T, h1, h2, hT⟩ := (isMonicOfDegree_blockPolynomial y).exists_mixedDet_eq hn h
      (q := -∑ k : Fin (2 * n - 1), monomial k (c k)) <| by
      rw [degree_neg]
      refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => ?_)
      exact (degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 k.2)
    obtain ⟨v, rfl⟩ := exists_tail_eq h1 h2
    refine ⟨v, funext fun k => ?_⟩
    rw [fderiv_adjointQuotient_apply, hT, coeff_neg, neg_neg, finsetSum_coeff,
      Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), coeff_monomial, if_pos rfl]
    rw [coeff_monomial, if_neg fun h => hj (Fin.ext h)]

/-- The coefficient of the trace of the determinant. -/
theorem coeff_det_blockPolynomial (hn : 1 ≤ n) (y : Slice n) :
    (blockPolynomial y).det.coeff (2 * n - 1) = 0 := by
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
  have h := trace_eq_neg_charpoly_coeff (sliceMatrix y)
  rw [show (sliceMatrix y).trace = 0 from sliceMatrix_mem_sl y, charpoly_sliceMatrix] at h
  simpa [mul_comm] using h.symm

/-- The adjoint quotient determines the determinant. -/
theorem adjointQuotient_eq_iff (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = 2 * n)
    (h0 : p.coeff (2 * n - 1) = 0) (y : Slice n) :
    adjointQuotient n y = (fun k : Fin (2 * n - 1) => p.coeff k) ↔ (blockPolynomial y).det = p := by
  refine ⟨fun h => ?_, fun h => funext fun k => by rw [adjointQuotient_apply, h]⟩
  ext k
  rcases lt_trichotomy k (2 * n - 1) with hk | rfl | hk
  · rw [← adjointQuotient_apply y ⟨k, hk⟩, h]
  · rw [h0, coeff_det_blockPolynomial hn]
  · rcases (show 2 * n ≤ k by omega).eq_or_lt with rfl | hk
    · rw [← hd, hp.coeff_natDegree, hd, two_mul, (isMonicOfDegree_blockPolynomial y).coeff_det]
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk), coeff_eq_zero_of_natDegree_lt
        ((isMonicOfDegree_blockPolynomial y).natDegree_det.trans_lt (by omega))]

/-- The coefficient of the mean. -/
theorem coeff_prod_X_sub_C (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) :
    (∏ k, (X - C (μ k))).coeff (2 * n - 1) = 0 := by
  have h := prod_X_sub_C_coeff_card_pred Finset.univ μ (by simp; omega)
  rwa [Finset.card_univ, Fintype.card_fin, hμ, neg_zero] at h

/-- **The fibres are the level sets of the adjoint quotient.** -/
theorem fibre_eq_preimage (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) :
    fibre n μ = adjointQuotient n ⁻¹' {fun k => (∏ k, (X - C (μ k))).coeff k} := by
  ext y
  rw [mem_fibre_iff hμ, Set.mem_preimage, Set.mem_singleton_iff,
    adjointQuotient_eq_iff hn (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
      (by simp) (coeff_prod_X_sub_C hn hμ)]

/-- Every level set is a fibre. -/
theorem exists_preimage_eq_fibre (hn : 1 ≤ n) (c : Fin (2 * n - 1) → ℂ) :
    ∃ μ : Fin (2 * n) → ℂ, ∑ k, μ k = 0 ∧ adjointQuotient n ⁻¹' {c} = fibre n μ := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ k : Fin (2 * n - 1), monomial k (c k) := ⟨_, rfl⟩
  have hq1 : q.degree < (2 * n - 1 : ℕ) := by
    rw [hq]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ => ?_)
    exact (degree_monomial_le _ _).trans_lt (Nat.cast_lt.2 k.2)
  have hq2 : q.degree < (2 * n : ℕ) := hq1.trans_le (Nat.cast_le.2 (by omega))
  have hp : (X ^ (2 * n) + q).Monic := monic_X_pow_add hq2
  have hd : (X ^ (2 * n) + q).natDegree = 2 * n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hs := IsAlgClosed.splits (X ^ (2 * n) + q)
  have hc : (X ^ (2 * n) + q).roots.toList.length = 2 * n := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  let μ : Fin (2 * n) → ℂ := fun k => (X ^ (2 * n) + q).roots.toList.get (k.cast hc.symm)
  have hμ : X ^ (2 * n) + q = ∏ k, (X - C (μ k)) := by
    have h := hs.eq_prod_roots_of_monic hp
    rw [← Multiset.coe_toList (roots _), Multiset.map_coe, Multiset.prod_coe,
      ← Fin.prod_univ_fun_getElem] at h
    exact h.trans (Fintype.prod_equiv (finCongr hc) _ _ fun _ => rfl)
  have h0 : (X ^ (2 * n) + q).coeff (2 * n - 1) = 0 := by
    rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, coeff_eq_zero_of_degree_lt hq1]
  have hμ0 : ∑ k, μ k = 0 := by
    have h := prod_X_sub_C_coeff_card_pred Finset.univ μ
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rwa [Finset.card_univ, Fintype.card_fin, ← hμ, h0, zero_eq_neg] at h
  refine ⟨μ, hμ0, ?_⟩
  rw [fibre_eq_preimage hn hμ0, ← hμ]
  congr 2
  ext k
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, hq, finsetSum_coeff,
    Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), coeff_monomial, if_pos rfl]
  rw [coeff_monomial, if_neg fun h => hj (Fin.ext h)]

/-- Diagonal points of a fibre. -/
theorem exists_mem_fibre (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0)
    {s : Finset (Fin (2 * n))} (hs : s.card = n) : ∃ y ∈ fibre n μ, blockPolynomial y =
      Matrix.diagonal ![∏ k ∈ s, (X - C (μ k)), ∏ k ∈ sᶜ, (X - C (μ k))] := by
  have hs' : sᶜ.card = n := by
    rw [Finset.card_compl, hs, Fintype.card_fin]
    omega
  have h1 : ∀ t : Finset (Fin (2 * n)), t.card = n →
      (X ^ n - ∏ k ∈ t, (X - C (μ k))).degree < (n : WithBot ℕ) ∧
        (X ^ n - ∏ k ∈ t, (X - C (μ k))).coeff (n - 1) = ∑ k ∈ t, μ k := fun t ht => by
    have hm : (∏ k ∈ t, (X - C (μ k))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hd : (∏ k ∈ t, (X - C (μ k))).degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hm.ne_zero, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp [ht]
    refine ⟨?_, ?_⟩
    · have h := degree_sub_lt_left (p := X ^ n) (q := ∏ k ∈ t, (X - C (μ k)))
        (by rw [degree_X_pow, hd]) (monic_X_pow n).ne_zero
        (by rw [(monic_X_pow n).leadingCoeff, hm.leadingCoeff])
      rwa [degree_X_pow] at h
    · have h := prod_X_sub_C_coeff_card_pred t μ (by omega)
      rw [ht] at h
      rw [coeff_sub, coeff_X_pow, if_neg (by omega), h, zero_sub, neg_neg]
  obtain ⟨y, hy⟩ := exists_tail_eq (n := n) (T := Matrix.diagonal
    ![X ^ n - ∏ k ∈ s, (X - C (μ k)), X ^ n - ∏ k ∈ sᶜ, (X - C (μ k))]) (fun a b => by
      fin_cases a <;> fin_cases b <;>
        simp [h1 s hs, h1 sᶜ hs']) (by
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(h1 s hs).2, (h1 sᶜ hs').2, Finset.sum_add_sum_compl, hμ])
  have h2 : blockPolynomial y =
      Matrix.diagonal ![∏ k ∈ s, (X - C (μ k)), ∏ k ∈ sᶜ, (X - C (μ k))] := by
    rw [blockPolynomial, hy]
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨y, (mem_fibre_iff hμ y).2 ?_, h2⟩
  rw [h2, Matrix.det_diagonal, Fin.prod_univ_two]
  exact Finset.prod_mul_prod_compl s _

/-- A polynomial of matrices has no zero if the roots of its determinant are distinct. -/
theorem exists_eval_ne_zero {ι : Type*} [Fintype ι] {P : Matrix (Fin 2) (Fin 2) ℂ[X]} {μ : ι → ℂ}
    (hP : P.det = ∏ k, (X - C (μ k))) (hμ : Function.Injective μ) (z : ℂ) :
    ∃ a b, (P a b).eval z ≠ 0 := by
  by_contra! hz
  have h1 : (X - C z) * (X - C z) ∣ P.det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul (dvd_iff_isRoot.2 (hz _ _)) (dvd_iff_isRoot.2 (hz _ _)))
      (mul_dvd_mul (dvd_iff_isRoot.2 (hz _ _)) (dvd_iff_isRoot.2 (hz _ _)))
  rw [hP] at h1
  exact not_isUnit_X_sub_C z ((separable_prod_X_sub_C_iff.2 hμ).squarefree _ h1)

/-- **The regular values** are the configurations of distinct points. -/
theorem forall_surjective_fderiv_iff (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) :
    (∀ y ∈ fibre n μ, Function.Surjective (fderiv ℂ (adjointQuotient n) y)) ↔
      Function.Injective μ := by
  refine ⟨fun h i j hij => by_contra fun hne => ?_, fun h y hy => ?_⟩
  · obtain ⟨s, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := {i}) (t := {j}ᶜ) (n := n)
      (by simpa using Ne.symm hne) (by simpa using hn) (by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
        omega)
    obtain ⟨y, hy, hy'⟩ := exists_mem_fibre hn hμ h3
    obtain ⟨a, b, hab⟩ := (surjective_fderiv_adjointQuotient_iff hn y).1 (h y hy) (μ i)
    refine hab ?_
    have hi : i ∈ s := h1 (Finset.mem_singleton_self i)
    have hj : j ∈ sᶜ := Finset.mem_compl.2 fun hj => by simpa using h2 hj
    have h4 : ∀ t : Finset (Fin (2 * n)), ∀ k ∈ t, μ i = μ k →
        eval (μ i) (∏ k ∈ t, (X - C (μ k))) = 0 := fun t k hk hik => by
      rw [eval_prod]
      exact Finset.prod_eq_zero hk (by simp [hik])
    rw [hy']
    fin_cases a <;> fin_cases b <;> simp [h4 s i hi rfl, h4 sᶜ j hj hij]
  · exact (surjective_fderiv_adjointQuotient_iff hn y).2
      (exists_eval_ne_zero ((mem_fibre_iff hμ y).1 hy) h)

end FurtherProofs.SeidelSmith
