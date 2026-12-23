/-
The double zeros of the resultant of the first row on a fibre.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleResidue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown

/-!
# Double zeros of the resultant

The resultant of the first row of a point of a fibre is zero if the first row is zero at a root of
the determinant.  There the first row is changed by a tangent vector of the fibre that does not
change it at the other roots at which it is zero.  If there is only one such root, the resultant
changes, too.  So where the derivative of the resultant along the fibre is zero, there are two such
roots, and the derivatives of the values of the first row at them are independent.

## Main results

* `SymplecticKhovanov.rowCramer_ne_zero`: a determinant of Cramer's rule that is not zero.
* `SymplecticKhovanov.exists_tail_eq_mul`: the tangent vector.
* `SymplecticKhovanov.exists_ne_of_fderiv_eq_zero`: two roots at which the first row is zero.
* `SymplecticKhovanov.exists_rootValue_eq_zero`: the derivatives there are independent.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Polynomial FurtherProofs.SeidelSmith
  SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {m : ℕ}

/-- A determinant of Cramer's rule is not zero if its columns are independent. -/
theorem rowCramer_ne_zero {w : Fin 2 → Fin (m + 1) → ℂ} {g : ℂ[X]}
    (hg : g ∈ degreeLT ℂ (m + 1 + (m + 1)))
    (h : ∀ (c : ℂ) (p q : ℂ[X]), p ∈ degreeLT ℂ m → q ∈ degreeLT ℂ (m + 1) →
      rowPolynomial w 1 * p - rowPolynomial w 0 * q = C c * g → c = 0 ∧ p = 0 ∧ q = 0) :
    rowCramer w g ≠ 0 := fun h0 => by
  set i := Fin.castAdd (m + 1) (Fin.last m) with hi
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    ((Matrix.cramer_apply _ (fun j : Fin (m + 1 + (m + 1)) => g.coeff j) i).symm.trans h0)
  obtain ⟨p, hp, hpv⟩ : ∃ p ∈ degreeLT ℂ (m + 1), ∀ j : Fin (m + 1),
      p.coeff j = Function.update v i 0 (Fin.castAdd (m + 1) j) :=
    ⟨_, ((degreeLTEquiv ℂ (m + 1)).symm _).2, fun j =>
      congrFun ((degreeLTEquiv ℂ (m + 1)).apply_symm_apply _) j⟩
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ degreeLT ℂ (m + 1), ∀ j : Fin (m + 1),
      q.coeff j = -v (Fin.natAdd (m + 1) j) :=
    ⟨_, ((degreeLTEquiv ℂ (m + 1)).symm _).2, fun j =>
      congrFun ((degreeLTEquiv ℂ (m + 1)).apply_symm_apply fun j => -v (Fin.natAdd (m + 1) j)) j⟩
  have h1 : Fin.addCases (fun j : Fin (m + 1) => p.coeff j) (fun j : Fin (m + 1) => -q.coeff j) =
      Function.update v i 0 := by
    ext j
    refine j.addCases (fun j => ?_) fun j => ?_
    · rw [Fin.addCases_left, hpv]
    · rw [Fin.addCases_right, hqv, neg_neg, Function.update_of_ne]
      simp [hi, Fin.ext_iff]
      omega
  have h2 := sylvester_mulVec w hp hq
  rw [h1] at h2
  have hP := natDegree_rowPolynomial_le w
  have h3 : rowPolynomial w 1 * p - rowPolynomial w 0 * q = C (-v i) * g := by
    refine sub_eq_zero.1 (ext fun k => ?_)
    by_cases hk : k < m + 1 + (m + 1)
    · have h4 := congrFun hv' ⟨k, hk⟩
      have h5 := congrFun h2 ⟨k, hk⟩
      rw [Matrix.mulVec_apply_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h4 h5
      rw [Matrix.updateCol_self, Finset.sum_congr rfl fun j hj => by
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj),
          ← Function.update_of_ne (Finset.ne_of_mem_erase hj) (0 : ℂ) v]] at h4
      rw [Function.update_self, mul_zero, add_zero] at h5
      rw [h5, Pi.zero_apply] at h4
      rw [coeff_sub, coeff_C_mul, coeff_zero]
      linear_combination (exp := 1) h4
    · exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 (sub_mem (sub_mem
        (mul_mem_degreeLT (hP 1) hp) (mul_mem_degreeLT (hP 0) hq))
          (C_mul_mem_degreeLT _ hg))).trans_le (Nat.cast_le.2 (not_lt.1 hk)))
  have h4 := hpv (Fin.last m)
  rw [← hi, Function.update_self] at h4
  obtain ⟨h5, rfl, rfl⟩ := h _ p q
    (mem_degreeLT.2 (degree_lt_of_coeff_eq_zero (mem_degreeLT.1 hp) h4)) hq h3
  refine hv (funext fun j => j.addCases (fun j => ?_) fun j => ?_)
  · obtain hj | hj := eq_or_ne (Fin.castAdd (m + 1) j) i
    · rw [hj]
      exact neg_eq_zero.1 h5
    · rw [← Function.update_of_ne hj (0 : ℂ) v, ← hpv]
      rfl
  · exact neg_eq_zero.1 (hqv j).symm

section Fibre

variable {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Function.Injective μ)

include hμ

/-- Where the first row is zero, it is changed by a tangent vector of the fibre that does not change
it at the other points where it is zero. -/
theorem exists_tail_eq_mul {y : Slice (m + 1)} (hy : y ∈ fibre (m + 1) μ) {t : ℂ}
    (h0 : ∀ b, (blockPolynomial y 0 b).eval t = 0) :
    ∃ (v : Slice (m + 1)) (F : ℂ[X]), fderiv ℂ (adjointQuotient (m + 1)) y v = 0 ∧
      (∀ b, tail v 0 b = C ((blockPolynomial y 1 b).eval t) * F) ∧
        (∃ b, (tail v 0 b).eval t ≠ 0) ∧
          C ((blockPolynomial y 1 0).eval t) * blockPolynomial y 0 1 -
            C ((blockPolynomial y 1 1).eval t) * blockPolynomial y 0 0 = (X - C t) * F := by
  set b := fun c => (blockPolynomial y 1 c).eval t
  have h1 : ∀ a, ∃ F, C (b 0) * blockPolynomial y a 1 - C (b 1) * blockPolynomial y a 0 =
      (X - C t) * F := fun a => dvd_iff_isRoot.2 <| by
    rw [IsRoot, eval_sub, eval_mul, eval_mul, eval_C, eval_C, sub_eq_zero]
    revert a
    exact Fin.forall_fin_two.2 ⟨by rw [h0, h0, mul_zero, mul_zero], mul_comm _ _⟩
  choose F hF using h1
  have h2 : ∀ a, F a ∈ degreeLT ℂ (m + 1) ∧ (F a).coeff m =
      b 0 * (if a = 1 then 1 else 0) - b 1 * if a = 0 then 1 else 0 := fun a => by
    have h3 : ((X - C t) * F a).natDegree ≤ m + 1 := hF a ▸ (natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans (natDegree_blockPolynomial_le y a 1))
      ((natDegree_C_mul_le _ _).trans (natDegree_blockPolynomial_le y a 0))).trans_eq (max_self _)
    have h4 : (F a).natDegree < m + 1 := by
      obtain h4 | h4 := eq_or_ne (F a) 0
      · rw [h4, natDegree_zero]
        exact m.succ_pos
      · rw [(monic_X_sub_C t).natDegree_mul' h4, natDegree_X_sub_C] at h3
        omega
    refine ⟨mem_degreeLT.2 (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h4)), ?_⟩
    have h5 := congrArg (fun P => P.coeff (m + 1)) (hF a)
    simp only [coeff_X_sub_C_mul, coeff_sub, coeff_C_mul, coeff_blockPolynomial,
      coeff_eq_zero_of_natDegree_lt h4] at h5
    rw [h5, mul_zero, sub_zero]
  obtain ⟨v, hv⟩ := exists_tail_eq (n := m + 1) (T := .of fun a c => C (b c) * F a)
    (fun a c => mem_degreeLT.1 (C_mul_mem_degreeLT _ (h2 a).1)) (by
      rw [Matrix.of_apply, Matrix.of_apply, coeff_C_mul, coeff_C_mul, Nat.add_sub_cancel, (h2 0).2,
        (h2 1).2, if_pos rfl, if_pos rfl, if_neg zero_ne_one, if_neg one_ne_zero]
      ring)
  have hp := mem_fibre_iff.1 hy
  have hc : Function.Injective fun k => μ k - (∑ j, μ j) / (2 * (m + 1 : ℕ)) :=
    fun i j h => hμ (sub_left_injective h)
  obtain ⟨a, c, hac⟩ := exists_eval_ne_zero hp hc t
  obtain rfl : a = 1 := by
    by_contra ha
    exact hac (by rw [show a = 0 by omega, h0])
  refine ⟨v, F 0, funext fun k => ?_, fun c => by rw [hv, Matrix.of_apply], ⟨c, fun h3 => ?_⟩, hF 0⟩
  · have h3 : mixedDet (blockPolynomial y) (tail v) = 0 := by
      simp only [mixedDet, hv, Matrix.of_apply]
      linear_combination (exp := 1) F 0 * hF 1 - F 1 * hF 0
    rw [fderiv_adjointQuotient_apply, h3, coeff_zero, neg_zero, Pi.zero_apply]
  · rw [hv, Matrix.of_apply, eval_mul, eval_C] at h3
    replace h3 := (mul_eq_zero.1 h3).resolve_left hac
    obtain ⟨F', hF'⟩ := dvd_iff_isRoot.2 h3
    obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 (h0 c)
    have h4 : C (b c) * (blockPolynomial y).det =
        (X - C t) * (X - C t) * (P * F 1 - blockPolynomial y 1 c * F') := by
      rw [Matrix.det_fin_two]
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · linear_combination (exp := 1) blockPolynomial y 0 0 * hF 1 - blockPolynomial y 1 0 * hF 0 +
          (X - C t) * F 1 * hP - blockPolynomial y 1 0 * (X - C t) * hF'
      · linear_combination (exp := 1) blockPolynomial y 0 1 * hF 1 - blockPolynomial y 1 1 * hF 0 +
          (X - C t) * F 1 * hP - blockPolynomial y 1 1 * (X - C t) * hF'
    have h5 := ((isUnit_C.2 (isUnit_iff_ne_zero.2 hac)).dvd_mul_left).1 (Dvd.intro _ h4.symm)
    rw [hp] at h5
    exact not_isUnit_X_sub_C t ((separable_prod_X_sub_C_iff.2 hc).squarefree _ h5)

/-- Where the derivative of the resultant along the fibre is zero, the first row is zero at two
points. -/
theorem exists_ne_of_fderiv_eq_zero {y : Slice (m + 1)} (hy : y ∈ fibre (m + 1) μ)
    (h0 : coeffResultant (rowCoeff y) = 0)
    (hd : ∀ v, fderiv ℂ (adjointQuotient (m + 1)) y v = 0 →
      fderiv ℂ coeffResultant (rowCoeff y) (rowCoeff v) = 0) :
    ∃ s t, s ≠ t ∧
      ∀ b, (blockPolynomial y 0 b).eval s = 0 ∧ (blockPolynomial y 0 b).eval t = 0 := by
  obtain ⟨t, P, Q, hP, hm, hQ, h1, h2⟩ := exists_rowPolynomial_eq h0
  have h3 : ∀ s, (blockPolynomial y 0 0).eval s = (s - t) * P.eval s ∧
      (blockPolynomial y 0 1).eval s = (s - t) * Q.eval s := fun s => by
    rw [← rowPolynomial_rowCoeff, ← rowPolynomial_rowCoeff, h1, h2]
    simp
  have h4 : ∀ b, (blockPolynomial y 0 b).eval t = 0 := Fin.forall_fin_two.2
    ⟨by rw [(h3 t).1, sub_self, zero_mul], by rw [(h3 t).2, sub_self, zero_mul]⟩
  obtain ⟨v, F, hv, hvF, ⟨a, ha⟩, hF⟩ := exists_tail_eq_mul hμ hy h4
  set β := fun b => (blockPolynomial y 1 b).eval t
  have hF' : F = C (β 0) * Q - C (β 1) * P := mul_left_cancel₀ (X_sub_C_ne_zero t) (by
    rw [← hF, ← rowPolynomial_rowCoeff, ← rowPolynomial_rowCoeff, h1, h2]
    ring)
  have hFt : F.eval t ≠ 0 := fun h => ha (by rw [hvF, eval_mul, h, mul_zero])
  obtain ⟨s, hs, hs'⟩ : ∃ s, P.eval s = 0 ∧ Q.eval s = 0 := by
    by_contra! h5
    have h6 : IsCoprime P Q := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P Q).2 fun s => by
      by_contra! h
      exact h5 s (by simpa using h.1) (by simpa using h.2)
    have hFm : F ∈ degreeLT ℂ (m + 1) := hF' ▸ sub_mem
      (C_mul_mem_degreeLT _ (degreeLT_mono m.le_succ hQ)) (C_mul_mem_degreeLT _ (mem_degreeLT.2
        ((degree_eq_natDegree hP.ne_zero).trans_lt (Nat.cast_lt.2 (by omega)))))
    refine rowCramer_ne_zero (w := rowCoeff y) (g := F * F) (mul_mem_degreeLT
      (natDegree_le_of_degree_le (mem_degreeLT.1 hFm).le) hFm) (fun c p q hp hq h7 => ?_) ?_
    · have h8 : c = 0 := by
        have h8 := congrArg (eval t) h7
        rw [h1, h2] at h8
        simpa [hFt] using h8
      rw [h8, C_0, zero_mul, h1, h2] at h7
      have h9 : P * q = Q * p := mul_left_cancel₀ (X_sub_C_ne_zero t) (by
        linear_combination (exp := 1) -h7)
      have h10 : p = 0 := by
        by_contra h10
        have h11 := degree_le_of_dvd (h6.dvd_of_dvd_mul_left (Dvd.intro _ h9)) h10
        rw [degree_eq_natDegree hP.ne_zero, hm] at h11
        exact h11.not_gt (mem_degreeLT.1 hp)
      rw [h10, mul_zero] at h9
      exact ⟨h8, h10, (mul_eq_zero.1 h9).resolve_left hP.ne_zero⟩
    · have h7 := hd v hv
      rw [fderiv_coeffResultant hP hm hQ (by rw [h1, h2]; ring), rowTail_rowCoeff, rowTail_rowCoeff,
        hvF, hvF] at h7
      convert h7 using 2
      nth_rw 2 [hF']
      ring
  refine ⟨s, t, fun h => hFt ?_, fun b => ⟨?_, h4 b⟩⟩
  · rw [← h, hF', eval_sub, eval_mul, eval_mul, hs, hs', mul_zero, mul_zero, sub_zero]
  · revert b
    exact Fin.forall_fin_two.2 ⟨by rw [(h3 s).1, hs, mul_zero], by rw [(h3 s).2, hs', mul_zero]⟩

end Fibre

/-- **Double zeros of the resultant.**  Where the resultant of the first row and its derivative
along the fibre are zero, the first row is zero at two roots, and its values there have independent
derivatives. -/
theorem exists_rootValue_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M]
    {ι : M → Slice (m + 1)} (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι)
    {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Function.Injective μ) (hY : range ι = fibre (m + 1) μ) {x : M}
    (h0 : rowResultant (ι x) = 0)
    (hd : derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => rowResultant (ι x)) x = 0) :
    ∃ (k l : Fin (2 * (m + 1))) (a b : Fin 2),
      rootValue μ (ι x) k 0 a = 0 ∧ rootValue μ (ι x) l 0 b = 0 ∧ ∀ c c' : ℂ,
        ∃ v : Fin (2 * (m + 1)) → ℂ,
          valueEntry (centred μ k) 0 a (differentialAt (d := 2 * (m + 1)) ι x v) = c ∧
          valueEntry (centred μ l) 0 b (differentialAt (d := 2 * (m + 1)) ι x v) = c' := by
  have hy : ι x ∈ fibre (m + 1) μ := hY ▸ mem_range_self x
  have hT : ∀ w, fderiv ℂ (adjointQuotient (m + 1)) (ι x) w = 0 →
      ∃ v, differentialAt (d := 2 * (m + 1)) ι x v = w := fun w hw =>
    (mem_tangent_range_iff hι).1 (hY ▸ ((mem_tangent_fibre_iff m.succ_pos hμ hy).2 w).2 hw)
  have hr : (fun y : Slice (m + 1) => rowResultant y) = fun y => coeffResultant (rowCoeff y) :=
    funext fun y => (coeffResultant_rowCoeff y).symm
  have h1 : HasFDerivAt (fun y : Slice (m + 1) => rowResultant y)
      ((fderiv ℂ coeffResultant (rowCoeff (ι x))).comp
        (LinearMap.toContinuousLinearMap rowCoeff)) (ι x) := hr ▸
    (contDiff_coeffResultant.differentiable (by simp) _).hasFDerivAt.comp (ι x)
      (LinearMap.toContinuousLinearMap rowCoeff).hasFDerivAt
  obtain ⟨s, t, hst, h2⟩ := exists_ne_of_fderiv_eq_zero hμ hy
    (by rwa [coeffResultant_rowCoeff]) fun w hw => by
      obtain ⟨v, rfl⟩ := hT w hw
      exact (derivAt_comp hι h1 v).symm.trans (congrArg (fun L => L v) hd)
  have hroot : ∀ {t}, (∀ b, (blockPolynomial (ι x) 0 b).eval t = 0) → ∃ k, centred μ k = t :=
    fun {t} h => by
      have h5 := congrArg (eval t) (mem_fibre_iff.1 hy)
      rw [Matrix.det_fin_two, eval_sub, eval_mul, eval_mul, h, h, zero_mul, zero_mul, sub_zero,
        fibrePolynomial, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h5
      obtain ⟨k, -, hk⟩ := h5
      rw [eval_sub, eval_X, eval_C] at hk
      exact ⟨k, (sub_eq_zero.1 hk).symm⟩
  obtain ⟨k, rfl⟩ := hroot fun b => (h2 b).1
  obtain ⟨l, rfl⟩ := hroot fun b => (h2 b).2
  obtain ⟨v, F, hv, hvF, ⟨a, ha⟩, hF⟩ := exists_tail_eq_mul hμ hy fun b => (h2 b).1
  obtain ⟨v', F', hv', hvF', ⟨b, hb⟩, hF'⟩ := exists_tail_eq_mul hμ hy fun b => (h2 b).2
  have h3 : (tail v 0 b).eval (centred μ l) = 0 := by
    have h3 := congrArg (eval (centred μ l)) hF
    rw [hvF, eval_mul, show F.eval (centred μ l) = 0 by
      simpa [(h2 _).2, sub_ne_zero.2 hst.symm] using h3, mul_zero]
  have h4 : (tail v' 0 a).eval (centred μ k) = 0 := by
    have h4 := congrArg (eval (centred μ k)) hF'
    rw [hvF', eval_mul, show F'.eval (centred μ k) = 0 by
      simpa [(h2 _).1, sub_ne_zero.2 hst] using h4, mul_zero]
  refine ⟨k, l, a, b, (h2 a).1, (h2 b).2, fun c c' => ?_⟩
  obtain ⟨u, hu⟩ := hT (-(c / (tail v 0 a).eval (centred μ k)) • v +
    -(c' / (tail v' 0 b).eval (centred μ l)) • v') (by
      rw [map_add, map_smul, map_smul, hv, hv', smul_zero, smul_zero, add_zero])
  refine ⟨u, ?_, ?_⟩
  · rw [hu, map_add, map_smul, map_smul, valueEntry_apply, valueEntry_apply, h4, neg_zero,
      smul_zero, add_zero, smul_eq_mul, neg_mul_neg, div_mul_cancel₀ _ ha]
  · rw [hu, map_add, map_smul, map_smul, valueEntry_apply, valueEntry_apply, h3, neg_zero,
      smul_zero, zero_add, smul_eq_mul, neg_mul_neg, div_mul_cancel₀ _ hb]

end SymplecticKhovanov
