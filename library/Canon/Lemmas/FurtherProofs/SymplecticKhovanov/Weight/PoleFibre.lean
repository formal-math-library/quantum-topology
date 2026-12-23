/-
The polynomials of matrices near the poles with a given determinant.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleJacobian

/-!
# The part of the target near the poles

The coordinates `f`, `k`, `C₁`, `E₁`, `A₂`, `B₂` near the poles of the second row for which the
determinant is that of a fibre of the slice are a closed complex submanifold of the slice.

## Main definitions

* `SymplecticKhovanov.poleSet n p`: the coordinates with the determinant `p`.
* `SymplecticKhovanov.fibrePolynomial μ`: the determinant of the points of a fibre.

## Main results

* `SymplecticKhovanov.regularZeros_poleSet`: a regular zero set for distinct points.
* `SymplecticKhovanov.exists_mem_poleSet`: the function `f` takes all values on it.
-/

open Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The coordinates near the poles with the determinant `p`. -/
def poleSet (n : ℕ) (p : ℂ[X]) : Set (Slice n) := {z | (poleMatrix z).det = p}

/-- The polynomial `B₂` has degree `n + 1`. -/
theorem poleMatrix_zero_one (z : Slice n) :
    poleMatrix z 0 1 = tail z 0 1 + C (poleSum n z) * X ^ n + -X ^ (n + 1) := rfl

/-- The determinant is monic of degree `2 n`, without a term of degree `2 n - 1`. -/
theorem det_poleMatrix_sub_mem (hn : n ≠ 0) (z : Slice n) :
    (poleMatrix z).det - X ^ (2 * n) ∈ degreeLT ℂ (2 * n - 1) := by
  have hB := mem_degreeLT.2 (degree_tail_lt z 0 1)
  have hA := poleTail_mem (a := 0) (b := 0) hn z (by simp)
  have hC := poleTail_mem (a := 1) (b := 0) hn z (by simp)
  have hE := poleTail_mem (a := 1) (b := 1) hn z (by simp)
  have hS := X_mul_poleTail_sub_mem hn z
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have hd : ∀ {P Q : ℂ[X]} {a b : ℕ}, P.degree ≤ a → Q ∈ degreeLT ℂ b → b + a ≤ 2 * m + 1 →
      P * Q ∈ degreeLT ℂ (2 * m + 1) := fun hP hQ h =>
    degreeLT_mono h (mul_mem_degreeLT (natDegree_le_of_degree_le hP) hQ)
  have hX := degree_X_pow_le (R := ℂ)
  have h : (poleMatrix z).det - X ^ (2 * (m + 1)) =
      poleTail (m + 1) z 0 0 * poleTail (m + 1) z 1 1 -
        (poleTail (m + 1) z 1 0 + X ^ m) * tail z 0 1 -
          X ^ (m + 1) * (C (poleSum (m + 1) z) * poleTail (m + 1) z 1 0) +
            X ^ (m + 1) * (X * poleTail (m + 1) z 1 0 - C (poleSum (m + 1) z) * X ^ m) := by
    have h1 : ∀ a, poleMatrix z a a = poleTail (m + 1) z a a :=
      Fin.forall_fin_two.2 ⟨add_zero _, add_zero _⟩
    have h2 : poleMatrix z 1 0 = poleTail (m + 1) z 1 0 + X ^ m := rfl
    rw [Matrix.det_fin_two, h1, h1, h2, poleMatrix_zero_one]
    ring
  rw [h]
  refine add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_
  · exact hd (mem_degreeLT.1 hA).le hE (by omega)
  · exact hd (degree_add_le_of_degree_le (mem_degreeLT.1 hC).le (hX m)) hB (by omega)
  · exact hd (hX _) (C_mul_mem_degreeLT _ hC) (by omega)
  · exact hd (hX _) hS (by omega)

/-- The coefficients of the determinant. -/
def poleEquation (n : ℕ) (p : ℂ[X]) (z : Slice n) : Fin (2 * n - 1) → ℂ :=
  fun k => ((poleMatrix z).det - p).coeff k

theorem mem_poleSet_iff (hn : n ≠ 0) {p : ℂ[X]} (hp : p - X ^ (2 * n) ∈ degreeLT ℂ (2 * n - 1))
    (z : Slice n) : z ∈ poleSet n p ↔ poleEquation n p z = 0 := by
  have h := sub_mem (det_poleMatrix_sub_mem hn z) hp
  rw [sub_sub_sub_cancel_right] at h
  rw [poleSet, Set.mem_ofPred_eq, ← sub_eq_zero]
  refine ⟨fun h => funext fun k => by rw [poleEquation, h, coeff_zero]; rfl, fun h' => ?_⟩
  ext k
  by_cases hk : k < 2 * n - 1
  · exact congrFun h' ⟨k, hk⟩
  · exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 h).trans_le (Nat.cast_le.2 (not_lt.1 hk)))

theorem contDiff_poleEquation (n : ℕ) (p : ℂ[X]) : ContDiff ℂ ω (poleEquation n p) :=
  contDiff_iff_contDiffAt.2 fun z => contDiffAt_pi.2 fun k => by
    have hP := isHolomorphicAt_poleMatrix z
    have h := (((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))).sub (IsHolomorphicAt.const p) k
    simp only [← Matrix.det_fin_two] at h
    exact h

/-- The derivative of the determinant. -/
theorem fderiv_poleEquation_apply (p : ℂ[X]) (z v : Slice n) (k : Fin (2 * n - 1)) :
    fderiv ℂ (poleEquation n p) z v k = (mixedDet (poleMatrix z) (poleTail n v)).coeff k := by
  have h := hasDerivAt_pi.1 (((contDiff_poleEquation n p).differentiable (by simp)
    z).hasFDerivAt.hasLineDerivAt v) k
  refine h.unique ?_
  have h1 : ∀ t : ℂ, poleEquation n p (z + t • v) k = poleEquation n p z k +
      t * (mixedDet (poleMatrix z) (poleTail n v)).coeff k +
        t ^ 2 * (poleTail n v).det.coeff k := fun t => by
    have h2 : (poleMatrix (z + t • v)).det - p = (poleMatrix z).det - p +
        C t * mixedDet (poleMatrix z) (poleTail n v) + C (t ^ 2) * (poleTail n v).det := by
      simp only [Matrix.det_fin_two, poleMatrix_add_smul, mixedDet, C_pow]
      ring
    rw [poleEquation, h2, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
    rfl
  have h3 := (((hasDerivAt_id (0 : ℂ)).mul_const ((mixedDet (poleMatrix z)
    (poleTail n v)).coeff k)).const_add (poleEquation n p z k)).add
      (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const ((poleTail n v).det.coeff k))
  exact (h3.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall h1)

/-- Every polynomial of low degree is the derivative of the determinant in some direction. -/
theorem exists_mixedDet_poleTail_eq (hn : n ≠ 0) {z : Slice n}
    (hz : ∀ x, ∃ a b, (poleMatrix z a b).eval x ≠ 0) {q : ℂ[X]} (hq : q ∈ degreeLT ℂ (2 * n - 1)) :
    ∃ v : Slice n, mixedDet (poleMatrix z) (poleTail n v) = q := by
  obtain ⟨M, hM⟩ := exists_mixedDet_eq_of_forall_eval_ne_zero hz q
  have hT := mem_degreeLT.2 (degree_tail_lt z 0 1)
  have hA := poleTail_mem (a := 0) (b := 0) hn z (by simp)
  have hC := poleTail_mem (a := 1) (b := 0) hn z (by simp)
  have hE := poleTail_mem (a := 1) (b := 1) hn z (by simp)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have hA' : poleMatrix z 0 0 = poleTail (m + 1) z 0 0 := add_zero _
  have hE' : poleMatrix z 1 1 = poleTail (m + 1) z 1 1 := add_zero _
  have hC' : poleMatrix z 1 0 = X ^ m + poleTail (m + 1) z 1 0 := add_comm _ _
  have hm : (poleMatrix z 1 0).Monic := hC' ▸ monic_X_pow_add (mem_degreeLT.1 hC)
  have hd : (poleMatrix z 1 0).degree = m := by
    rw [hC', degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact mem_degreeLT.1 hC
  have hr : ∀ Q : ℂ[X], Q %ₘ poleMatrix z 1 0 ∈ degreeLT ℂ m := fun Q =>
    mem_degreeLT.2 (hd ▸ degree_modByMonic_lt Q hm)
  have hq' : ∀ Q : ℂ[X], Q %ₘ poleMatrix z 1 0 = Q - poleMatrix z 1 0 * (Q /ₘ poleMatrix z 1 0) :=
    fun Q => eq_sub_of_add_eq (modByMonic_add_div Q (poleMatrix z 1 0))
  set c := (X * (M 1 0 %ₘ poleMatrix z 1 0)).coeff m
  set N := M 0 1 - (poleMatrix z 0 0 * (M 1 1 /ₘ poleMatrix z 1 0) +
    poleMatrix z 1 1 * (M 0 0 /ₘ poleMatrix z 1 0) -
      poleMatrix z 0 1 * (M 1 0 /ₘ poleMatrix z 1 0)) with hN
  have h1 : poleMatrix z 0 0 * (M 1 1 %ₘ poleMatrix z 1 0) +
      poleMatrix z 1 1 * (M 0 0 %ₘ poleMatrix z 1 0) -
        poleMatrix z 0 1 * (M 1 0 %ₘ poleMatrix z 1 0) - poleMatrix z 1 0 * N = q := by
    rw [← hM, mixedDet, hq', hq', hq', hN]
    ring
  have h2 : N - C c * X ^ (m + 1) ∈ degreeLT ℂ (m + 1) := by
    have hl : ∀ {P Q : ℂ[X]} {a b : ℕ}, P.degree ≤ a → Q ∈ degreeLT ℂ b → b + a ≤ m + (m + 1) →
        P * Q ∈ degreeLT ℂ (m + (m + 1)) := fun hP hQ h =>
      degreeLT_mono h (mul_mem_degreeLT (natDegree_le_of_degree_le hP) hQ)
    have h3 : poleMatrix z 1 0 * (N - C c * X ^ (m + 1)) ∈ degreeLT ℂ (m + (m + 1)) := by
      have h4 : poleMatrix z 1 0 * (N - C c * X ^ (m + 1)) =
          poleTail (m + 1) z 0 0 * (M 1 1 %ₘ poleMatrix z 1 0) +
            poleTail (m + 1) z 1 1 * (M 0 0 %ₘ poleMatrix z 1 0) -
              (tail z 0 1 + C (poleSum (m + 1) z) * X ^ (m + 1)) * (M 1 0 %ₘ poleMatrix z 1 0) - q +
                X ^ (m + 1) * (X * (M 1 0 %ₘ poleMatrix z 1 0) - C c * X ^ m) -
                  X ^ (m + 1) * (C c * poleTail (m + 1) z 1 0) := by
        rw [← h1, hA', hE', poleMatrix_zero_one]
        linear_combination (exp := 1) (-C c * X ^ (m + 1)) * hC'
      rw [h4]
      refine sub_mem (add_mem (sub_mem (sub_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
      · exact hl (mem_degreeLT.1 hA).le (hr _) (by omega)
      · exact hl (mem_degreeLT.1 hE).le (hr _) (by omega)
      · exact hl (degree_add_le_of_degree_le (mem_degreeLT.1 hT).le (degree_C_mul_X_pow_le _ _))
          (hr _) (by omega)
      · exact degreeLT_mono (by omega) hq
      · exact hl (degree_X_pow_le _) (sub_mem_degreeLT (mul_mem_degreeLT natDegree_X_le (hr _)) rfl)
          (by omega)
      · exact hl (degree_X_pow_le _) (C_mul_mem_degreeLT _ hC) (by omega)
    rw [mem_degreeLT, degree_mul, hd, Nat.cast_add] at h3
    exact mem_degreeLT.2 ((WithBot.add_lt_add_iff_left (WithBot.coe_ne_bot)).1 h3)
  obtain ⟨v, -, -, -, hv⟩ := exists_poleTail_eq 0 0 (hr (M 0 0)) h2 (hr (M 1 0)) (hr (M 1 1))
  refine ⟨v, ?_⟩
  rw [hv, ← h1, mixedDet]
  change _ + _ - _ * (M 1 0 %ₘ poleMatrix z 1 0) -
    _ * (N - C c * X ^ (m + 1) + C c * X ^ (m + 1)) = _
  rw [sub_add_cancel]
  rfl

/-- The determinant of the matrices of a fibre. -/
def fibrePolynomial (μ : Fin (2 * n) → ℂ) : ℂ[X] :=
  ∏ k, (X - C (μ k - (∑ j, μ j) / (2 * n)))

theorem mem_fibre_iff {μ : Fin (2 * n) → ℂ} {y : Slice n} :
    y ∈ fibre n μ ↔ (blockPolynomial y).det = fibrePolynomial μ := by
  rw [← charpoly_sliceMatrix]
  rfl

theorem sub_X_pow_mem_degreeLT {P : ℂ[X]} {k : ℕ} (hP : P.Monic) (hk : P.natDegree = k) :
    P - X ^ k ∈ degreeLT ℂ k := by
  have hd := degree_eq_natDegree hP.ne_zero
  rw [hk] at hd
  exact mem_degreeLT.2 (hd ▸ degree_sub_lt_left (by rw [hd, degree_X_pow]) hP.ne_zero
    (by rw [hP.leadingCoeff, leadingCoeff_X_pow]))

theorem natDegree_prod_X_sub_C {ι : Type*} (s : Finset ι) (μ : ι → ℂ) :
    (∏ k ∈ s, (X - C (μ k))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

/-- The coordinates with `f ≠ 0` are those of the points of a fibre. -/
theorem poleMap_mem_fibre_iff (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} {z : Slice n}
    (hz : poleFunction n z ≠ 0) :
    poleMap z ∈ fibre n μ ↔ z ∈ poleSet n (fibrePolynomial μ) := by
  rw [mem_fibre_iff, blockPolynomial_poleMap hn, det_poleProduct hz]
  rfl

/-- The points of a fibre with a lower left entry of degree `n - 1` have coordinates. -/
theorem exists_mem_poleSet_eq (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} {y : Slice n} (hy : y ∈ fibre n μ)
    (h : (blockPolynomial y 1 0).coeff (n - 1) ≠ 0) :
    ∃ z ∈ poleSet n (fibrePolynomial μ), poleFunction n z ≠ 0 ∧ poleMap z = y := by
  obtain ⟨z, hz, rfl⟩ := exists_poleMap_eq hn h
  exact ⟨z, (poleMap_mem_fibre_iff hn hz).1 hy, hz, rfl⟩

/-- The polynomial is monic of degree `2 n`, without a term of degree `2 n - 1`. -/
theorem fibrePolynomial_sub_mem (hn : n ≠ 0) (μ : Fin (2 * n) → ℂ) :
    fibrePolynomial μ - X ^ (2 * n) ∈ degreeLT ℂ (2 * n - 1) := by
  have h1 := sub_X_pow_mem_degreeLT (P := fibrePolynomial μ)
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) (natDegree_prod_X_sub_C _ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine mem_degreeLT.2 (degree_lt_of_coeff_eq_zero
    (by rw [Nat.sub_add_cancel (by omega)]; exact mem_degreeLT.1 h1) ?_)
  have h := prod_X_sub_C_coeff_card_pred (R := ℂ) Finset.univ
    (fun k => μ k - (∑ j, μ j) / (2 * n)) (by simp; omega)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [coeff_sub, fibrePolynomial, h, coeff_X_pow, if_neg (by omega), sub_zero,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_two, mul_div_cancel₀, sub_self, neg_zero]
  simpa using hn

/-- The function `f` takes all values on the set. -/
theorem exists_mem_poleSet (hn : n ≠ 0) (μ : Fin (2 * n) → ℂ) (f : ℂ) :
    ∃ z ∈ poleSet n (fibrePolynomial μ), poleFunction n z = f := by
  have hp := fibrePolynomial_sub_mem hn μ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * (m + 1))))) (n := m) (by simp; omega)
  have hs' : sᶜ.card = m + 2 := by
    rw [Finset.card_compl, hs, Fintype.card_fin]
    omega
  set ν := fun k => μ k - (∑ j, μ j) / (2 * (m + 1 : ℕ))
  have hA := sub_X_pow_mem_degreeLT (P := ∏ k ∈ s, (X - C (ν k)))
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) ((natDegree_prod_X_sub_C _ _).trans hs)
  have hB := sub_X_pow_mem_degreeLT (P := ∏ k ∈ sᶜ, (X - C (ν k)))
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) ((natDegree_prod_X_sub_C _ _).trans hs')
  have hAB : fibrePolynomial μ = (∏ k ∈ s, (X - C (ν k))) * ∏ k ∈ sᶜ, (X - C (ν k)) :=
    (Finset.prod_mul_prod_compl _ _).symm
  set A := ∏ k ∈ s, (X - C (ν k))
  set B := ∏ k ∈ sᶜ, (X - C (ν k))
  have hU : X ^ (m + 2) - B ∈ degreeLT ℂ (m + 2) := neg_sub B _ ▸ neg_mem hB
  have hc : (X ^ (m + 2) - B).coeff (m + 1) = (X * (A - X ^ m)).coeff m := by
    have h1 : fibrePolynomial μ - X ^ (2 * (m + 1)) = X ^ (m + 1) * (X * (A - X ^ m)) -
        X ^ m * (X ^ (m + 2) - B) - (X ^ (m + 2) - B) * (A - X ^ m) := by
      rw [hAB]
      ring
    have h2 := mul_mem_degreeLT (natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
      coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hU).trans_le (Nat.cast_le.2 hk))) hA
    have h3 := coeff_eq_zero_of_degree_lt (mem_degreeLT.1 (h1 ▸ hp))
    have h4 := coeff_eq_zero_of_degree_lt (mem_degreeLT.1 h2)
    rw [show 2 * (m + 1) - 1 = m + (m + 1) by omega, coeff_sub, h4, sub_zero, coeff_sub,
      coeff_X_pow_mul, add_comm m (m + 1), coeff_X_pow_mul] at h3
    exact (sub_eq_zero.1 h3).symm
  obtain ⟨z, hz, -, -, hz'⟩ := exists_poleTail_eq f 0 (zero_mem _) (sub_mem_degreeLT hU hc) hA
    (zero_mem _)
  refine ⟨z, ?_, hz⟩
  rw [poleSet, Set.mem_ofPred_eq, poleMatrix, hz', hAB, Matrix.det_fin_two]
  set c := C ((X * (A - X ^ m)).coeff m)
  change (0 + 0) * (0 + 0) - (X ^ (m + 2) - B - c * X ^ (m + 1) + c * X ^ (m + 1) + -X ^ (m + 2)) *
    (A - X ^ m + X ^ m) = A * B
  ring

/-- The set is a regular zero set over distinct points. -/
theorem regularZeros_poleSet (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ) :
    SeidelSmith.RegularZeros (poleSet n (fibrePolynomial μ))
      (poleEquation n (fibrePolynomial μ)) where
  mem_iff := mem_poleSet_iff hn (fibrePolynomial_sub_mem hn μ)
  contDiff := contDiff_poleEquation n _
  surjective_fderiv z hz w := by
    obtain ⟨v, hv⟩ := exists_mixedDet_poleTail_eq hn
      (exists_eval_ne_zero hz fun i j h => hμ (sub_left_injective h))
      ((degreeLTEquiv ℂ (2 * n - 1)).symm w).2
    refine ⟨v, funext fun k => ?_⟩
    rw [fderiv_poleEquation_apply, hv]
    exact congrFun ((degreeLTEquiv ℂ _).apply_symm_apply w) k

open EmbeddedKahler in
/-- The coordinates near the poles are a closed Kähler submanifold. -/
theorem exists_isKahlerEmbedding_poleSet (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin (2 * n) → ℂ) N)
      (_ : IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω N) (_ : IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N)
      (κ : N → Slice n), IsKahlerEmbedding (d := 2 * n) κ ∧
        Set.range κ = poleSet n (fibrePolynomial μ) := by
  have h := regularZeros_poleSet hn hμ
  have hE := SeidelSmith.finrank_slice_eq_add n
  exact ⟨poleSet n (fibrePolynomial μ), inferInstance, h.chartedSpace hE, h.isManifold_complex hE,
    h.isManifold hE, Subtype.val, h.isKahlerEmbedding hE, Subtype.range_val⟩

end SymplecticKhovanov
