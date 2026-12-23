import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.ChartFibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.RootLift

/-!
# The double locus as the core of the coordinates

Where the polynomial of a point of a fibre with a double root `e` vanishes at `e`, the point is that
of a point of the smaller slice in both charts.

## Main definitions

* `FurtherProofs.SeidelSmith.placeValue`

## Main results

* `FurtherProofs.SeidelSmith.exists_linearChart_eq`
* `FurtherProofs.SeidelSmith.exists_linearChart_eq_of_norm_le`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- The value of the polynomial of a point at `e`. -/
def placeValue (e : ℂ) (y : Slice n) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun a => (blockPolynomial y a.1 a.2).eval e

theorem contDiff_placeValue : ContDiff ℂ ω fun q : ℂ × Slice n => placeValue q.1 q.2 :=
  contDiff_euclidean.2 fun a => (isSmoothFamily_blockPolynomial contDiff_snd a.1 a.2).eval
    contDiff_fst

/-- The values have linear growth. -/
theorem exists_norm_placeValue_le (n : ℕ) (r : ℝ) : ∃ A, ∀ e : ℂ, ‖e‖ ≤ r → ∀ y : Slice n,
    ‖placeValue e y‖ ≤ A * (1 + ‖y‖) := by
  refine ⟨4 * ∑ i ∈ Finset.range (n + 1), r ^ i, fun e he y => ?_⟩
  have h1 : placeValue e y = ∑ p, PiLp.single 2 p (placeValue e y p) := by
    ext q
    simp
  have h2 : ∀ p, ‖placeValue e y p‖ ≤ (∑ i ∈ Finset.range (n + 1), r ^ i) * (1 + ‖y‖) := fun p => by
    change ‖(blockPolynomial y p.1 p.2).eval e‖ ≤ _
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_blockPolynomial_le y p.1 p.2)),
      Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he i) (norm_coeff_blockPolynomial_le y _ _ i)
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans he) i)
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
    (PiLp.norm_single _ _ _ _).trans_le (h2 p)).trans_eq ?_)
  simp
  ring

/-- The polynomial determines the point. -/
theorem blockPolynomial_injective : Function.Injective (blockPolynomial (n := n)) :=
  fun y z h => Subtype.ext (PiLp.ext fun p => by
    rw [← coeff_tail y p.2.1 p.2.2 p.1, ← coeff_tail z p.2.1 p.2.2 p.1, sub_right_injective h])

variable {c : Fin (2 * n) → ℂ} {c' : Fin (2 * (n + 1)) → ℂ}

/-- **The points of the double locus** in the charts. -/
theorem exists_linearChart_eq (hn : 1 ≤ n) {y : Slice (n + 1)} (hy : y ∈ fibre (n + 1) c')
    (hc' : ∏ k, (X - C (c' k)) = X ^ 2 * ∏ k, (X - C (c k))) (h : placeValue (place c) y = 0) :
    ∃ Q ∈ fibre n c, ∀ d κ t, linearChart (place c) d κ t (Q, 0) = y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdet : (blockPolynomial y).det =
      (X - C (place c)) ^ 2 * ∏ k, (X - C (c k + place c)) := by
    have hs : ∑ k, c' k = ∑ k, c k := by
      have h0 : (X : ℂ[X]).nextCoeff = 0 := by simpa using nextCoeff_X_sub_C (0 : ℂ)
      have h1 := congrArg nextCoeff hc'
      rw [(monic_X_pow 2).nextCoeff_mul (monic_prod_X_sub_C _ _), prod_X_sub_C_nextCoeff,
        prod_X_sub_C_nextCoeff, monic_X.nextCoeff_pow, h0, smul_zero, zero_add] at h1
      exact neg_injective h1
    have he : place c = -((∑ k, c' k) / (2 * ((k + 1 + 1 : ℕ) : ℂ))) := by
      rw [hs, place]
      push_cast
      ring
    have h2 : ∀ μ : ℂ, taylorAlgHom (-place c) (X - C μ) = X - C (μ + place c) := fun μ => by
      change taylor _ (X - C μ) = _
      simp only [map_sub, taylor_X, taylor_C, map_neg, map_add]
      ring
    have h3 : taylorAlgHom (-place c) X = X - C (place c) :=
      (taylor_X _).trans (by rw [map_neg, sub_eq_add_neg])
    have h4 := congrArg (taylorAlgHom (-place c)) hc'
    rw [map_mul, map_pow, map_prod, map_prod, h3] at h4
    simp only [h2] at h4
    rw [← charpoly_sliceMatrix, hy, ← h4]
    simp only [he, sub_eq_add_neg]
  obtain ⟨F, hF, hyF⟩ := (isMonicOfDegree_blockPolynomial y).exists_eq_mul (d := place c)
    fun a b => congrArg (fun v => v.ofLp (a, b)) h
  have hdetF : F.det = ∏ k, (X - C (c k + place c)) := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (place c))) (Eq.trans ?_ hdet)
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hyF, hyF, hyF, hyF]
    ring
  let P : Matrix (Fin 2) (Fin 2) ℂ[X] := F.map (taylor (-(place c / (k + 1 : ℕ))))
  have hP : IsMonicOfDegree (k + 1) P :=
    ⟨fun a b => (natDegree_taylor _ _).trans_le (hF.natDegree_le a b), fun a b =>
      (coeff_taylor_of_natDegree_le (hF.natDegree_le a b)).trans (hF.coeff_eq a b)⟩
  have hk : (k : ℂ) + 1 ≠ 0 := k.cast_add_one_ne_zero
  obtain ⟨h1, h2⟩ := slicePoint_mem_fibre (e := place c + place c / (k + 1 : ℕ)) hP (c := c) (by
    rw [sum_eq_of_place]
    push_cast
    field_simp) (by
    change ((taylorAlgHom _).mapMatrix F).det = _
    rw [← AlgHom.map_det, hdetF, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change taylor _ (X - C _) = _
    simp only [map_sub, taylor_X, taylor_C, map_neg, map_add]
    ring)
  refine ⟨_, h2, fun d κ t => blockPolynomial_injective ?_⟩
  rw [blockPolynomial_linearChart_zero hn]
  ext1 a b
  rw [Matrix.smul_apply, smul_eq_mul, hyF, shifted, h1]
  change (X - C _) * taylor _ (taylor _ (F a b)) = _
  rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- Bounded points of the double loci are those of bounded points. -/
theorem exists_norm_le_of_linearChart (hn : 1 ≤ n) (r R : ℝ) : ∃ M : ℝ, ∀ e : ℂ, ‖e‖ ≤ r →
    ∀ (Q : Slice n) (d κ t : ℂ), ‖linearChart e d κ t (Q, 0)‖ ≤ R → ‖Q‖ ≤ M := by
  have hg : ∀ a b, IsSmoothFamily fun q : ℂ × Slice (n + 1) =>
      taylor (-q.1 / n) (blockPolynomial q.2 a b /ₘ (X - C q.1)) := fun a b =>
    ((isSmoothFamily_blockPolynomial contDiff_snd a b).divByMonic contDiff_fst).taylor
      (contDiff_fst.neg.div_const _)
  have hc : Continuous fun (q : ℂ × Slice (n + 1)) (i : Fin 2 × Fin 2 × Fin n) =>
      (taylor (-q.1 / n) (blockPolynomial q.2 i.1 i.2.1 /ₘ (X - C q.1))).coeff i.2.2 :=
    continuous_pi fun i => ((hg i.1 i.2.1).contDiff i.2.2).continuous
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) r).prod
    (isCompact_closedBall (0 : Slice (n + 1)) R)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨n * 4 * M, fun e he Q d κ t hQ => norm_le_of_coeff_tail fun a b i => ?_⟩
  have h1 := hM (e, linearChart e d κ t (Q, 0))
    ⟨mem_closedBall_zero_iff.2 he, mem_closedBall_zero_iff.2 hQ⟩
  rcases lt_or_ge i n with hi | hi
  · have h2 : (blockPolynomial Q a b) = taylor (-e / n)
        (blockPolynomial (linearChart e d κ t (Q, 0)) a b /ₘ (X - C e)) := by
      rw [blockPolynomial_linearChart_zero hn, Matrix.smul_apply, smul_eq_mul,
        mul_divByMonic_cancel_left _ (monic_X_sub_C e), shifted, Matrix.map_apply, taylor_taylor,
        neg_div, neg_add_cancel, taylor_zero]
    have h3 : (tail Q a b).coeff i = -(blockPolynomial Q a b).coeff i := by
      rw [blockPolynomial, Matrix.sub_apply, coeff_sub, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp [coeff_X_pow, hi.ne]
    rw [h3, norm_neg, h2]
    exact (norm_le_pi_norm _ (a, b, (⟨i, hi⟩ : Fin n))).trans h1
  · rw [coeff_eq_zero_of_degree_lt ((degree_tail_lt _ a b).trans_le (Nat.cast_le.2 hi)), norm_zero]
    exact (norm_nonneg _).trans h1

/-- The points of the double locus determine those of the smaller slice. -/
theorem injective_linearChart_zero (hn : 1 ≤ n) (e d κ t : ℂ) :
    Function.Injective fun Q : Slice n => linearChart e d κ t (Q, 0) := fun Q Q' h => by
  have h1 := congrArg blockPolynomial h
  simp only [blockPolynomial_linearChart_zero hn] at h1
  refine blockPolynomial_injective (Matrix.ext fun a b => taylor_injective (e / n) ?_)
  exact mul_left_cancel₀ (X_sub_C_ne_zero e) (congrFun (congrFun h1 a) b)

section Family

variable {P : Type*} [TopologicalSpace P] {S : Set P} {c : P → Fin (2 * n) → ℂ}

/-- The bounded points of the fibres of a family. -/
theorem isCompact_fibre (hn : 1 ≤ n) (hS : IsCompact S) (hc : Continuous c) (M : ℝ) :
    IsCompact {x : P × Slice n | x.1 ∈ S ∧ x.2 ∈ fibre n (c x.1) ∧ ‖x.2‖ ≤ M} := by
  have h : IsClosed {x : P × Slice n | fibreEquation n (c x.1, x.2) = 0} :=
    isClosed_eq ((contDiff_fibreEquation n).continuous.comp
      (f := fun x : P × Slice n => (c x.1, x.2)) (by fun_prop)) continuous_const
  convert (hS.prod (isCompact_closedBall (0 : Slice n) M)).inter_right h using 1
  ext x
  simp [mem_fibre_iff_fibreEquation hn, and_assoc, and_comm]

/-- **The double loci of a family** are given by bounded points of the smaller fibres where they are
bounded. -/
theorem exists_linearChart_eq_of_norm_le (hn : 1 ≤ n) (hS : IsCompact S) (hc : Continuous c)
    {c' : P → Fin (2 * (n + 1)) → ℂ}
    (hc' : ∀ p ∈ S, ∏ k, (X - C (c' p k)) = X ^ 2 * ∏ k, (X - C (c p k))) (R : ℝ) :
    ∃ M : ℝ, ∀ p ∈ S, ∀ y ∈ fibre (n + 1) (c' p), placeValue (place (c p)) y = 0 → ‖y‖ ≤ R →
      ∃ Q ∈ fibre n (c p), ‖Q‖ ≤ M ∧ ∀ d κ t, linearChart (place (c p)) d κ t (Q, 0) = y := by
  have h1 : Continuous fun p => place (c p) := by
    unfold place
    fun_prop
  obtain ⟨r, hr⟩ := hS.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨M, hM⟩ := exists_norm_le_of_linearChart hn r R
  refine ⟨M, fun p hp y hy hv hR => ?_⟩
  obtain ⟨Q, hQ, hQy⟩ := exists_linearChart_eq hn hy (hc' p hp) hv
  exact ⟨Q, hQ, hM _ (hr p hp) Q 0 0 0 (by rwa [hQy]), hQy⟩

end Family

end FurtherProofs.SeidelSmith
