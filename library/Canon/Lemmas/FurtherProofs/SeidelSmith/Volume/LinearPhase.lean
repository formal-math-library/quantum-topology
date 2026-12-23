import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NearCore
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.ChartValues

/-!
# The linear chart and volume forms

The derivatives of the linear chart in the direction of the matrices and the factor between the
volume forms on the double locus.
-/

open Matrix Module Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {k : ℕ} {e d κ t : ℂ} {Q : Slice (k + 1)}

theorem differentiable_linearChart (e d κ t : ℂ) :
    Differentiable ℂ (linearChart (n := k + 1) e d κ t) :=
  (contDiff_linearChart.comp (contDiff_prodMk_right (e, d, κ, t))).differentiable (by simp)

/-- The values at `e` of the derivatives in the matrix. -/
theorem value_tail_linearChart (M : Matrix (Fin 2) (Fin 2) ℂ) :
    value e (tail (fderiv ℂ (linearChart e d κ t) (Q, 0) (0, M))) = value e (shifted e Q) * M := by
  have h1 := value_tail_fderiv (e := e) (Ψ := linearChart e d κ t)
    (F := fun z => linearModel e (d + e) κ t (shifted e z.1) z.2) (z := (Q, 0)) (w := (0, M))
    (fun z => isMonicOfDegree_linearModel (isMonicOfDegree_shifted z.1)) (fun z => rfl)
    (differentiable_linearChart e d κ t _) (K := -(value e (shifted e Q) * M)) ?_
  · rw [h1, neg_neg]
  let A := value e (reduced κ (d + e) (shifted e Q)) *
    (t • (M * (1 - kernelProjection κ (d + e) (shifted e Q)))) * M
  have h2 : ∀ s : ℂ, value e (linearModel e (d + e) κ t (shifted e (Q + s • 0)) (0 + s • M)) =
      s • -(value e (shifted e Q) * M) - s ^ 2 • A := fun s => by
    have h3 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ[X], value e (A + B) = value e A + value e B :=
      map_add _
    have h4 : value e ((X - C e) • 1 - C.mapMatrix (s • M)) = -(s • M) := by
      ext i j
      simp [value]
    rw [smul_zero, add_zero, zero_add, linearModel, value_mul, h3, value_mul, value_mapMatrix_C, h4]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, mul_neg, add_mul, Matrix.mul_assoc]
    module
  refine (((hasDerivAt_id' (0 : ℂ)).smul_const _).sub ((hasDerivAt_pow 2 (0 : ℂ)).smul_const A)
    |>.congr_deriv ?_).congr_of_eventuallyEq (.of_forall h2)
  simp

/-- The factor on the double locus. -/
theorem linearChart_core (h0 : (shifted e Q).det.eval e ≠ 0) :
    LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ
        (fderiv ℂ (linearChart e d κ t) (Q, 0)).toLinearMap ∘ₗ .inr ℂ _ _) /
      (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ e ∘
        ![toFn (2 * (k + 1) - 1 + 2) (shifted e Q).det, fderiv ℂ (adjointQuotient (k + 2))
          (linearChart e d κ t (Q, 0)) (fderiv ℂ (linearChart e d κ t) (Q, 0) (0, 1))]) =
      (-1 / 2 : ℝ) := by
  have h1 : LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ
      (fderiv ℂ (linearChart e d κ t) (Q, 0)).toLinearMap ∘ₗ .inr ℂ _ _) =
        (shifted e Q).det.eval e ^ 2 := by
    rw [← det_value, ← det_mulLeft]
    exact congrArg _ (LinearMap.ext fun M => value_tail_linearChart M)
  have h2 : (mixedDet (shifted e Q) (tail (fderiv ℂ (linearChart e d κ t) (Q, 0) (0, 1)))).eval e =
      2 * (shifted e Q).det.eval e := by
    have h3 : ∀ a b, (tail (fderiv ℂ (linearChart e d κ t) (Q, 0) (0, 1)) a b).eval e =
        (shifted e Q a b).eval e := fun a b => by
      have h3 := congrFun (congrFun (value_tail_linearChart (e := e) (d := d) (κ := κ) (t := t)
        (Q := Q) 1) a) b
      rwa [mul_one] at h3
    simp only [mixedDet, eval_sub, eval_add, eval_mul, h3, Matrix.det_fin_two]
    ring
  have h3 : (shifted e Q).det.natDegree ≤ 2 * (k + 1) := by
    have h3 := (isMonicOfDegree_shifted (e := e) Q).natDegree_le
    rw [Matrix.det_fin_two, two_mul]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
      (add_le_add (h3 _ _) (h3 _ _))) (natDegree_mul_le.trans (add_le_add (h3 _ _) (h3 _ _))))
  rw [h1, det_doubleRemainder (blockPolynomial_linearChart_zero (by omega) Q), h2,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)]
  push_cast
  field_simp

section Fibre

variable {c : Fin (2 * (k + 1)) → ℂ} (hc : Function.Injective c) (hQ : Q ∈ fibre (k + 1) c)
  (k₀ : Fin (2 * (k + 1))) {N : Matrix (Fin 2) (Fin 2) ℂ}
include hc hQ

/-- The determinants of the polynomials in the linear chart. -/
theorem det_blockPolynomial_linearChart (hN : N.trace = 0) :
    (blockPolynomial (linearChart (place c) (c k₀) (rootWeight c k₀) t (Q, N))).det =
      (shifted (place c) Q).det * ((X - C (place c)) ^ 2 + C N.det) := by
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (-N.det) two_pos
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (2 * (k + 1 + 1)) → ℂ, ∏ k, (X - C (c' k)) =
      (X ^ 2 - C (η ^ 2)) * ∏ k, (X - C (c k)) := by
    have h1 : (∏ k, (X - C (c k))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    refine SeidelSmith.exists_prod_X_sub_C_eq ((monic_X_pow_sub_C _ two_ne_zero).mul h1) ?_
    rw [(monic_X_pow_sub_C _ two_ne_zero).natDegree_mul h1, natDegree_X_pow_sub_C]
    simp
    ring
  rw [(linearChart_mem_fibre (by omega) hc hQ hN (by rw [hη, neg_neg]) hc').1,
    det_linearModel (det_shifted_eq_mul (by omega) hQ k₀) (rootWeight_mul_eval hc) hN]

/-- The change of the roots in the direction of the matrix. -/
theorem fderiv_adjointQuotient_linearChart (hN : N.trace = 0) (hNN : N * N = 1) (η : ℝ) :
    fderiv ℂ (adjointQuotient (k + 2))
      (linearChart (place c) (c k₀) (rootWeight c k₀) t (Q, η • N))
        (fderiv ℂ (linearChart (place c) (c k₀) (rootWeight c k₀) t) (Q, η • N) (0, N)) =
      ((-2 * η : ℝ) : ℂ) • toFn (2 * (k + 1) - 1 + 2) (shifted (place c) Q).det := by
  have h1 : N.det = -1 := by
    have h2 := congrFun (congrFun hNN 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h2
    rw [Matrix.trace_fin_two] at hN
    rw [Matrix.det_fin_two]
    linear_combination N 0 0 * hN - h2
  rw [← map_smul]
  refine fderiv_adjointQuotient_of_det (differentiable_linearChart _ _ _ _ _)
    (p := (shifted (place c) Q).det * ((X - C (place c)) ^ 2 - C ((η : ℂ) ^ 2)))
    (p'' := -(shifted (place c) Q).det) fun s => ?_
  have h2 : ((Q, η • N) : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) + s • (0, N) =
      (Q, (η + s : ℂ) • N) := by
    refine Prod.ext (by simp) ?_
    change η • N + s • N = _
    rw [add_smul, Complex.coe_smul]
  rw [h2, det_blockPolynomial_linearChart hc hQ k₀ (by rw [Matrix.trace_smul, hN, smul_zero]),
    Matrix.det_smul, h1, Fintype.card_fin, smul_eq_C_mul]
  push_cast
  simp only [C_mul, C_pow, C_add, C_neg, C_1, C_ofNat]
  ring

end Fibre

end FurtherProofs.SeidelSmith
