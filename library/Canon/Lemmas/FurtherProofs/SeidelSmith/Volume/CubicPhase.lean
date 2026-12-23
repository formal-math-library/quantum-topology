import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.LinearPhase

/-!
# The cubic chart and volume forms

The derivatives of the cubic chart in the direction of the matrices and the factor between the
volume forms on the double locus.
-/

open Matrix Module Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n k : ℕ} {e d κ : ℂ} {m M : Matrix (Fin 2) (Fin 2) ℂ}

/-- The cubic model depends on the matrix by an affine map. -/
theorem cubicModel_add_smul (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) (s : ℂ) :
    cubicModel e d κ Q (m + s • M) = cubicModel e d κ Q m +
      s • (cubicModel e d κ Q M - cubicModel e d κ Q 0) := by
  have h : ∀ p : ℂ[X], C s * p = s • p := fun p => (smul_eq_C_mul s).symm
  have h' : ∀ p : ℂ[X], (X - C d) * (s • p) = s • ((X - C d) * p) := fun p => mul_smul_comm s _ p
  have h1 : (C.mapMatrix (s • M) : Matrix (Fin 2) (Fin 2) ℂ[X]) = s • C.mapMatrix M := by
    ext1 i j
    exact C_mul.trans (h _)
  simp only [cubicModel, map_add, map_zero, h1, mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, C_mul, h, h', add_smul, smul_assoc, mul_zero,
    zero_smul, sub_zero, add_zero]
  module

/-- The derivative of the cubic chart in the matrix. -/
theorem fderiv_cubicChart (Q : Slice n) (m M : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℂ (cubicChart e d κ) (Q, m) (0, M) =
      cubicChart e d κ (Q, M) - cubicChart e d κ (Q, 0) := by
  have h0 : ∀ m, cubicChart e d κ (Q, m) =
      -sliceVector n e (cubicModel e (d + e) κ (shifted e Q) m) := fun m => (neg_neg _).symm
  have h1 : ∀ s : ℂ, cubicChart e d κ (Q, m + s • M) = cubicChart e d κ (Q, m) +
      s • (cubicChart e d κ (Q, M) - cubicChart e d κ (Q, 0)) := fun s => by
    simp only [h0, cubicModel_add_smul, map_add, map_smul, map_sub]
    module
  have h2 : HasDerivAt (fun s : ℂ => (Q, m + s • M)) ((0 : Slice n), M) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const M).const_add m
    rw [one_smul] at h
    exact (hasDerivAt_const (0 : ℂ) Q).prodMk h
  have h3 : HasFDerivAt (cubicChart e d κ) (fderiv ℂ (cubicChart e d κ) (Q, m))
      (Q, m + (0 : ℂ) • M) := by
    rw [zero_smul, add_zero]
    exact ((SeidelSmith.contDiff_cubicChart_apply e d κ).differentiable (by simp) _).hasFDerivAt
  have h5 : HasDerivAt (fun s : ℂ => cubicChart e d κ (Q, m + s • M))
      (cubicChart e d κ (Q, M) - cubicChart e d κ (Q, 0)) 0 := by
    rw [funext h1]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
      (cubicChart e d κ (Q, M) - cubicChart e d κ (Q, 0))).const_add (cubicChart e d κ (Q, m))
  have h6 := h3.comp_hasDerivAt (0 : ℂ) h2
  exact h6.unique h5

/-- The derivative of the determinant of the cubic model. -/
theorem mixedDet_cubicModel {Q : Matrix (Fin 2) (Fin 2) ℂ[X]} {R : ℂ[X]}
    (hQ : Q.det = (X - C d) * R) (hκ : κ * R.eval d = 1) :
    mixedDet (cubicModel e d κ Q m) (cubicModel e d κ Q M - cubicModel e d κ Q 0) =
      R * (C (kernelProjection κ d Q * M).trace * (X - C e) +
        C (m.trace * M.trace - (m * M).trace) - C (2 * ((1 - kernelProjection κ d Q) * m).trace *
          ((1 - kernelProjection κ d Q) * M).trace) * (X - C d)) := by
  have h0 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ[X], (A + B).det - (A - B).det = 2 * mixedDet A B :=
    fun A B => by
      simp only [mixedDet, Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply]
      ring
  have h1 := cubicModel_add_smul (e := e) (d := d) (κ := κ) (m := m) (M := M) Q 1
  have h2 := cubicModel_add_smul (e := e) (d := d) (κ := κ) (m := m) (M := M) Q (-1)
  rw [one_smul, one_smul] at h1
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h2
  have h3 : (m + M).det - (m - M).det = 2 * (m.trace * M.trace - (m * M).trace) := by
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.sub_apply]
    ring
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ[X])) ?_
  rw [← h0, ← h1, ← h2, det_cubicModel hQ hκ, det_cubicModel hQ hκ]
  have h4 := congrArg (C : ℂ →+* ℂ[X]) h3
  simp only [mul_add, mul_sub, Matrix.trace_add, Matrix.trace_sub, C_add, C_sub, C_mul,
    show (C 2 : ℂ[X]) = 2 from rfl] at h4 ⊢
  linear_combination R * h4

section Fibre

variable {c : Fin (2 * (k + 1)) → ℂ} (hc : Function.Injective c) {Q : Slice (k + 1)}
  (hQ : Q ∈ fibre (k + 1) c) {k₀ : Fin (2 * (k + 1))} {P : Matrix (Fin 2) (Fin 2) ℂ}
  (hP : P = kernelProjection (rootWeight c k₀) (c k₀ + place c) (shifted (place c) Q))
include hc hQ

/-- The derivative of the cubic chart in the matrix, as a polynomial. -/
theorem tail_fderiv_cubicChart (m M : Matrix (Fin 2) (Fin 2) ℂ) :
    tail (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, m) (0, M)) =
      -(cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (shifted (place c) Q) M -
        cubicModel (place c) (c k₀ + place c) (rootWeight c k₀) (shifted (place c) Q) 0) := by
  rw [fderiv_cubicChart, map_sub, ← SeidelSmith.blockPolynomial_cubicChart (by omega) hc hQ,
    ← SeidelSmith.blockPolynomial_cubicChart (by omega) hc hQ, blockPolynomial, blockPolynomial]
  abel

include hP

/-- The change of the roots in the direction of a matrix. -/
theorem fderiv_adjointQuotient_cubicChart :
    fderiv ℂ (adjointQuotient (k + 2)) (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, m))
      (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, m) (0, M)) =
    toFn (2 * (k + 2) - 1) ((∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c))) *
      (C (P * M).trace * (X - C (place c)) + C (m.trace * M.trace - (m * M).trace) -
        C (2 * ((1 - P) * m).trace * ((1 - P) * M).trace) * (X - C (c k₀ + place c)))) := by
  subst hP
  rw [fderiv_adjointQuotient_eq_toFn, tail_fderiv_cubicChart hc hQ,
    SeidelSmith.blockPolynomial_cubicChart (by omega) hc hQ, ← mixedDet_cubicModel
      (det_shifted_eq_mul (by omega) hQ k₀) (rootWeight_mul_eval hc)]
  refine congrArg _ ?_
  simp only [mixedDet, Matrix.neg_apply]
  ring

/-- The direction in which only one root moves. -/
theorem fderiv_adjointQuotient_cubicChart_pole (a b : ℂ) :
    fderiv ℂ (adjointQuotient (k + 2))
      (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, a • (1 - P) + b • P))
        (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, a • (1 - P) + b • P)
          (0, 1 - P + (2 * a) • P)) =
      (2 * a * c k₀ + b + 2 * a ^ 2) • toFn (2 * (k + 1) - 1 + 2)
        (∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c))) := by
  have h1 : P.trace = 1 := hP ▸ trace_kernelProjection (det_shifted_eq_mul (by omega) hQ k₀)
    (rootWeight_mul_eval hc)
  have h2 : P * P = P := hP ▸ kernelProjection_mul_self (det_shifted_eq_mul (by omega) hQ k₀)
    (rootWeight_mul_eval hc)
  rw [fderiv_adjointQuotient_cubicChart hc hQ hP, ← map_smul]
  refine congrArg (toFn (2 * (k + 2) - 1)) ?_
  generalize ∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c)) = R
  have h3 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp
  simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    h2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, h1, h3, smul_eq_mul, sub_self,
    smul_zero, smul_eq_C_mul, Matrix.trace_zero, C_add, C_sub, C_mul, C_pow, C_0, map_ofNat]
  ring

/-- The factor on the double locus. -/
theorem cubicChart_core (h0 : ∀ j ≠ k₀, c j ≠ 0) :
    LinearMap.det ((leval (place c)).mapMatrix ∘ₗ tail ∘ₗ
        (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, 0)).toLinearMap ∘ₗ
          .inr ℂ _ _) /
      (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ (place c) ∘
        ![toFn (2 * (k + 1) - 1 + 2) (∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c))),
          fderiv ℂ (adjointQuotient (k + 2))
            (cubicChart (place c) (c k₀) (rootWeight c k₀) (Q, 0))
              (fderiv ℂ (cubicChart (place c) (c k₀) (rootWeight c k₀)) (Q, 0) (0, P))]) =
      (1 : ℝ) := by
  have hd := det_shifted_eq_mul (by omega) hQ k₀
  have hκ := rootWeight_mul_eval (k₀ := k₀) hc
  have h1 : P.trace = 1 := hP ▸ trace_kernelProjection hd hκ
  have h2 : P * P = P := hP ▸ kernelProjection_mul_self hd hκ
  set R := ∏ j ∈ Finset.univ.erase k₀, (X - C (c j + place c)) with hR
  set e := place c with he
  set F := shifted e Q * C.mapMatrix (1 - P) + reduced (rootWeight c k₀) (c k₀ + e) (shifted e Q)
    with hF
  -- the values at `e`
  have h3 : ∀ M, value e (tail (fderiv ℂ (cubicChart e (c k₀) (rootWeight c k₀)) (Q, 0) (0, M))) =
      -value e F * (M + (c k₀ * ((1 - P) * M).trace) • P) := fun M => by
    have h4 : ∀ M, value e ((X - C e) • (1 - C.mapMatrix P) + ((X - C (c k₀ + e)) * (X - C e -
        C ((1 - P) * M).trace)) • C.mapMatrix P + C.mapMatrix M) =
          M + (c k₀ * ((1 - P) * M).trace) • P := fun M => by
      ext i j
      simp [value]
      ring
    have h5 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ[X], value e (-(A - B)) = value e B - value e A :=
      fun A B => (congrArg (value e) (neg_sub A B)).trans (map_sub _ B A)
    rw [tail_fderiv_cubicChart hc hQ, h5, cubicModel_eq_mul hd hκ, cubicModel_eq_mul hd hκ, ← hP,
      ← hF, value_mul, value_mul, h4, h4]
    simp
  have h4 : (value e F).det = R.eval e := by
    rw [det_value, hF, hP, det_factor hd hκ]
  have h5 : LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ
      (fderiv ℂ (cubicChart e (c k₀) (rootWeight c k₀)) (Q, 0)).toLinearMap ∘ₗ .inr ℂ _ _) =
        R.eval e ^ 2 := by
    let N : End ℂ (Matrix (Fin 2) (Fin 2) ℂ) := ((c k₀) • (Matrix.traceLinearMap (Fin 2) ℂ ℂ ∘ₗ
      LinearMap.mulLeft ℂ (1 - P))).smulRight P
    have h6 : IsNilpotent N := ⟨2, LinearMap.ext fun M => by
      simp [N, pow_two, sub_mul, h2]⟩
    have h7 : (leval e).mapMatrix ∘ₗ tail ∘ₗ
        (fderiv ℂ (cubicChart e (c k₀) (rootWeight c k₀)) (Q, 0)).toLinearMap ∘ₗ .inr ℂ _ _ =
          LinearMap.mulLeft ℂ (-value e F) ∘ₗ (1 + N) := LinearMap.ext fun M => h3 M
    rw [h7, LinearMap.det_comp, det_mulLeft, det_one_add_of_isNilpotent h6, mul_one, Matrix.det_neg,
      h4]
    simp
  have h6 : R.eval e ≠ 0 := by
    rw [hR, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun j hj => by simpa using h0 j (Finset.ne_of_mem_erase hj)
  have h7 : cubicModel e (c k₀ + e) (rootWeight c k₀) (shifted e Q) 0 = (X - C e) • shifted e Q :=
    by simp [cubicModel]
  have hy : blockPolynomial (cubicChart e (c k₀) (rootWeight c k₀) (Q, 0)) =
      (X - C e) • shifted e Q := by
    rw [SeidelSmith.blockPolynomial_cubicChart (by omega) hc hQ, ← h7]
  have h8 : mixedDet (shifted e Q) (tail (fderiv ℂ (cubicChart e (c k₀) (rootWeight c k₀)) (Q, 0)
      (0, P))) = -R := by
    have h8 := mixedDet_cubicModel (e := e) (m := 0) (M := P) hd hκ
    rw [← hP, h2, h1] at h8
    rw [tail_fderiv_cubicChart hc hQ]
    refine mul_left_cancel₀ (X_sub_C_ne_zero e) (Eq.trans ?_ ((congrArg Neg.neg h8).trans ?_))
    · rw [h7]
      simp only [mixedDet, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      ring
    · simp
      ring
  have h9 : R.natDegree = 2 * (k + 1) - 1 := by
    rw [hR, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]
    simp
  rw [h5, det_doubleRemainder hy, h8, ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega), eval_neg]
  push_cast
  field_simp

end Fibre

end FurtherProofs.SeidelSmith
