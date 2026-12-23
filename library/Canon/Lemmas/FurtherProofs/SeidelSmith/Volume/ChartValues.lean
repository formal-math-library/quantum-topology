import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.NearCore

/-!
# Derivatives of coordinates near a double locus

The derivatives on the double locus of maps that are given by polynomials of matrices, and those of
the determinants.
-/

open Matrix Module Polynomial SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {k : ℕ} {e : ℂ} {Ψ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice (k + 2)}

/-- Coordinates that agree with the products on the double locus have the same derivatives along
it. -/
theorem fderiv_core {Q : Slice (k + 1)} (hΨ : DifferentiableAt ℂ Ψ (Q, 0))
    (h0 : ∀ Q, Ψ (Q, 0) = linearChart e 0 0 0 (Q, 0)) (v : Slice (k + 1)) :
    fderiv ℂ Ψ (Q, 0) (v, 0) = linearDivision (k + 1) e 0 (v, 0) := by
  have hs : Differentiable ℂ (linearChart (n := k + 1) e 0 0 0) :=
    (contDiff_linearChart.comp (contDiff_prodMk_right (e, 0, 0, 0))).differentiable (by simp)
  have hcomp : ∀ {f : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice (k + 2)},
      DifferentiableAt ℂ f (Q, 0) →
        HasFDerivAt (fun Q => f (Q, 0)) ((fderiv ℂ f (Q, 0)).comp (.inl ℂ _ _)) Q := fun hf =>
    hf.hasFDerivAt.comp Q (hasFDerivAt_prodMk_left Q (0 : Matrix (Fin 2) (Fin 2) ℂ))
  have h1 := hcomp hΨ
  have h2 := hcomp (hs (Q, 0))
  rw [funext h0] at h1
  have h3 := congrArg (fun L : Slice (k + 1) →L[ℂ] Slice (k + 2) => L v) (h1.unique h2)
  have h4 := fderiv_linearChart_zero (e := e) (m := 0) (Q := Q) v (Matrix.trace_zero _ _)
  rw [productMap_apply, map_zero, add_zero] at h4
  exact h3.trans h4

/-- The values at `e` of the derivatives of a map given by monic polynomials. -/
theorem value_tail_fderiv
    {F : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hF : ∀ z, IsMonicOfDegree (k + 2) (F z)) (hΨF : ∀ z, Ψ z = slicePoint (k + 1) e (F z))
    {z w : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ} (hΨ : DifferentiableAt ℂ Ψ z)
    {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : HasDerivAt (fun s : ℂ => value e (F (z + s • w))) K 0) :
    value e (tail (fderiv ℂ Ψ z w)) = -K := by
  let L : Slice (k + 2) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := (leval e).mapMatrix ∘ₗ tail
  have h1 : HasDerivAt (fun s : ℂ => L (Ψ (z + s • w))) (L (fderiv ℂ Ψ z w)) 0 :=
    (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hΨ.hasFDerivAt.hasLineDerivAt w)
  have h2 : ∀ y, L y =
      value e (Matrix.scalar (Fin 2) (X ^ (k + 2))) - value e (blockPolynomial y) := fun y => by
      have h3 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ[X], value e (A - B) = value e A - value e B :=
        map_sub _
      rw [← h3, blockPolynomial, sub_sub_cancel]
      rfl
  rw [show (fun s : ℂ => L (Ψ (z + s • w))) = fun s =>
    value e (Matrix.scalar (Fin 2) (X ^ (k + 2))) - value e (F (z + s • w)) from funext fun s => by
      rw [h2, hΨF, value_blockPolynomial_slicePoint (by omega) (hF _)]] at h1
  exact h1.unique (hK.const_sub _)

/-- The derivative of the adjoint quotient from that of the determinants. -/
theorem fderiv_adjointQuotient_of_det {z w : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : DifferentiableAt ℂ Ψ z) {p p' p'' : ℂ[X]}
    (h : ∀ s : ℂ, (blockPolynomial (Ψ (z + s • w))).det = p + C s * p' + C (s ^ 2) * p'') :
    fderiv ℂ (adjointQuotient (k + 2)) (Ψ z) (fderiv ℂ Ψ z w) = toFn (2 * (k + 2) - 1) p' := by
  have h1 := hΨ.hasFDerivAt.hasLineDerivAt w
  have h2 : HasFDerivAt (adjointQuotient (k + 2)) _ (Ψ (z + (0 : ℂ) • w)) :=
    ((contDiff_adjointQuotient (k + 2)).differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [zero_smul, add_zero] at h3
  funext i
  have h4 := hasDerivAt_pi.1 h3 i
  have h5 : ∀ s : ℂ, adjointQuotient (k + 2) (Ψ (z + s • w)) i =
      p.coeff i + s * p'.coeff i + s ^ 2 * p''.coeff i := fun s => by
    rw [adjointQuotient_apply, h, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
  simp only [Function.comp_def, h5] at h4
  refine h4.unique (((((hasDerivAt_id' (0 : ℂ)).mul_const (p'.coeff i)).const_add (p.coeff i)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).mul_const (p''.coeff i))).congr_deriv ?_)
  simp [toFn]

/-- The remainders modulo `(x - e) ^ 2` on the double locus. -/
theorem det_doubleRemainder {y : Slice (k + 2)} {P : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hy : blockPolynomial y = (X - C e) • P) (g : Fin (2 * (k + 1) - 1 + 2) → ℂ)
    (v : Slice (k + 2)) :
    (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ e ∘
      ![g, fderiv ℂ (adjointQuotient (k + 2)) y v]) =
        -((ofFn (2 * (k + 1) - 1 + 2) g).eval e * (mixedDet P (tail v)).eval e) := by
  have h1 : ofFn (2 * (k + 1) - 1 + 2) (fderiv ℂ (adjointQuotient (k + 2)) y v) =
      -((X - C e) * mixedDet P (tail v)) := by
    refine (ofFn_fderiv_adjointQuotient (by omega) y v).trans (congrArg Neg.neg ?_)
    rw [hy, mixedDet, mixedDet]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Basis.det_apply, Matrix.det_fin_two]
  change (eval e _ - e * eval e (derivative _)) * eval e (derivative (ofFn (2 * (k + 1) - 1 + 2)
    (fderiv ℂ (adjointQuotient (k + 2)) y v))) - (eval e (ofFn (2 * (k + 1) - 1 + 2)
      (fderiv ℂ (adjointQuotient (k + 2)) y v)) - e * eval e (derivative (ofFn (2 * (k + 1) - 1 + 2)
        (fderiv ℂ (adjointQuotient (k + 2)) y v)))) * eval e (derivative _) = _
  rw [h1]
  simp
  ring

end FurtherProofs.SeidelSmith
