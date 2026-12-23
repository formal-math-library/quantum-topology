import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Hermitian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Product

/-!
# Squared phases of products

The squared phase of the product of a Lagrangian plane of a fibre with a plane of Hermitian matrices
is that of the first, multiplied by a constant and by that of the radius.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open scoped ComplexConjugate ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n k : ℕ} {e t : ℂ} {N m : Matrix (Fin 2) (Fin 2) ℂ} {Q : Slice (k + 1)}

/-- The chart for products. -/
theorem linearChart_eq_slicePoint (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : linearChart e 0 0 0 z =
    slicePoint n e (shifted e z.1 * ((X - C e) • 1 - C.mapMatrix z.2)) := by
  rw [linearChart, linearModel, zero_smul, map_zero, mul_zero, add_zero]

/-- The polynomials of the products. -/
theorem blockPolynomial_linearChart (hm : m.trace = 0) :
    blockPolynomial (linearChart e 0 0 0 (Q, m)) =
      shifted e Q * ((X - C e) • 1 - C.mapMatrix m) := by
  have hQ := isMonicOfDegree_shifted (e := e) Q
  have hP : IsMonicOfDegree (k + 1 + 1) (shifted e Q * ((X - C e) • 1 - C.mapMatrix m)) := by
    have h := isMonicOfDegree_linearModel (e := e) (d := 0) (κ := 0) (t := 0) (N := m) hQ
    rwa [linearModel, zero_smul, map_zero, mul_zero, add_zero] at h
  have h1 : ((X - C e) • shifted e Q).trace.coeff (k + 1) = 0 := by
    have h2 := blockPolynomial_slicePoint (e := e) (hQ.smul (e := e))
    rw [blockPolynomial_slicePoint_smul (by omega), eq_comm, sub_eq_self] at h2
    have h3 := congrFun (congrFun h2 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
      mul_eq_zero, C_eq_zero] at h3
    simpa using h3.resolve_right (pow_ne_zero _ (X_sub_C_ne_zero e))
  have h2 : (shifted e Q * C.mapMatrix m).trace.coeff (k + 1) = 0 := by
    rw [Matrix.trace_fin_two] at hm
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, coeff_mul_C, hQ.coeff_eq, hm]
  rw [linearChart_eq_slicePoint, blockPolynomial_slicePoint hP, mul_sub, Matrix.mul_smul, mul_one,
    Matrix.trace_sub, coeff_sub, h1, h2]
  simp

/-- The derivative of the chart is the map in which the volume form is a product. -/
theorem fderiv_linearChart_zero (v : Slice (k + 1)) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.trace = 0) :
    fderiv ℂ (linearChart e 0 0 0) (Q, m) (v, M) = productMap e m Q (v, M) := by
  have hs : Differentiable ℂ (linearChart (n := k + 1) e 0 0 0) :=
    (contDiff_linearChart.comp (contDiff_prodMk_right (e, 0, 0, 0))).differentiable (by simp)
  let A := shiftedTail (e / (k + 1 : ℕ)) v * C.mapMatrix M
  have h1 : productMap e m Q (v, M) = sliceVector (k + 1) e (shiftedTail (e / (k + 1 : ℕ)) v *
      ((X - C e) • 1 - C.mapMatrix m) + shifted e Q * C.mapMatrix M) := by
    have h2 : productMap e m Q (v, M) = sliceVector (k + 1) e (shiftedTail (e / (k + 1 : ℕ)) v *
        ((X - C e) • 1 - C.mapMatrix m) + C.mapMatrix 0) + sliceVector (k + 1) e
          (shifted e Q * C.mapMatrix M - (C (M.trace / 2) * (X - C e) ^ k) •
            ((X - C e) • 1 - C.mapMatrix m)) := rfl
    rw [h2, hM, zero_div, C_0, zero_mul, zero_smul, sub_zero, map_zero, add_zero, ← map_add]
  have h2 : ∀ s : ℂ, linearChart e 0 0 0 ((Q, m) + s • (v, M)) = linearChart e 0 0 0 (Q, m) +
      s • productMap e m Q (v, M) - s ^ 2 • sliceVector (k + 1) e A := fun s => by
    have h3 : ∀ F, slicePoint (k + 1) e F = -sliceVector (k + 1) e F := fun F => (neg_neg _).symm
    have h4 : shifted e (Q + s • v) = shifted e Q - s • shiftedTail (e / (k + 1 : ℕ)) v := by
      ext1 a b
      rw [shifted_add_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_C_mul]
      rfl
    have h5 : C.mapMatrix (m + s • M) = C.mapMatrix m + s • C.mapMatrix M := by
      rw [map_add]
      refine congrArg (_ + ·) (Matrix.ext fun a b => ?_)
      exact C_mul.trans (smul_eq_C_mul s).symm
    rw [linearChart_eq_slicePoint, linearChart_eq_slicePoint, h1, h3, h3]
    change -sliceVector (k + 1) e (shifted e (Q + s • v) * (_ - C.mapMatrix (m + s • M))) = _
    rw [h4, h5, ← map_smul (sliceVector (k + 1) e), ← map_smul (sliceVector (k + 1) e),
      ← map_neg (sliceVector (k + 1) e), ← map_neg (sliceVector (k + 1) e),
      ← map_add (sliceVector (k + 1) e), ← map_sub (sliceVector (k + 1) e)]
    refine congrArg _ ?_
    simp only [A, sub_mul, mul_sub, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have h3 := (hs (Q, m)).hasFDerivAt.hasLineDerivAt (v, M)
  have h4 := (((hasDerivAt_id' (0 : ℂ)).smul_const (productMap e m Q (v, M))).const_add
    (linearChart e 0 0 0 (Q, m))).sub ((hasDerivAt_pow 2 (0 : ℂ)).smul_const
      (sliceVector (k + 1) e A))
  refine h3.unique (h4.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall h2))
  simp

/-- The regular points among the products. -/
theorem surjective_fderiv_product (hN : N.trace = 0) (h : N * N = 1) (ht : t ≠ 0)
    {y : Slice (k + 2)}
    (hy : blockPolynomial y = shifted e Q * ((X - C e) • 1 - C.mapMatrix (t • N)))
    (h0 : (shifted e Q).det.eval (e + t) ≠ 0 ∧ (shifted e Q).det.eval (e - t) ≠ 0)
    (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) Q)) :
    Function.Surjective (fderiv ℂ (adjointQuotient (k + 2)) y) := by
  refine (surjective_fderiv_adjointQuotient_iff (by omega) y).2 fun z => ?_
  by_contra! h1
  have h2 : value z (shifted e Q) * value z ((X - C e) • 1 - C.mapMatrix (t • N)) = 0 := by
    rw [← value_mul, ← hy]
    exact Matrix.ext h1
  have h3 : value z ((X - C e) • 1 - C.mapMatrix (t • N)) = (z - e) • 1 - t • N := by
    ext i j
    by_cases h : i = j <;> simp [value, h]
  by_cases hz : z = e + t ∨ z = e - t
  · have h4 : IsUnit (value z (shifted e Q)).det := by
      rw [det_value]
      rcases hz with rfl | rfl
      exacts [h0.1.isUnit, h0.2.isUnit]
    have h5 : (z - e) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - t • N = 0 := by
      rw [← h3, ← Matrix.nonsing_inv_mul_cancel_left _ (value z _) h4, h2, Matrix.mul_zero]
    have h6 := congrArg Matrix.trace h5
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hN, Matrix.trace_one] at h6
    rcases hz with rfl | rfl <;> simp [ht] at h6
  · rw [not_or] at hz
    have h4 : IsUnit (value z ((X - C e) • 1 - C.mapMatrix (t • N))).det := by
      rw [det_value, det_divisor hN h, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C]
      exact (mul_ne_zero (sub_ne_zero.2 hz.1) (sub_ne_zero.2 hz.2)).isUnit
    have h5 : value z (shifted e Q) = 0 := by
      rw [← Matrix.mul_nonsing_inv_cancel_right _ (value z (shifted e Q)) h4, h2, Matrix.zero_mul]
    obtain ⟨a, b, hab⟩ := (surjective_fderiv_adjointQuotient_iff (by omega) Q).1 hQ
      (z + e / (k + 1 : ℕ))
    refine hab ?_
    have h6 := congrFun (congrFun h5 a) b
    change (taylor _ (blockPolynomial Q a b)).eval z = 0 at h6
    rwa [taylor_eval] at h6

/-- The phase of a space with a frame on which the form does not vanish. -/
theorem exists_phase_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {T : Submodule ℝ E}
    (hT : finrank ℝ T = d) {v : Fin d → E} (hv : ∀ i, v i ∈ T) (h0 : η v ≠ 0) :
    ∃ z : Circle, HasSquaredPhase η T z ∧ (z : ℂ) = η v ^ 2 / (‖η v‖ : ℂ) ^ 2 := by
  have h1 : LinearIndependent ℝ v := by
    by_contra h
    exact h0 (η.map_linearDependent v fun h' => h (h'.restrict_scalars' ℝ))
  obtain ⟨z, hz, hz'⟩ := exists_phase h1 h0
  have h2 : Submodule.span ℝ (Set.range v) = T := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hv)) ?_
    rw [finrank_span_eq_card h1, hT, Fintype.card_fin]
  exact ⟨z, h2 ▸ hz, hz'⟩

theorem sliceDet_ne_zero {Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)}
    (h : Function.Bijective Φ) : sliceDet Φ ≠ 0 := by
  have h1 := (Basis.isUnit_det (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2)))
    ((((finBasisOfFinrankEq ℂ (Slice (k + 1)) (finrank_slice (k + 1))).prod matrixBasis).map
      (.ofBijective Φ h)).reindex (sortIndex (2 * (k + 1)) (2 * (k + 1) - 1)).symm)).ne_zero
  rwa [Basis.coe_reindex] at h1

theorem quadraticDet_ne_zero (N : ℕ) : quadraticDet N ≠ 0 :=
  (Basis.isUnit_det _ (((Pi.basisFun ℂ (Fin N)).prod (Pi.basisFun ℂ (Fin 2))).map (.ofBijective _
    (bijective_quadraticDivision (N := N) (monic_X_pow 2) (natDegree_X_pow 2) 0).1))).ne_zero

/-- The constant in the volume form of a product. -/
def productConstant (k : ℕ) : ℂ :=
  sliceDet (linearDivision (k + 1) 0 0) / (2 * quadraticDet (2 * (k + 1) - 1))

theorem productConstant_ne_zero (k : ℕ) : productConstant k ≠ 0 := by
  refine div_ne_zero (sliceDet_ne_zero (bijective_linearDivision (by omega)
    (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))) 0 0).1)
      (mul_ne_zero two_ne_zero (quadraticDet_ne_zero _))

/-- The squared phase of the constant for the slice of index `n`. -/
def productPhase : ℕ → Circle
  | 0 => 1
  | k + 1 => .ofConjDivSelf _ ((map_ne_zero (starRingEnd ℂ)).2 (productConstant_ne_zero k))

theorem coe_productPhase (k : ℕ) : (productPhase (k + 1) : ℂ) =
    productConstant k ^ 2 / (‖productConstant k‖ : ℂ) ^ 2 := by
  have h := productConstant_ne_zero k
  have h1 : conj (productConstant k) ≠ 0 := (_root_.map_ne_zero _).2 h
  change conj (conj (productConstant k)) / conj (productConstant k) = _
  rw [Complex.conj_conj, ← Complex.mul_conj']
  field_simp

/-- **The squared phase of a product.** -/
theorem hasSquaredPhase_of_product (hN : N.IsHermitian) (hN0 : N.trace = 0) (hN1 : N * N = 1)
    {ρ : ℝ} (hρ : ρ ≠ 0) {w : Circle} (ht : t = ρ * w)
    (h0 : (shifted e Q).det.eval (e + t) ≠ 0 ∧ (shifted e Q).det.eval (e - t) ≠ 0)
    (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) Q)) {A : Set (Slice (k + 1))}
    (hA : ∀ v ∈ tangent A Q, fderiv ℂ (adjointQuotient (k + 1)) Q v = 0) {u : Circle}
    (hu : HasSquaredPhase (fibreVolume (k + 1) Q) (tangent A Q) u) {S : Set (Slice (k + 2))}
    {y : Slice (k + 2)} (hy : y = linearChart e 0 0 0 (Q, t • N))
    (hS : finrank ℝ (tangent S y) = 2 * (k + 2))
    (hS1 : ∀ v ∈ tangent A Q, fderiv ℂ (linearChart e 0 0 0) (Q, t • N) (v, 0) ∈ tangent S y)
    (hS2 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian → M.trace = 0 → (N * M).trace = 0 →
      fderiv ℂ (linearChart e 0 0 0) (Q, t • N) (0, t • M) ∈ tangent S y) :
    HasSquaredPhase (fibreVolume (k + 2) y) (tangent S y) (productPhase (k + 1) * u * w ^ 2) := by
  obtain ⟨b, hb, hub⟩ := hu
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • (1 + N) = (1 / 2 : ℂ) • (1 - N) := by
    module
  obtain ⟨m, hm, r, hr, hmr⟩ := exists_selfAdjoint_frame (h := 1) (P := (1 / 2 : ℂ) • (1 + N))
    Matrix.isHermitian_one (by simp) (by
      rw [one_mul, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hN.eq,
        Matrix.conjTranspose_one]
      simp) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hN1]
      simp only [mul_one, one_mul]
      module) (by
      rw [Matrix.trace_smul, Matrix.trace_add, hN0, Matrix.trace_one]
      simp)
  have hm' : ∀ i, (m i).IsHermitian ∧ (m i).trace = 0 ∧ (N * m i).trace = 0 := fun i => by
    obtain ⟨h1, h2, h3⟩ := hm i
    rw [Matrix.smul_mul, Matrix.trace_smul, add_mul, one_mul, Matrix.trace_add, h2, zero_add] at h3
    exact ⟨by rwa [one_mul] at h1, h2, (smul_eq_zero.1 h3).resolve_left (by norm_num)⟩
  have ht0 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ) w.coe_ne_zero
  have hy' := blockPolynomial_linearChart (e := e) (Q := Q) (m := t • N) (by
    rw [Matrix.trace_smul, hN0, smul_zero])
  rw [← hy] at hy'
  have h1 := fibreVolume_productMap hN0 hN1 ht0 hy' h0
    (surjective_fderiv_product hN0 hN1 ht0 hy' h0 hQ) hQ (v := fun i => b i) (m := fun i => t • m i)
    (fun i => hA _ (b i).2) fun i => ⟨by rw [Matrix.trace_smul, (hm' i).2.1, smul_zero], by
      rw [Matrix.mul_smul, Matrix.trace_smul, (hm' i).2.2, smul_zero]⟩
  have h2 : matrixBasis.det (Sum.elim (fun i => t • m i)
      ![(1 / 2 : ℂ) • (1 + N), (1 / 2 : ℂ) • (1 - N)]) = t ^ 2 * r := by
    have h3 := matrixBasis.det.map_smul_univ (Sum.elim (fun _ => t) fun _ => 1)
      (Sum.elim m ![(1 / 2 : ℂ) • (1 + N), 1 - (1 / 2 : ℂ) • (1 + N)])
    rw [hmr, Fintype.prod_sum_type] at h3
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_pow, mul_one, smul_eq_mul] at h3
    rw [← h3, ← hP]
    refine congrArg _ (funext fun i => ?_)
    rcases i with i | i <;> simp
  rw [h2] at h1
  let v : Fin (2 * (k + 2)) → Slice (k + 2) := Fin.append (n := 2)
    (fun i => productMap e (t • N) Q (b i, 0)) fun i => productMap e (t • N) Q (0, t • m i)
  have h3 : fibreVolume (k + 2) y v =
      productConstant k * t * r * fibreVolume (k + 1) Q fun i => b i := by
    have h4 := quadraticDet_ne_zero (2 * (k + 1) - 1)
    refine mul_left_cancel₀ (mul_ne_zero h4 (mul_ne_zero two_ne_zero ht0)) (h1.trans ?_)
    rw [productConstant]
    field_simp
  have h4 : fibreVolume (k + 2) y v ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (productConstant_ne_zero k) ht0)
      (Complex.ofReal_ne_zero.2 hr)) hb
  have h5 : ∀ i, v i ∈ tangent S y := fun i => by
    refine Fin.addCases (m := 2 * (k + 1)) (n := 2) (fun i => ?_) (fun i => ?_) i
    · rw [show v (Fin.castAdd 2 i) = _ from Fin.append_left _ _ i,
        ← fderiv_linearChart_zero _ (Matrix.trace_zero _ _)]
      exact hS1 _ (b i).2
    · rw [show v (Fin.natAdd (2 * (k + 1)) i) = _ from Fin.append_right _ _ i,
        ← fderiv_linearChart_zero]
      · exact hS2 _ (hm' i).1 (hm' i).2.1 (hm' i).2.2
      · rw [Matrix.trace_smul, (hm' i).2.1, smul_zero]
  obtain ⟨z, hz, hz'⟩ := exists_phase_of_mem hS h5 h4
  suffices h6 : productPhase (k + 1) * u * w ^ 2 = z by rwa [h6]
  refine Circle.ext ?_
  have h7 : (‖(t * r : ℂ)‖ : ℂ) ^ 2 = (ρ * r : ℂ) ^ 2 := by
    rw [ht, norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      ← Complex.ofReal_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    push_cast
    ring
  rw [hz', h3, Circle.coe_mul, Circle.coe_mul, Circle.coe_pow, coe_productPhase, hub,
    mul_assoc (productConstant k), norm_mul, norm_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    mul_pow _ (‖fibreVolume (k + 1) Q _‖ : ℂ), mul_pow (‖productConstant k‖ : ℂ), h7, ht]
  have h8 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  have h9 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have h10 : (‖productConstant k‖ : ℂ) ≠ 0 := by simpa using productConstant_ne_zero k
  have h11 : (‖fibreVolume (k + 1) Q fun i => b i‖ : ℂ) ≠ 0 := by simpa using hb
  field_simp

end FurtherProofs.SeidelSmith
