/-
Hitchin's tensor is bounded by the Kähler metric.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.TensorBound

/-!
# Hitchin's tensor and the Kähler metric

The tensor of a variation of the complex structure of the moduli space is bounded by the Kähler
metric, with one bound for all classes.

## Main results

* `FurtherNotions.HitchinOperator.exists_norm_hitchinTensorValue_le`
-/

open Complex FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate Real

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- **Hitchin's tensor is bounded by the Kähler metric**, with one bound for all classes. -/
theorem exists_norm_hitchinTensorValue_le {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    (C : TeichmullerCoordinates g N) (y : EuclideanSpace ℝ (Fin N)) :
    ∃ B : ℝ, ∀ (i : Fin N) (m : irreducibleModuli g n d)
      (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      ‖hitchinTensorValue (Q.curvatureForm m)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
        (coordVariation Q C y i m) X‖ ≤ B * |Q.curvatureForm m X
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)| := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift y
  have hpc := isProperCocompact_markingHom hg hh
  have hof := markingHom_of hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, ∀ z ∈ tsupport χ, ‖coordVelocity C y i χ z‖ ≤ M := by
    choose M hM using fun i => hχ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      ((contDiffOn_coordVelocity (i := i) hg hχ).continuousOn.mono hχ.tsupport_subset)
    exact ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i z hz => (hM i z hz).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ampleMultiple n d := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two
  refine ⟨M, fun i m X => ?_⟩
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨T, hT⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  obtain ⟨f, hf, hfv, hfJ, -⟩ := IsTangentForm.exists_holomorphic hT hg hh
    (Q.complexStructureData _ hh _).2
  set J : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    (Q.complexStructureData (C.lift y) hh ρ.toModuli).1
  let w : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := curvatureMap Q ρ.toModuli X
  let lam : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
    (2⁻¹ : ℂ) • (ofRealCLM ∘L w - I • (ofRealCLM ∘L w ∘L J))
  have hlam : ∀ v, lam v = 2⁻¹ * (w v - I * w (J v)) := fun v => rfl
  -- the form in terms of the holomorphic forms
  have hw : ∀ v, w v = 2 * A / π * (formInner χ (f X) (f v)).im := fun v => by
    have h1 : w v = 2 * π * Q.form ρ.toModuli X v := rfl
    rw [h1, form_eq_formInner hh hχ (hf X) (hf v) (hfv X) (hfv v), ← hA]
    field_simp
  have hJ : ∀ v, formInner χ (f X) (f (J v)) = I * formInner χ (f X) (f v) := fun v => by
    rw [← formInner_smul]
    exact hχ.formInner_congr fun z hz => hfJ v z hz
  have hwJ : ∀ v, w (J v) = 2 * A / π * (formInner χ (f X) (f v)).re := fun v => by
    rw [hw, hJ]
    simp
  set c : ℂ := (A / π : ℝ) * I
  have hc : ∀ e, formInner χ (fun z => c • f X z) e = conj c * formInner χ (f X) e := fun e => by
    rw [← conj_formInner, formInner_smul, map_mul, conj_formInner]
  have hlam' : ∀ v e, IsTangentForm (C.lift y) ρ v e →
      lam v = formInner χ (fun z => c • f X z) e := fun v e he => by
    rw [hc, IsTangentForm.formInner_eq hof hpc hχ (hf X) he (hfv v), hlam, hw, hwJ]
    apply Complex.ext <;> simp [c] <;> ring
  have h1 := variationPairing_eq (Q := Q) (i := i) hχ (IsAdjointDifferential.const_smul (hf X) c)
    (IsAdjointDifferential.const_smul (hf X) c) hlam' hlam'
  have h2 := variationPairing_self (Q := Q) (C := C) (y := y) (i := i) (m := ρ.toModuli)
    (lam := lam) (X := X) fun v => (hlam v).trans (inv_mul_eq_div _ _)
  have h3 : ‖∫ z, χ z • (coordVelocity C y i χ z * conj ((c • f X z) * (c • f X z)).trace)‖ ≤
      M * (A / π) ^ 2 * ∫ z, χ z * ‖toVec (f X z)‖ ^ 2 := by
    have hfc : ContinuousOn (fun z => ‖toVec (f X z)‖ ^ 2) upperHalfPlaneSet :=
      ((toVecCLM n).continuous.comp_continuousOn
        (differentiableOn_of_isAdjointDifferential (hf X)).continuousOn).norm.pow 2
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hχ.integrable_mul hfc).const_mul _)
      (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport χ
    · have e := norm_inner_le_norm (𝕜 := ℂ) (toVec (star (f X z))) (toVec (f X z))
      rw [inner_toVec, star_star, norm_toVec_star] at e
      have e2 : ‖c‖ = A / π := by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      rw [smul_mul_smul_comm, Matrix.trace_smul, norm_smul, norm_mul, RCLike.norm_conj, norm_smul,
        norm_mul, e2, Real.norm_of_nonneg (hχ.nonneg z)]
      have e3 := mul_le_mul (hM i z hz) (mul_le_mul_of_nonneg_left e (sq_nonneg (A / π)))
        (by positivity) hM0
      nlinarith [hχ.nonneg z]
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  have h4 : |Q.curvatureForm ρ.toModuli X (Q.complexStructure (C.lift y) hh ρ.toModuli X)| =
      2 * A / π * ∫ z, χ z * ‖toVec (f X z)‖ ^ 2 := by
    have e : w (J X) = _ := hwJ X
    rw [formInner_self, ofReal_re] at e
    exact (congrArg abs e).trans (abs_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun z => mul_nonneg (hχ.nonneg z) (sq_nonneg _))))
  -- the tensor is the pairing of the covector with itself
  have h5 : ‖hitchinTensorValue (Q.curvatureForm ρ.toModuli)
      (Q.complexStructure (C.lift y) hh ρ.toModuli) (coordVariation Q C y i ρ.toModuli) X‖ =
        2 * (π / A) * ‖∫ z, χ z • (coordVelocity C y i χ z *
          conj ((c • f X z) * (c • f X z)).trace)‖ := by
    have e := congrArg norm (h2.symm.trans h1)
    rw [norm_div, norm_mul, ← ofReal_natCast, ← hA, ← ofReal_div, norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_ofNat] at e
    linarith
  rw [h5, h4]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

end FurtherNotions.HitchinOperator

end
