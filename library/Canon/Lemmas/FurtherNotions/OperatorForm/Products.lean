/-
Hitchin's operators written with products of covariant derivatives.
-/
import Canon.Lemmas.FurtherNotions.ExplicitFormula.OperatorValue
import Canon.Lemmas.FurtherNotions.HitchinOperator.FrameFormula

/-!
# Hitchin's operators and products of covariant derivatives

Hitchin's formula for the operator of a tangent vector of Teichmüller space contains the trace of
the derivative of a section contracted with his tensor.  With a Hamiltonian frame `V_i` and its dual
fields `Y_i` this is a sum of products `∇_{V_i} ∇_{J'Y_i}` of covariant derivatives along fields of
type `(1, 0)`, up to terms of order one, where `J'` is the variation of the complex structure.

## Main results

* `FurtherNotions.OperatorForm.sum_fieldDeriv_eq`: the trace of the derivative as a sum of products.
* `FurtherNotions.OperatorForm.isHamiltonianDecomposition_frame`: Hitchin's tensor in a frame.
* `FurtherNotions.OperatorForm.hitchinFormulaValue_eq_sum`: Hitchin's formula as a sum of products.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open FurtherNotions.ExplicitFormula FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.OperatorForm

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)

/-- The variation of the complex structure is linear on tangent vectors. -/
theorem isLinearMap_complexStructureVariation (m : irreducibleModuli g n d) :
    IsLinearMap ℝ (Q.complexStructureVariation c hc t m) := by
  have h1 : ∀ v w, curvatureMap Q m (Q.complexStructureVariation c hc t m v) w =
      curvatureMap Q m (Q.complexStructureVariation c hc t m w) v := fun v w =>
    congrArg (2 * Real.pi * ·) (form_complexStructureVariation_comm hc t m v w).1
  constructor
  · refine fun v v' => sub_eq_zero.1 (eq_zero_of_curvatureMap Q m _ fun w => ?_)
    rw [map_sub, sub_apply, map_add, add_apply, h1, h1 v, h1 v', map_add, sub_self]
  · refine fun a v => sub_eq_zero.1 (eq_zero_of_curvatureMap Q m _ fun w => ?_)
    rw [map_sub, sub_apply, map_smul, smul_apply, h1, h1 v, map_smul, sub_self]

omit hc in
/-- The part of type `(1, 0)` of a covector is complex linear. -/
theorem exists_linearForm {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ) :
    ∃ L' : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ,
      (∀ v, L' v = partOneZero (Q.complexStructure h hh m) L v) ∧
      ∀ v, L' (Q.complexStructure h hh m v) = Complex.I * L' v := by
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) hh m
  have hL : ∀ v, ((2 : ℂ)⁻¹ • (L - Complex.I • L ∘ₗ J)) v =
      partOneZero (Q.complexStructure h hh m) L v := fun v => by
    rw [partOneZero, ← hJ]
    change (2 : ℂ)⁻¹ * (L v - Complex.I * L (J v)) = _
    ring
  refine ⟨_, hL, fun v => ?_⟩
  have h1 : J (J v) = -v := by
    rw [hJ, hJ]
    exact (Q.complexStructureData h hh m).2.1 _
  rw [hL, hL, partOneZero, partOneZero, ← hJ, ← hJ, h1, map_neg]
  linear_combination (L (J v) / 2) * Complex.I_sq

/-- The part of type `(1, 0)` of a covector after the variation of the complex structure is
conjugate linear. -/
theorem exists_variationForm (m : irreducibleModuli g n d)
    (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ) :
    ∃ L' : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ,
      (∀ v, L' v = partOneZero (Q.complexStructure (c t) (hc.1 t) m) L
        (Q.complexStructureVariation c hc t m v)) ∧
      ∀ v, L' (Q.complexStructure (c t) (hc.1 t) m v) = -(Complex.I * L' v) := by
  obtain ⟨ℓ, hℓ, hJ⟩ := exists_linearForm (hc.1 t) m L
  refine ⟨ℓ ∘ₗ (isLinearMap_complexStructureVariation (Q := Q) hc t m).mk', fun v => hℓ _,
    fun v => ?_⟩
  change ℓ (Q.complexStructureVariation c hc t m _) =
    -(Complex.I * ℓ (Q.complexStructureVariation c hc t m v))
  rw [complexStructureVariation_complexStructure, map_neg, hJ]

section Section

variable {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {V Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- **The fields of a frame contract the coefficients** of the parts of type `(1, 0)` of the
Hamiltonian fields with the variation of the complex structure. -/
theorem sum_frameCoeff_mul (m : irreducibleModuli g n d)
    (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ) (j : ι) :
    ∑ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j) m *
      partOneZero (Q.complexStructure (c t) (hc.1 t) m) L
        (Q.complexStructureVariation c hc t m (Y i m)) =
    partOneZero (Q.complexStructure (c t) (hc.1 t) m) L
      (Q.complexStructureVariation c hc t m (Y j m)) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨L', hL, hJ⟩ := exists_variationForm (Q := Q) hc t m L
  have h1 : ∀ i v, curvatureMap Q m (V i m) v = rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m v :=
    fun i v => hF.form_hamiltonian i m v
  have h2 : ∀ i v, curvatureMap Q m (Q.complexStructure (c t) (hc.1 t) m (V i m)) v =
      -curvatureMap Q m (V i m) (Q.complexStructure (c t) (hc.1 t) m v) := fun i v =>
    (congrArg (2 * Real.pi * ·) ((form_complexStructure_comm (hc.1 t) m _ v).trans
      (form_swap m _ _))).trans (mul_neg _ _)
  have h3 : ∀ v, ∑ i, (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m v : ℂ) * L' (Y i m) = L' v :=
    fun v => by
    conv_rhs => rw [← hF.sum_smul_dual m v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h4 : ∀ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j) m * L' (Y i m) =
      2⁻¹ * ((rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m (Y j m) : ℂ) * L' (Y i m) + Complex.I *
        ((rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m
          (Q.complexStructure (c t) (hc.1 t) m (Y j m)) : ℂ) * L' (Y i m))) := fun i => by
    rw [frameCoeff, partOneZero, h2, h1, h1]
    push_cast
    ring
  simp only [← hL, h4, ← Finset.mul_sum, Finset.sum_add_distrib, h3, hJ]
  linear_combination (-(L' (Y j m)) / 2) * Complex.I_sq

/-- The derivative along a lift of a function on the moduli space is that along the field. -/
theorem fieldDeriv_comp_projIrr {f : irreducibleModuli g n d → ℂ} {p : IrrTotal Q}
    (hf : letI := Q.charted; MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) f (Q.projIrr p))
    (i : ι) : letI := Q.charted
    fieldDeriv (W i) (fun q => f (Q.projIrr q)) p = fieldDeriv (V i) f (Q.projIrr p) := by
  let := Q.charted
  let := Q.isManifold
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L (W i p))
    (mfderiv_comp p hf (Q.contMDiff_proj.mdifferentiableAt (by simp)))).trans
      (congrArg (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) f (Q.projIrr p)) (hF.proj_lift i p))

variable {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)

include hs

omit hF [Fintype ι] in
/-- The covariant derivative of a smooth section at a point is a covector. -/
theorem exists_covAlong_eq (p : IrrTotal Q) :
    ∃ α : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ, Q.covAlong k s p = α := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨α, hα⟩ := exists_covector (isCircleConnection Q.toPrequantumModuli) rfl hs.1 (k := k)
    (fun t p => by
      rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, Circle.coe_exp,
        ← Complex.exp_nat_mul, mul_assoc]) p
  exact ⟨α, funext fun v => (hα _).trans
    (congrArg α (Function.surjInv_eq (Q.surjective_mfderiv_proj p) v))⟩

/-- The derivatives of a section along the parts of type `(1, 0)` of the dual fields, after the
variation of the complex structure, are smooth sections. -/
theorem partOneZero_covAlong_variation_mem (i : ι) :
    (fun p => partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
      (Q.complexStructureVariation c hc t (Q.projIrr p) (Y i (Q.projIrr p)))) ∈
        Q.smoothSections k := by
  let := Q.charted
  let := Q.isManifold
  have h1 := contMDiff_complexStructureVariation hF (hF.contMDiff_dual i) hc t
  exact partOneZero_covAlong_mem (J := Q.complexStructure (c t) (hc.1 t))
    (X := fun m => Q.complexStructureVariation c hc t m (Y i m)) hF h1
      (contMDiff_complexStructure hF h1 (hc.1 t)) hs

/-- **The trace of the derivative is a sum of products** of covariant derivatives along fields of
type `(1, 0)`, up to terms of order one. -/
theorem sum_fieldDeriv_eq (p : IrrTotal Q) : letI := Q.charted
    ∑ i, fieldDeriv (W i) (fun q => partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q))
      (Q.covAlong k s q)
        (Q.complexStructureVariation c hc t (Q.projIrr q) (Y i (Q.projIrr q)))) p =
    ∑ i, (partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k (fun q =>
      partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q)) (Q.covAlong k s q)
        (Q.complexStructureVariation c hc t (Q.projIrr q) (Y i (Q.projIrr q)))) p)
          (V i (Q.projIrr p)) +
      (∑ j, fieldDeriv (V j) (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j))
        (Q.projIrr p)) *
          partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
            (Q.complexStructureVariation c hc t (Q.projIrr p) (Y i (Q.projIrr p)))) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨T, hT⟩ : ∃ T : ι → IrrTotal Q → ℂ, ∀ i q,
      partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q)) (Q.covAlong k s q)
        (Q.complexStructureVariation c hc t (Q.projIrr q) (Y i (Q.projIrr q))) = T i q :=
    ⟨_, fun _ _ => rfl⟩
  have h1 := partOneZero_covAlong_variation_mem hc t hF hs
  simp only [hT] at h1 ⊢
  have h0 : ∀ i j, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞
      (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j)) := fun i j =>
    contMDiff_of_re_im (isSmoothFunction_frameCoeff (hF.contMDiff_hamiltonian i)
      (contMDiff_complexStructure hF (hF.contMDiff_hamiltonian i) (hc.1 t)) (hF.contMDiff_dual j))
  have h2 := fun i j => (h0 i j).comp Q.contMDiff_proj
  have h3 : ∀ i j, fieldDeriv (W j) (fun q =>
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j) (Q.projIrr q) * T i q) p =
        frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j) (Q.projIrr p) *
          fieldDeriv (W j) (T i) p + fieldDeriv (V j)
            (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j)) (Q.projIrr p) * T i p :=
    fun i j => (fieldDeriv_mul _ ((h2 i j).mdifferentiableAt (by simp))
      ((h1 i).1.mdifferentiableAt (by simp))).trans (congrArg (_ + · * T i p)
        (fieldDeriv_comp_projIrr hF ((h0 i j).mdifferentiableAt (by simp)) j))
  have h4 : ∀ j, T j = fun q => ∑ i,
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j) (Q.projIrr q) * T i q :=
    fun j => funext fun q => by
      obtain ⟨α, hα⟩ := exists_covAlong_eq hs q
      simp only [← hT, hα]
      exact (sum_frameCoeff_mul hc t hF (Q.projIrr q) α.toLinearMap j).symm
  simp only [partOneZero_covAlong hF (h1 _), Finset.sum_mul, ← Finset.sum_add_distrib, ← h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [h4 j]
  exact fieldDeriv_sum (W j) _ fun i =>
    (contMDiff_complex_mul (h2 i j) (h1 i).1).mdifferentiableAt (by simp)

omit hF hs [Fintype ι] in
/-- The coefficients of Hitchin's tensor are symmetric. -/
theorem frameCoeff_variation_comm (i j : ι) (m : irreducibleModuli g n d) :
    frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
        (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) m =
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
        (fun m => Q.complexStructureVariation c hc t m (Y j m)) (Y i) m := by
  have h1 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  simp only [frameCoeff, partOneZero, h1,
    form_complexStructureVariation_comm hc t m (Y i m) (Y j m)]

end Section

section Formula

variable {q : ℕ} {H : Fin q → irreducibleModuli g n d → ℝ}
  {V Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- **Hitchin's tensor in a Hamiltonian frame.** -/
theorem isHamiltonianDecomposition_frame {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : Q.IsHitchinTensor c hc t G) (p : IrrTotal Q) :
    IsHamiltonianDecomposition Q G p (fun i j m => 2 * Real.pi *
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
        (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) m)
      (fun i m => (2 * Real.pi)⁻¹ * H i m) W where
  isSmoothFunction_coefficient i j := by
    let := Q.charted
    let := Q.isManifold
    have h1 := contMDiff_complexStructureVariation hF (hF.contMDiff_dual i) hc t
    have h2 := isSmoothFunction_frameCoeff (J := Q.complexStructure (c t) (hc.1 t))
      (X := fun m => Q.complexStructureVariation c hc t m (Y i m)) h1
        (contMDiff_complexStructure hF h1 (hc.1 t)) (hF.contMDiff_dual j)
    have h3 := contMDiff_complex_mul (contMDiff_const (c := (2 * Real.pi : ℂ)))
      (contMDiff_of_re_im h2)
    exact ⟨Complex.reCLM.contMDiff.comp h3, Complex.imCLM.contMDiff.comp h3⟩
  isSmoothFunction i := by
    let := Q.charted
    let := Q.isManifold
    exact contMDiff_const.mul (hF.contMDiff_function i)
  form_eq := .of_forall fun q i v => form_dproj_lift hF i q v
  isBivectorDecomposition := .of_forall fun q α Z => by
    let := Q.charted
    let := Q.isManifold
    obtain ⟨m, hm⟩ : ∃ m, Q.projIrr q = m := ⟨_, rfl⟩
    have h1 : ∀ i, Q.dproj q (W i q) = V i m := fun i => hm ▸ hF.proj_lift i q
    have h2 : ∀ j, (2 * Real.pi * Q.form m (V j m) Z : ℝ) =
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H j) m Z := fun j => hF.form_hamiltonian j m Z
    obtain ⟨L', hL, -⟩ := exists_variationForm (Q := Q) hc t m α.toLinearMap
    have h3 : ∀ j, ∑ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
        (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) m * α (V i m) =
          L' (Y j m) := fun j => by
      simp only [frameCoeff_variation_comm hc t _ j, hL]
      exact (partOneZero_eq_sum (X := fun m => Q.complexStructureVariation c hc t m (Y j m)) hF
        α.toLinearMap m).symm
    have h4 : L' Z = ∑ j, L' (Y j m) * (2 * Real.pi * Q.form m (V j m) Z : ℝ) := by
      conv_lhs => rw [← hF.sum_smul_dual m Z]
      simp only [map_sum, map_smul, Complex.real_smul, h2, mul_comm (L' _)]
    have h5 : G m α (Q.formCovector m Z) = L' Z := by
      rw [(hG m).contract, hL, partOneZero, one_div_mul_eq_div]
      rfl
    rw [hm, h5, h4, Finset.sum_comm]
    simp only [h1, ← h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

/-- **Hitchin's formula is a sum of products of covariant derivatives** along fields of type
`(1, 0)`, with terms of order one and zero. -/
theorem hitchinFormulaValue_eq_sum {k : ℕ+} (l : ℕ) {s : IrrTotal Q → ℂ}
    (hs : s ∈ Q.smoothSections k) (F : irreducibleModuli g n d → ℝ) (f : ℂ) (p : IrrTotal Q) :
    letI := Q.charted
    hitchinFormulaValue (Q.cov k) k l (fun i j q => 2 * Real.pi *
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
        (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) (Q.projIrr q)) W
      (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ)) f s p =
    -(4 * ((k : ℂ) + l))⁻¹ * (∑ i, (partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.covAlong k (fun q =>
        partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q)) (Q.covAlong k s q)
          (Q.complexStructureVariation c hc t (Q.projIrr q) (Y i (Q.projIrr q)))) p)
            (V i (Q.projIrr p)) +
      (∑ j, fieldDeriv (V j) (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (V i) (Y j))
          (Q.projIrr p) +
        2 * Q.dFunction F (Q.projIrr p) (V i (Q.projIrr p))) *
          partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p)) (Q.covAlong k s p)
            (Q.complexStructureVariation c hc t (Q.projIrr p) (Y i (Q.projIrr p)))) +
      4 * k * f * s p) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨T, hT⟩ : ∃ T : Fin q → IrrTotal Q → ℂ, ∀ i q,
      partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q)) (Q.covAlong k s q)
        (Q.complexStructureVariation c hc t (Q.projIrr q) (Y i (Q.projIrr q))) = T i q :=
    ⟨_, fun _ _ => rfl⟩
  have h1 := sum_fieldDeriv_eq hc t hF hs p
  have hTs := partOneZero_covAlong_variation_mem hc t hF hs
  have h2 : ∀ i q, ∑ j, frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
      (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) (Q.projIrr q) *
        fieldDeriv (W j) s q = T i q := fun i q =>
    (partOneZero_covAlong (X := fun m => Q.complexStructureVariation c hc t m (Y i m)) hF hs
      q).symm.trans (hT i q)
  obtain ⟨G, hG⟩ := exists_isHitchinTensor Q hc t
  have ha := fun i j => contMDiff_of_re_im
    ((isHamiltonianDecomposition_frame hc t hF hG p).isSmoothFunction_coefficient i j)
  have hsymm := frameCoeff_variation_comm (Q := Q) (Y := Y) hc t
  obtain ⟨a, haf⟩ : ∃ a : Fin q → Fin q → irreducibleModuli g n d → ℂ, ∀ i j m,
    frameCoeff Q (Q.complexStructure (c t) (hc.1 t))
      (fun m => Q.complexStructureVariation c hc t m (Y i m)) (Y j) m = a i j m :=
    ⟨_, fun _ _ _ => rfl⟩
  simp only [hT, haf] at h1 h2 hTs ha hsymm ⊢
  have h3 : ∀ i, ∑ j, fieldDeriv (W i) (fun q => 2 * Real.pi * a i j (Q.projIrr q) *
      fieldDeriv (W j) s q) p = 2 * Real.pi * fieldDeriv (W i) (T i) p := fun i => by
    refine (fieldDeriv_sum (W i) Finset.univ (f := fun j q => 2 * Real.pi * a i j (Q.projIrr q) *
      fieldDeriv (W j) s q) fun j => (contMDiff_complex_mul ((ha i j).comp Q.contMDiff_proj)
      (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift j))).mdifferentiableAt (by simp)).symm.trans ?_
    refine (congrArg (fieldDeriv (W i) · p) (funext fun q => ?_)).trans
      ((fieldDeriv_mul (W i) (mdifferentiableAt_const (c := (2 * Real.pi : ℂ)))
        ((hTs i).1.mdifferentiableAt (by simp))).trans ?_)
    · simp only [mul_assoc, ← Finset.mul_sum, h2]
    · rw [fieldDeriv_const, zero_mul, add_zero]
  have h4 : ∀ j, (Q.dFunction F (Q.projIrr p) (Q.dproj p (W j p)) : ℂ) =
      Q.dFunction F (Q.projIrr p) (V j (Q.projIrr p)) := fun j =>
    congrArg (fun v => (Q.dFunction F (Q.projIrr p) v : ℂ)) (hF.proj_lift j p)
  have h5 : ∑ i, ∑ j, 2 * Real.pi * a i j (Q.projIrr p) *
        Q.dFunction F (Q.projIrr p) (V j (Q.projIrr p)) * fieldDeriv (W i) s p =
      2 * Real.pi * ∑ j, Q.dFunction F (Q.projIrr p) (V j (Q.projIrr p)) * T j p := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsymm i j]
    ring
  have hk : (k : ℂ) + l ≠ 0 := by exact_mod_cast (Nat.add_pos_left k.pos _).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [hitchinFormulaValue, hitchinCombination, cov_lift hF, h4]
  rw [h5, Finset.sum_congr rfl fun i _ => h3 i, ← Finset.mul_sum, h1]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  field_simp
  ring

end Formula

end FurtherNotions.OperatorForm

end
