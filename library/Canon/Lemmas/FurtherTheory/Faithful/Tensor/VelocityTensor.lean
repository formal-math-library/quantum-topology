/-
The derivative of the complex structures of the moduli space as a holomorphic tensor.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Invariance
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.GramMatrix
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.DualClasses
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.Rotation

/-!
# The tensor of a velocity in Teichmüller space

In the complex coordinates of a point of Teichmüller space the derivative of the complex structures
of the moduli space along a path through the point is given by a symmetric matrix of holomorphic
functions.

## Main definition

* `FurtherTheory.Faithful.IsConnectionFrame.velocityTensor`

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.dBar_velocityTensor`: the matrix is holomorphic.
* `FurtherTheory.Faithful.IsConnectionFrame.hasDerivAt_rotation`: the derivative.
-/

open Complex Matrix MeasureTheory Set Filter Topology Function
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ComplexOrder ContDiff InnerProduct Manifold MatrixGroups
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

variable (n) in
/-- The trace form of matrices as a bilinear map. -/
def traceFormCLM : MatrixVec n →L[ℂ] MatrixVec n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ traceForm (fun p p' q => by simp [traceForm, add_mul])
      (fun a p q => by simp [traceForm]) (fun p q q' => by simp [traceForm, mul_add])
      (fun a p q => by simp [traceForm]))

/-- The values of the trace form. -/
theorem traceFormCLM_toVec (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceFormCLM n (toVec X) (toVec Y) = (X * Y).trace :=
  congrArg₂ (fun X Y => (X * Y).trace) (toVec.symm_apply_apply X) (toVec.symm_apply_apply Y)

/-- The trace form is invariant under commutators. -/
theorem traceFormCLM_bracketCLM (X : Matrix (Fin n) (Fin n) ℂ) (p q : MatrixVec n) :
    traceFormCLM n (bracketCLM n X p) q + traceFormCLM n p (bracketCLM n X q) = 0 := by
  obtain ⟨Y, rfl⟩ := toVec.surjective p
  obtain ⟨Z, rfl⟩ := toVec.surjective q
  simp only [bracketCLM_toVec, traceFormCLM_toVec, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm X, mul_assoc]
  ring

/-- The combinations of twisted forms are twisted forms. -/
theorem isAdjointDifferential_sum {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ a, IsAdjointDifferential h ρ (f a)) (v : Fin m → ℂ) :
    IsAdjointDifferential h ρ fun z => ∑ a, v a • f a z := by
  refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply]
    exact DifferentiableOn.fun_sum fun a _ => ((hf a).1 i j).const_smul (v a)
  · simp [Matrix.trace_sum, (hf _).2.1 z]
  · simp only [Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← (hf _).2.2 x z]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

/-- The inner product with a combination of forms. -/
theorem IsCutoff.formInner_sum {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hψ : ContinuousOn ψ upperHalfPlaneSet)
    {b : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ} (hb : ∀ a, ContinuousOn (b a) upperHalfPlaneSet)
    (v : Fin m → ℂ) :
    formInner χ ψ (fun z => ∑ a, v a • b a z) = ∑ a, v a * formInner χ ψ (b a) := by
  have h1 : ∀ a, Integrable fun z => χ z • inner ℂ (toVec (ψ z)) (toVec (b a z)) := fun a =>
    integrable_cutoff hχ (((toVecCLM n).continuous.comp_continuousOn hψ).inner
      ((toVecCLM n).continuous.comp_continuousOn (hb a)))
  simp only [formInner_eq_integral, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (h1 a).const_mul (v a)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [Finset.mul_sum, mul_left_comm]

namespace IsConnectionFrame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hB : IsConnectionFrame h F U B) {ι : RelatorGroup g →* SL(2, ℝ)}
  (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) {χ : ℂ → ℝ} {μ : ℂ → ℂ}

variable (χ μ) in
/-- The products of the classes dual to the twisted forms with the function `μ`. -/
def velocityTensor : Matrix (Fin m) (Fin m) ((Fin m → ℂ) → ℂ) := fun a b s =>
  ∫ z, χ z • (μ z * traceFormCLM n
    ((hB.formFrame hι).dual χ (s, z) (EuclideanSpace.single a 1))
    ((hB.formFrame hι).dual χ (s, z) (EuclideanSpace.single b 1)))

/-- The tensor is symmetric. -/
theorem velocityTensor_comm (a b : Fin m) :
    hB.velocityTensor hι χ μ a b = hB.velocityTensor hι χ μ b a := by
  funext s
  unfold velocityTensor
  congr! 4
  exact traceForm_comm _ _

/-- **The tensor is holomorphic.** -/
theorem dBar_velocityTensor (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hμ : ContDiffOn ℝ ∞ μ upperHalfPlaneSet) (a b c : Fin m) {s : Fin m → ℂ} (hs : s ∈ U) :
    ContDiffAt ℝ ∞ (hB.velocityTensor hι χ μ a b) s ∧
      dBar (Pi.single c 1) (hB.velocityTensor hι χ μ a b) s = 0 := by
  have e := (hB.formFrame hι).cderiv_integral_dual hp hχ c (β := traceFormCLM n) hs
    (fun z _ x y => by
      have h1 : (hB.formFrame hι).connBar c (s, z) = -bracketCLM n (star (B c (s, z))) :=
        congrArg Neg.neg (bracketCLM_adjoint _)
      rw [h1, ← map_neg, traceFormCLM_bracketCLM]) hμ (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1)
  exact ⟨e.1.contDiffAt (hB.isOpen.mem_nhds hs), (cderiv_holVector _ _ _).2.symm.trans e.2⟩

/-- The adjoints of the forms are combinations of the dual classes. -/
theorem toVec_star_form (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ) (a : Fin m) {s : Fin m → ℂ}
    (hs : s ∈ U) (z : ℂ) : toVec (star (form B a (s, z))) =
      ∑ e, formGram B χ s e a • (hB.formFrame hι).dual χ (s, z) (EuclideanSpace.single e 1) := by
  have h1 : Ring.inverse ((hB.formFrame hι).gram χ s) * (hB.formFrame hι).gram χ s = 1 :=
    Ring.inverse_mul_cancel _ ((hB.formFrame hι).isUnit_gram hp hχ hs)
  have h2 : (hB.formFrame hι).gram χ s (EuclideanSpace.single a 1) =
      ∑ e, formGram B χ s e a • EuclideanSpace.single e 1 := by
    rw [hB.gram_eq hι hχ hs]
    ext e
    simp [Matrix.ofLp_toEuclideanCLM, Pi.single_apply]
  have h3 : (hB.formFrame hι).dual χ (s, z) ((hB.formFrame hι).gram χ s
      (EuclideanSpace.single a 1)) = toVec (star (form B a (s, z))) :=
    (congrArg (fun T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) =>
      (((hB.formFrame hι).frame (s, z))†) (T (EuclideanSpace.single a 1))) h1).trans
        (formsCLM_adjoint_single _ a)
  rw [← h3, h2, map_sum]
  simp only [map_smul]

/-- The products of the adjoints of the forms with the function `μ`. -/
theorem integral_star_form_mul (hp : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hμ : ContinuousOn μ upperHalfPlaneSet) (a b : Fin m) {s : Fin m → ℂ} (hs : s ∈ U) :
    ∫ z, χ z • (μ z * (star (form B a (s, z)) * star (form B b (s, z))).trace) =
      ∑ k, (∑ e, formGram B χ s e b * hB.velocityTensor hι χ μ e k s) * formGram B χ s k a := by
  set η : Fin m → ℂ → MatrixVec n := fun e z =>
    (hB.formFrame hι).dual χ (s, z) (EuclideanSpace.single e 1)
  have hd : ∀ e, ContinuousOn (η e) upperHalfPlaneSet := fun e =>
    (((hB.formFrame hι).contDiffOn_dual hp hχ).continuousOn.comp (f := fun z => (s, z))
      (by fun_prop) fun z hz => ⟨hs, hz⟩).clm_apply continuousOn_const
  have hint : ∀ e k, Integrable fun z => χ z • (μ z * traceFormCLM n (η e z) (η k z)) := fun e k =>
    integrable_cutoff hχ (hμ.mul
      (((traceFormCLM n).continuous.comp_continuousOn (hd e)).clm_apply (hd k)))
  have e : ∀ z, χ z • (μ z * (star (form B a (s, z)) * star (form B b (s, z))).trace) =
      ∑ k, (∑ e, formGram B χ s e b * (χ z • (μ z * traceFormCLM n (η e z) (η k z)))) *
        formGram B χ s k a := fun z => by
    rw [Matrix.trace_mul_comm, ← traceFormCLM_toVec, hB.toVec_star_form hι hp hχ a hs,
      hB.toVec_star_form hι hp hχ b hs, map_sum]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul, Complex.real_smul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_finsetSum _ fun k _ =>
    (integrable_finsetSum _ fun e _ => (hint e k).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).trans (congrArg (· * _) ?_)
  rw [integral_finsetSum _ fun e _ => (hint e k).const_mul _]
  exact Finset.sum_congr rfl fun e _ => integral_const_mul _ _

omit hB in
/-- **The derivative of the complex structures** along a path in Teichmüller space, in complex
coordinates. -/
theorem hasDerivAt_rotation
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hB : IsConnectionFrame (c 0) F U B) (hg : 2 ≤ g)
    (hc : IsSmoothMarkingCurve c) (hχ : IsCutoff (markingHom (c 0)) χ) {s : Fin m → ℂ} (hs : s ∈ U)
    {J : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ t, IsRotationBy (IsHarmonicPair (c t) (hc.1 t) (F s).toModuli) (J t))
    {D : (Fin m → ℂ) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hD : ∀ v, IsTangentForm (c 0) (F s) (D v) fun z => ∑ b, v b • form B b (s, z)) {v : Fin m → ℂ}
    {v' : ℝ → Fin m → ℂ} (hv' : ∀ t, J t (D v) = D (v' t)) :
    HasDerivAt v' (fun k => 2 * I * ∑ b, conj (v b) * ∑ e, formGram B χ s e b *
      hB.velocityTensor (markingHom_of hg (hc.1 0)) χ (beltramiVelocity c χ) e k s) 0 := by
  have hp := isProperCocompact_markingHom hg (hc.1 0)
  have hι : ∀ x, markingHom (c 0) (PresentedGroup.of x) = markedGenerator (c 0) x :=
    markingHom_of hg (hc.1 0)
  have hμ := contDiffOn_beltramiVelocity hg hc hχ
  have hf := fun b => hB.isAdjointDifferential_form b hs
  have hcf := fun b => (differentiableOn_of_isAdjointDifferential (hf b)).continuousOn
  obtain ⟨L, -, -, hL, -⟩ := id (hD v)
  set G := formGram B χ s
  set w : Fin m → ℂ := fun k => 2 * I * ∑ b, conj (v b) * ∑ e, G e b *
    hB.velocityTensor hι χ (beltramiVelocity c χ) e k s
  have hG : IsUnit G.det := (hB.posDef_formGram hι hp hχ hs).det_pos.ne'.isUnit
  have h1 : ∀ a, HasDerivAt (fun t => (v' t ᵥ* G) a) ((w ᵥ* G) a) 0 := fun a => by
    obtain ⟨ℓ, -, hℓ⟩ := exists_higgsCovector hg (hc.1 0) hL (hJ 0) (hf a)
    have hℓD : ∀ v, ℓ (D v) = (v ᵥ* G) a := fun v => by
      rw [hℓ χ hχ _ _ (hD v), hχ.formInner_sum (hcf a) hcf]
      refine Finset.sum_congr rfl fun b _ => congrArg (v b * ·) ?_
      simp only [formInner_eq_integral, inner_toVec, Matrix.trace_mul_comm (star _)]
      rfl
    have key := IsTangentForm.hasDerivAt_rotation hg hc hχ hJ (hf a) (hℓ χ hχ)
      (isAdjointDifferential_sum hf v) (hD v)
    simp only [hv', hℓD] at key
    refine key.congr_deriv ?_
    have h3 : ∀ z, beltramiVelocity c χ z • star (∑ b, v b • form B b (s, z)) =
        ∑ b, conj (v b) • (beltramiVelocity c χ z • star (form B b (s, z))) := fun z => by
      simp [star_sum, Finset.smul_sum, smul_comm (conj _)]
    have h4 : ∀ b, formInner χ (fun z => form B a (s, z)) (fun z => beltramiVelocity c χ z •
        star (form B b (s, z))) = ∫ z, χ z • (beltramiVelocity c χ z *
          (star (form B a (s, z)) * star (form B b (s, z))).trace) := fun b => by
      simp only [formInner_eq_integral, map_smul, inner_smul_right, inner_toVec]
    have h5 : ∀ b, ContinuousOn (fun z => beltramiVelocity c χ z • star (form B b (s, z)))
      upperHalfPlaneSet := fun b => hμ.continuousOn.smul (hcf b).star
    simp only [h3]
    rw [hχ.formInner_sum (hcf a) h5]
    simp only [h4, hB.integral_star_form_mul hι hp hχ hμ.continuousOn a _ hs, Matrix.vecMul,
      dotProduct, w, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    rfl
  have h2 := hasDerivAt_pi.2 fun k => HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (h1 a).mul_const (G⁻¹ a k)
  have h3 : ∀ u : Fin m → ℂ, (fun k => ∑ a, (u ᵥ* G) a * G⁻¹ a k) = u := fun u => by
    change (u ᵥ* G) ᵥ* G⁻¹ = u
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]
  exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (h3 (v' t)).symm)).congr_deriv
    (h3 w)

end IsConnectionFrame

end FurtherTheory.Faithful

end
