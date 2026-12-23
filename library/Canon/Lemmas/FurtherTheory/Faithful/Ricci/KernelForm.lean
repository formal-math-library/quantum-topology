/-
The one-form of the constant term of the Cauchy kernel of an adjoint representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConstantTerm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SurfaceKernel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The form of the constant term

The constant term of the Cauchy kernel of the adjoint representation, integrated against the adjoint
of a twisted holomorphic form, is an antilinear function of this form.  It does not depend on the
cut-off, nor on the choice of the representation in its class.

## Main definition

* `FurtherTheory.Faithful.kernelForm`

## Main results

* `FurtherTheory.Faithful.IsCauchyKernel.kernelForm_congr_cutoff`
* `FurtherTheory.Faithful.kernelForm_sandwich`
-/

open Complex MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The constant term `N` of a kernel on the surface, integrated against the adjoint of a form with
matrix values. -/
def kernelForm (χ : ℂ → ℝ) (N : ℂ → MatrixVec n →L[ℂ] MatrixVec n)
    (f : ℂ → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ z, χ z • traceCLM (MatrixVec n) (N z ∘L bracketCLM n (star (f z)))

/-- Conjugation does not change the form. -/
theorem kernelForm_sandwich (χ : ℂ → ℝ) (N : ℂ → MatrixVec n →L[ℂ] MatrixVec n)
    (f : ℂ → Matrix (Fin n) (Fin n) ℂ) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k * star k = 1) :
    kernelForm χ (fun z => sandwich k (star k) ∘L N z ∘L sandwich (star k) k)
      (fun z => k * f z * star k) = kernelForm χ N f := by
  have hk' : star k * k = 1 := mul_eq_one_comm.1 hk
  have h1 : sandwich (star k) k ∘L sandwich k (star k) =
      ContinuousLinearMap.id ℂ (MatrixVec n) := by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [sandwich_comp, hk', sandwich_toVec, one_mul, mul_one]
    rfl
  have h2 : ∀ X : Matrix (Fin n) (Fin n) ℂ, bracketCLM n (star (k * X * star k)) =
      sandwich k (star k) ∘L bracketCLM n (star X) ∘L sandwich (star k) k := fun X => by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    simp only [ContinuousLinearMap.comp_apply, bracketCLM_toVec, sandwich_toVec, star_mul,
      star_star]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc, hk, mul_one]
    simp only [← mul_assoc, hk, one_mul]
  simp only [kernelForm, h2, traceCLM_comp_conj h1]

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} {K : ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
  {f : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The constant term of the kernel is continuous. -/
theorem IsCauchyKernel.continuousOn_self {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {p : V →L[ℂ] V}
    {K : ℂ → ℂ → V →L[ℂ] V} (hK : IsCauchyKernel ι R p K) :
    ContinuousOn (fun z => K z z) upperHalfPlaneSet := fun z hz => by
  have h1 := ((hK.contDiffAt_sub z hz).comp z (f := fun w : ℂ => (w, w)) (by fun_prop)).continuousAt
  refine (h1.congr (Eventually.of_forall fun w => ?_)).continuousWithinAt
  simp

/-- Twisted holomorphic forms are continuous. -/
theorem continuousOn_of_isAdjointDifferential (hf : IsAdjointDifferential h ρ f) :
    ContinuousOn f upperHalfPlaneSet := fun z hz => continuousWithinAt_pi.2 fun i =>
  continuousWithinAt_pi.2 fun j => (hf.1 i j z hz).continuousWithinAt

/-- The density of the form is continuous. -/
theorem continuousOn_trace_bracket {N : ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hN : ContinuousOn N upperHalfPlaneSet) (hf : ContinuousOn f upperHalfPlaneSet) :
    ContinuousOn (fun z => traceCLM (MatrixVec n) (N z ∘L bracketCLM n (star (f z))))
      upperHalfPlaneSet :=
  (traceCLM (MatrixVec n)).continuous.comp_continuousOn
    (hN.clm_comp ((bracketCLM n).continuous.comp_continuousOn hf.star))

/-- The form depends only on the values in the half-plane. -/
theorem kernelForm_congr {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {N N' : ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hN : EqOn N N' upperHalfPlaneSet)
    (hf : EqOn f f' upperHalfPlaneSet) : kernelForm χ N f = kernelForm χ N' f' :=
  integral_congr_ae (Eventually.of_forall fun z => by
    by_cases hz : χ z = 0
    · simp [hz]
    · have hz' := hχ.tsupport_subset (subset_tsupport _ hz)
      beta_reduce
      rw [hN hz', hf hz'])

/-- The form is additive. -/
theorem kernelForm_add {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {N : ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hN : ContinuousOn N upperHalfPlaneSet)
    (hf : ContinuousOn f upperHalfPlaneSet) (hf' : ContinuousOn f' upperHalfPlaneSet) :
    kernelForm χ N (fun z => f z + f' z) = kernelForm χ N f + kernelForm χ N f' := by
  refine Eq.trans ?_ (integral_add (integrable_cutoff hχ (continuousOn_trace_bracket hN hf))
    (integrable_cutoff hχ (continuousOn_trace_bracket hN hf')))
  simp only [kernelForm, star_add, map_add, ContinuousLinearMap.comp_add, smul_add]

/-- The form is antilinear. -/
theorem kernelForm_smul (χ : ℂ → ℝ) (N : ℂ → MatrixVec n →L[ℂ] MatrixVec n)
    (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    kernelForm χ N (fun z => a • f z) = conj a * kernelForm χ N f := by
  rw [kernelForm, kernelForm, ← integral_const_mul]
  simp only [star_smul, map_smul, ContinuousLinearMap.comp_smul, smul_eq_mul, mul_smul_comm]
  rfl

/-- There are no invariant matrices of trace zero. -/
theorem traceFreeCLM_eq_zero (hg : 2 ≤ g) (hp : IsProperCocompact ι) {v : MatrixVec n}
    (hv : ∀ γ, adjointRep ρ γ v = v) : traceFreeCLM n v = 0 :=
  (isKernelFamily_adjointRep (P := ℝ) hg isOpen_univ (ι := fun _ => ι) (F := fun _ => ρ)
    (fun _ _ => hp) (fun _ _ _ _ _ => contDiffAt_const)
    fun _ _ _ _ _ => contMDiffAt_const).proj_eq_zero 0 trivial v hv

-- operators on matrices are compared by unfolding their compositions
set_option maxHeartbeats 400000 in
/-- **The density of the form is invariant.** -/
theorem IsCauchyKernel.trace_bracket_moebius (hg : 2 ≤ g)
    (hK : IsCauchyKernel ι (adjointRep ρ) (traceFreeCLM n) K)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hf : IsAdjointDifferential h ρ f) (γ : RelatorGroup g) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ‖deriv (moebius (ι γ)) z‖ ^ 2 • traceCLM (MatrixVec n)
        (K (moebius (ι γ) z) (moebius (ι γ) z) ∘L bracketCLM n (star (f (moebius (ι γ) z)))) =
      traceCLM (MatrixVec n) (K z z ∘L bracketCLM n (star (f z))) := by
  set D := deriv (moebius (ι γ)) z
  let r : MatrixVec n →L[ℂ] MatrixVec n := adjointRep ρ γ
  let r' : MatrixVec n →L[ℂ] MatrixVec n := adjointRep ρ γ⁻¹
  have hr : r ∘L r' = ContinuousLinearMap.id ℂ (MatrixVec n) := ContinuousLinearMap.ext fun v => by
    change (adjointRep ρ γ * adjointRep ρ γ⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hr' : r' ∘L r = ContinuousLinearMap.id ℂ (MatrixVec n) := ContinuousLinearMap.ext fun v => by
    change (adjointRep ρ γ⁻¹ * adjointRep ρ γ) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hb : conj D • bracketCLM n (star (f (moebius (ι γ) z))) =
      r ∘L bracketCLM n (star (f z)) ∘L r' := by
    have e := toVec_smul_moebius hι hf γ z hz
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [adjointRep_mk, ← map_smul] at e
    have e1 : conj D • star (f (moebius (ι (PresentedGroup.mk _ w)) z)) =
        ρ.holonomy w * star (f z) * star (ρ.holonomy w) := by
      have e2 := congrArg star (toVec.injective e)
      rwa [star_smul, star_mul, star_mul, star_star, ← mul_assoc] at e2
    have e2 := bracketCLM_comp_repMap (fun _ : Unit => ρ) w () (star (f z))
    have e3 : ∀ B : MatrixVec n →L[ℂ] MatrixVec n, B = (B ∘L r) ∘L r' := fun B => by
      rw [ContinuousLinearMap.comp_assoc, hr, ContinuousLinearMap.comp_id]
    rw [← e1, map_smul] at e2
    exact (e3 _).trans (congrArg (fun f => f ∘L r') e2)
  have key := trace_diag_moebius (N := K) (p := traceFreeCLM n) (a := ι γ) (r := r) (r' := r')
    (X := conj D • bracketCLM n (star (f (moebius (ι γ) z)))) (Y := bracketCLM n (star (f z)))
    hz (fun z hz => hK.continuousAt_sub_right hz) ?_ hr' ?_ hb ?_
  · rw [← key, ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul, ← mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.real_smul]
  · filter_upwards [eventually_offOrbit hp hz hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwH
    rw [hK.moebius_left γ z hz _ (moebius_mem _ hwH), ← ContinuousLinearMap.comp_smul,
      hK.moebius_right hp (fun v => traceFreeCLM_eq_zero hg hp) (traceFreeCLM_adjointRep ρ) γ hz hwH
        hw]
  · exact ContinuousLinearMap.ext fun v => (traceFreeCLM_adjointRep ρ γ⁻¹ v).symm
  · rw [ContinuousLinearMap.comp_smul, traceFreeCLM_comp_bracketCLM, map_smul, traceCLM_bracketCLM,
      smul_zero]

/-- **The form does not depend on the cut-off.** -/
theorem IsCauchyKernel.kernelForm_congr_cutoff (hg : 2 ≤ g)
    (hK : IsCauchyKernel ι (adjointRep ρ) (traceFreeCLM n) K)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hf : IsAdjointDifferential h ρ f) {χ χ' : ℂ → ℝ} (hχ : IsCutoff ι χ) (hχ' : IsCutoff ι χ') :
    kernelForm χ (fun z => K z z) f = kernelForm χ' (fun z => K z z) f :=
  integral_cutoff_congr hp hχ hχ' (continuousOn_trace_bracket hK.continuousOn_self
    (continuousOn_of_isAdjointDifferential hf)) fun γ _ =>
      hK.trace_bracket_moebius hg hι hp hf γ

end FurtherTheory.Faithful
