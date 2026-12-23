/-
Weak derivatives tested against vector valued functions, and distributional derivatives.
-/
import Canon.Analysis.Complex.BeltramiEquation
import Canon.Lemmas.Analysis.DiracSystem.WeakDeriv
import Mathlib.Analysis.Distribution.Distribution

/-!
# Weak derivatives and distributional derivatives

A proof tests weak derivatives of functions with values in a Euclidean space against vector valued
functions.  For locally integrable functions this is the derivative of distributions, tested
against real functions.

## Main definitions

* `Published3.Links.distributionOf μ w`: the distribution of a locally integrable function.

## Main results

* `Published3.Links.hasWeakDeriv_iff_forall_smul`: real test functions suffice.
* `Published3.Links.hasWeakDeriv_iff_lineDeriv`: the weak derivatives of the proof are the
  derivatives of distributions in Mathlib.
* `Published3.Links.hasDistribDeriv_iff_hasWeakDeriv`: on the plane, for complex functions, they
  are the official distributional derivatives.
-/

open MeasureTheory DiracSystem TopologicalSpace
open scoped RealInnerProductSpace ContDiff Distributions LineDeriv

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {w g : E → F} {v : E}

/-- For locally integrable functions, weak derivatives may be tested against real functions. -/
theorem hasWeakDeriv_iff_forall_smul (hw : LocallyIntegrable w μ) (hg : LocallyIntegrable g μ) :
    HasWeakDeriv μ w v g ↔ ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x v • w x ∂μ = -∫ x, φ x • g x ∂μ := by
  have h1 : ∀ {φ : E → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => fderiv ℝ φ x v • w x) μ := fun hφ hc =>
    hw.integrable_smul_left_of_hasCompactSupport (contDiff_fderiv_apply hφ v).continuous
      (hc.fderiv_apply ℝ v)
  have h2 : ∀ {φ : E → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x => φ x • g x) μ := fun hφ hc =>
    hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  refine ⟨fun h φ hφ hc => ext_inner_left ℝ fun e => ?_, fun h ψ hψ hc => ?_⟩
  · have hd : ∀ x, fderiv ℝ (fun y => φ y • e) x v = fderiv ℝ φ x v • e := fun x => by
      rw [((hφ.differentiable (by simp) x).hasFDerivAt.smul_const e).fderiv]
      rfl
    rw [inner_neg_right, ← integral_inner (h1 hφ hc), ← integral_inner (h2 hφ hc)]
    simpa [hd, inner_smul_left, inner_smul_right] using
      h (fun x => φ x • e) (hφ.smul contDiff_const) hc.smul_right
  · set b := stdOrthonormalBasis ℝ F
    have hφ : ∀ k, ContDiff ℝ ∞ fun x => ⟪b k, ψ x⟫ := fun k => contDiff_const.inner ℝ hψ
    have hφc : ∀ k, HasCompactSupport fun x => ⟪b k, ψ x⟫ := fun k =>
      hc.comp_left (g := fun y => ⟪b k, y⟫) (inner_zero_right _)
    have hd : ∀ k x, fderiv ℝ (fun y => ⟪b k, ψ y⟫) x v = ⟪b k, fderiv ℝ ψ x v⟫ := fun k x => by
      rw [((hasFDerivAt_const (b k) x).inner ℝ (hψ.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp
    have hsum : ∀ p q : F, ⟪p, q⟫ = ∑ k, ⟪b k, ⟪b k, p⟫ • q⟫ := fun p q => by
      rw [← b.sum_inner_mul_inner p q]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, real_inner_comm]
    have e1 : ∀ x, ⟪fderiv ℝ ψ x v, w x⟫ =
        ∑ k, ⟪b k, fderiv ℝ (fun y => ⟪b k, ψ y⟫) x v • w x⟫ := fun x => by
      rw [hsum]
      exact Finset.sum_congr rfl fun k _ => by rw [hd]
    simp only [e1, fun x => hsum (ψ x) (g x)]
    rw [integral_finsetSum _ fun k _ => (h1 (hφ k) (hφc k)).const_inner (b k),
      integral_finsetSum _ fun k _ => (h2 (hφ k) (hφc k)).const_inner (b k),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_inner (h1 (hφ k) (hφc k)), integral_inner (h2 (hφ k) (hφc k)), h _ (hφ k) (hφc k),
      inner_neg_right]

variable (μ) in
/-- The distribution `φ ↦ ∫ φ w` of a locally integrable function `w`. -/
def distributionOf (w : E → F) : 𝓓'((⊤ : Opens E), F) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ w

omit [FiniteDimensional ℝ F] in
/-- The value of this distribution at a test function. -/
theorem distributionOf_apply (hw : LocallyIntegrable w μ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    distributionOf μ w φ = ∫ x, φ x • w x ∂μ :=
  TestFunction.integralAgainstBilinCLM_eq_integral (hw.locallyIntegrableOn _)

/-- **Weak derivatives are derivatives of distributions.** -/
theorem hasWeakDeriv_iff_lineDeriv (hw : LocallyIntegrable w μ) (hg : LocallyIntegrable g μ) :
    HasWeakDeriv μ w v g ↔ ∂_{v} (distributionOf μ w) = distributionOf μ g := by
  rw [hasWeakDeriv_iff_forall_smul hw hg]
  have key : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∂_{v} (distributionOf μ w) φ =
      -∫ x, fderiv ℝ φ x v • w x ∂μ := fun φ => by
    rw [Distribution.lineDerivOp_apply_apply, map_neg, distributionOf_apply hw]
    exact congrArg _ (integral_congr_ae (.of_forall fun x => congrArg (· • w x)
      ((TestFunction.lineDerivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) (n := ⊤) le_top).trans
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv)))
  constructor
  · intro h
    ext φ
    rw [key, distributionOf_apply hg, h φ φ.contDiff φ.hasCompactSupport, neg_neg]
  · intro h φ hφ hc
    have := key ⟨φ, hφ, hc, fun _ _ => trivial⟩
    rw [h, distributionOf_apply hg] at this
    exact (neg_eq_iff_eq_neg.2 this).symm

/-- **Distributional derivatives on the plane.**  The official notion is the weak derivative of the
proof, for locally integrable complex functions. -/
theorem hasDistribDeriv_iff_hasWeakDeriv {f g : ℂ → ℂ} {v : ℂ} :
    Complex.HasDistribDeriv v f g ↔
      LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧ HasWeakDeriv volume f v g :=
  ⟨fun h => ⟨h.1, h.2.1, (hasWeakDeriv_iff_forall_smul h.1 h.2.1).2 h.2.2⟩,
    fun h => ⟨h.1, h.2.1, (hasWeakDeriv_iff_forall_smul h.1 h.2.1).1 h.2.2⟩⟩

end Published3.Links
