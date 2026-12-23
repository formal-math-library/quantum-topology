/-
The divergence of a combination of Hamiltonian fields.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The divergence of a combination of Hamiltonian fields

For functions `c i` and Hamiltonian fields `X i` of functions `h i` the sum of the derivatives of
the `c i` along the `X i` is the divergence of `∑ c i • X i`, since a Hamiltonian field has no
divergence.  So it depends only on this field, that is, on the one-form `∑ c i • dh i`.

## Main result

* `FurtherNotions.HitchinFormula.sum_fderiv_eq_of_eventuallyEq`
-/

open Module
open scoped Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {E ι ι' κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype ι']

/-- The one-form `∑ c i • dh i`. -/
def combinedForm (c : ι → E → ℂ) (h : ι → E → ℝ) (x : E) : E →L[ℝ] ℂ :=
  ∑ i, c i x • Complex.ofRealCLM.comp (fderiv ℝ (h i) x)

/-- The value of the one-form. -/
theorem combinedForm_apply (c : ι → E → ℂ) (h : ι → E → ℝ) (x v : E) :
    combinedForm c h x v = ∑ i, c i x * fderiv ℝ (h i) x v := by
  simp [combinedForm]

/-- The contraction of a covector with a vector, written with a basis and its dual for an
alternating form. -/
theorem sum_dualBasis [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm ℝ E}
    (hB : B.Nondegenerate) (hs : ∀ v w, B v w = -B w v) (b : Basis κ ℝ E) (γ : E →ₗ[ℝ] ℂ) (X : E) :
    ∑ l, (γ (B.dualBasis hB b l) * B X (b l) - γ (b l) * B X (B.dualBasis hB b l)) = 2 * γ X := by
  have h1 : ∑ l, γ (B.dualBasis hB b l) * B X (b l) = γ X := by
    conv_rhs => rw [← (B.dualBasis hB b).sum_repr X]
    simp [mul_comm]
  have h2 : ∀ l, B (B.dualBasis hB b l) X = b.repr X l := fun l => by
    conv_lhs => rw [← b.sum_repr X, map_sum]
    simp only [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 : ∑ l, γ (b l) * B X (B.dualBasis hB b l) = -γ X := by
    conv_rhs => rw [← b.sum_repr X]
    simp only [hs X, h2, map_sum, map_smul, Complex.real_smul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by push_cast; ring
  rw [Finset.sum_sub_distrib, h1, h3]
  ring

variable {x₀ : E} {c : ι → E → ℂ} {h : ι → E → ℝ}

/-- The derivative of the one-form. -/
theorem fderiv_combinedForm (hc : ∀ i, DifferentiableAt ℝ (c i) x₀)
    (hh : ∀ i, ContDiffAt ℝ 2 (h i) x₀) (u v : E) :
    fderiv ℝ (combinedForm c h) x₀ u v = ∑ i, (fderiv ℝ (c i) x₀ u * fderiv ℝ (h i) x₀ v +
      c i x₀ * fderiv ℝ (fderiv ℝ (h i)) x₀ u v) := by
  have hd : ∀ i, DifferentiableAt ℝ (fderiv ℝ (h i)) x₀ := fun i =>
    ((hh i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : HasFDerivAt (combinedForm c h) _ x₀ := HasFDerivAt.fun_sum fun i _ =>
    (hc i).hasFDerivAt.smul ((ContinuousLinearMap.compL ℝ E ℝ ℂ
      Complex.ofRealCLM).hasFDerivAt.comp x₀ (hd i).hasFDerivAt)
  rw [h1.fderiv]
  simp [add_comm]

/-- The sum of the derivatives along the Hamiltonian fields in terms of the one-form. -/
theorem two_mul_sum_fderiv [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm ℝ E}
    (hB : B.Nondegenerate) (hs : ∀ v w, B v w = -B w v) (b : Basis κ ℝ E) {X : ι → E}
    (hc : ∀ i, DifferentiableAt ℝ (c i) x₀) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x₀)
    (hX : ∀ i v, B (X i) v = fderiv ℝ (h i) x₀ v) :
    2 * ∑ i, fderiv ℝ (c i) x₀ (X i) =
      ∑ l, (fderiv ℝ (combinedForm c h) x₀ (B.dualBasis hB b l) (b l) -
        fderiv ℝ (combinedForm c h) x₀ (b l) (B.dualBasis hB b l)) := by
  have h1 : ∀ i u v, fderiv ℝ (fderiv ℝ (h i)) x₀ u v = fderiv ℝ (fderiv ℝ (h i)) x₀ v u :=
    fun i => (hh i).isSymmSndFDerivAt (by simp)
  simp only [fderiv_combinedForm hc hh, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := sum_dualBasis hB hs b (fderiv ℝ (c i) x₀).toLinearMap (X i)
  refine h2.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [hX, hX, h1 i (b l)]
  simp

/-- **The divergence of a combination of Hamiltonian fields** depends only on the combination. -/
theorem sum_fderiv_eq_of_eventuallyEq [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v, (∀ w, B v w = 0) → v = 0) (hs : ∀ v w, B v w = -B w v) {X : ι → E}
    (hc : ∀ i, DifferentiableAt ℝ (c i) x₀) (hh : ∀ i, ContDiffAt ℝ 2 (h i) x₀)
    (hX : ∀ i v, B (X i) v = fderiv ℝ (h i) x₀ v) {c' : ι' → E → ℂ} {h' : ι' → E → ℝ} {X' : ι' → E}
    (hc' : ∀ i, DifferentiableAt ℝ (c' i) x₀) (hh' : ∀ i, ContDiffAt ℝ 2 (h' i) x₀)
    (hX' : ∀ i v, B (X' i) v = fderiv ℝ (h' i) x₀ v)
    (he : combinedForm c h =ᶠ[𝓝 x₀] combinedForm c' h') :
    ∑ i, fderiv ℝ (c i) x₀ (X i) = ∑ i, fderiv ℝ (c' i) x₀ (X' i) := by
  classical
  have hB' : LinearMap.BilinForm.Nondegenerate B.toLinearMap₁₂ :=
    ⟨hB, fun v hv => hB v fun w => (hs v w).trans (neg_eq_zero.2 (hv w))⟩
  have h1 := two_mul_sum_fderiv hB' hs (finBasis ℝ E) hc hh hX
  rw [he.fderiv_eq, ← two_mul_sum_fderiv hB' hs (finBasis ℝ E) hc' hh' hX'] at h1
  exact mul_left_cancel₀ two_ne_zero h1

end FurtherNotions.HitchinFormula

end
