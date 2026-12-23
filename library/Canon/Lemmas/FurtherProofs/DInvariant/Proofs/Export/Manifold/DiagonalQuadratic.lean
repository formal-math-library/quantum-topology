import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Diagonal quadratic functions and sign changes

Critical points, indices and gradient fields of `∑ wᵢ xᵢ²` on a Euclidean space, and the sign of
a real function whose derivative is positive at each of its zeros.

## Main results

* `FurtherProofs.DInvariant.Export.Manifold.DiagQuadratic.morseIndexB_quad`: the index is the
  number of negative weights; -/

open Filter Set QuadraticForm

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Export.Manifold

namespace DiagQuadratic

variable {n : ℕ} (w : Fin n → ℝ)

/-- The bilinear form `(u, v) ↦ ∑ wᵢ uᵢ vᵢ`. -/
def form : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i, w i • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- The function `∑ wᵢ xᵢ²`. -/
def quad (x : EuclideanSpace ℝ (Fin n)) : ℝ := form w x x

theorem form_apply (u v : EuclideanSpace ℝ (Fin n)) : form w u v = ∑ i, w i * (u i * v i) := by
  simp [form, EuclideanSpace.proj]

theorem quad_apply (x : EuclideanSpace ℝ (Fin n)) : quad w x = ∑ i, w i * x i ^ 2 := by
  simp [quad, form_apply, sq]

theorem contDiff_quad : ContDiff ℝ ∞ (quad w) := (form w).contDiff.clm_apply contDiff_id

theorem contMDiff_quad : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (quad w) := (contDiff_quad w).contMDiff

theorem fderiv_quad_apply (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (quad w) x v = ∑ i, 2 * w i * x i * v i := by
  rw [show quad w = fun v => form w v v from rfl, SecondDerivative.fderiv_bilin_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply, form_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isCriticalPoint_quad_iff (hw : ∀ i, w i ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    _root_.Manifold.IsCriticalPoint (𝓡 n) (quad w) x ↔ x = 0 := by
  rw [_root_.Manifold.isCriticalPoint_iff_fderiv]
  refine ⟨fun h => ?_, fun h => ⟨(contDiff_quad w).differentiable (by simp) _, ?_⟩⟩
  · ext i
    have hi := DFunLike.congr_fun h.2 (EuclideanSpace.single i 1)
    rw [fderiv_quad_apply] at hi
    simpa [hw i] using hi
  · ext v
    simp [h, fderiv_quad_apply]

theorem isNondegenerateCriticalPointB_quad (hw : ∀ i, w i ≠ 0) :
    _root_.Manifold.IsNondegenerateCriticalPointB (𝓡 n) (quad w) 0 := by
  rw [_root_.Manifold.isNondegenerateCriticalPoint_iff_fderiv,
    ← _root_.Manifold.isCriticalPoint_iff_fderiv, isCriticalPoint_quad_iff w hw]
  refine ⟨rfl, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (by ext i; simpa using h i)
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  rw [show quad w = fun v => form w v v from rfl, SecondDerivative.fderiv_fderiv_bilin_self]
  simp [form_apply, hi, hw i]

theorem morseIndexB_quad (x : EuclideanSpace ℝ (Fin n)) :
    _root_.Manifold.morseIndexB (𝓡 n) (quad w) x = {i | w i < 0}.ncard := by
  rw [show quad w = fun v => form w v v from rfl, _root_.Manifold.morseIndex_bilin_self]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (form w + (form w).flip).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ fun i => 2 * w i) := by
    refine ⟨⟨WithLp.linearEquiv 2 ℝ (Fin n → ℝ), fun p => ?_⟩⟩
    simp [form_apply, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  congr 1
  ext i
  constructor <;> intro h <;> simp only [Set.mem_ofPred_eq] at h ⊢ <;> linarith

end DiagQuadratic

end FurtherProofs.DInvariant.Export.Manifold
