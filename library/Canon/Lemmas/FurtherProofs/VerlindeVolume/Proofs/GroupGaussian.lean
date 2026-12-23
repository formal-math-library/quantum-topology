/-
The Gaussian integral of the trace form over a real Lie algebra of skew-Hermitian matrices.
-/
import Canon.Lemmas.FurtherProofs.VerlindeVolume.GramDet
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Gaussian
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.TraceForm

/-!
# The Gaussian integral over the Lie algebra

## Main results

* `FurtherProofs.VerlindeVolume.exists_integral_exp_neg_traceNorm`: the integral in terms of the
  Gram determinant of the trace form on the complexification.
-/

open Module MeasureTheory Matrix
open scoped TensorProduct Real Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.VerlindeVolume

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : Type*} [Fintype n] [DecidableEq n]
  {f : V →ₗ[ℝ] Matrix n n ℂ} {ν : Type*} [Fintype ν] [DecidableEq ν] (b : Basis ν ℝ V)

/-- **The Gaussian integral of the trace form** of an injective real linear map to the
skew-Hermitian matrices: its square is `π ^ d` over the Gram determinant of the negative of the
trace form of the complexification. -/
theorem exists_integral_exp_neg_traceNorm (hskew : ∀ x, (f x)ᴴ = -f x)
    (hinj : Function.Injective f) {Φ : ℂ ⊗[ℝ] V →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : ∀ x, Φ (1 ⊗ₜ x) = f x) :
    ∃ D : ℝ, 0 < D ∧ (-LinearMap.BilinForm.toMatrix (b.baseChange ℂ) (matrixForm Φ)).det = (D : ℂ) ∧
      ∫ v : ν → ℝ, Real.exp (-traceNorm (f (b.equivFun.symm v))) =
        √π ^ Fintype.card ν / √D := by
  let M : Matrix ν ν ℝ := Matrix.of fun i k =>
    -((f (b i) * f (b k)).trace.re / ((Fintype.card n : ℝ) + 1))
  have hreal : ∀ x y, ((f x * f y).trace.re : ℂ) = (f x * f y).trace := fun x y => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hskew, hskew, neg_mul_neg,
      trace_mul_comm]
  have hquad : ∀ v : ν → ℝ, v ⬝ᵥ M *ᵥ v = traceNorm (f (b.equivFun.symm v)) := fun v => by
    rw [b.equivFun_symm_apply, traceNorm, map_sum, sq, Finset.sum_mul, trace_sum, Complex.re_sum]
    simp only [dotProduct, mulVec, M, Matrix.of_apply, Finset.mul_sum, map_smul]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_sum, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    ring
  have hM : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i k => ?_) fun v hv => ?_
    · simp only [M, of_apply, star_trivial]
      rw [trace_mul_comm]
    · rw [star_trivial, hquad]
      refine traceNorm_pos (hskew _) fun h0 => hv ?_
      exact b.equivFun.symm.map_eq_zero_iff.1 (hinj (h0.trans (map_zero f).symm))
  have hMC : -LinearMap.BilinForm.toMatrix (b.baseChange ℂ) (matrixForm Φ) =
      M.map (Complex.ofReal) := by
    ext i k
    simp only [Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply,
      matrixForm_apply, hΦ, M, map_apply, of_apply]
    push_cast
    rw [hreal]
    ring
  refine ⟨M.det, hM.det_pos, ?_, ?_⟩
  · rw [hMC]
    exact (RingHom.map_det Complex.ofRealHom M).symm
  · simp only [← hquad]
    exact integral_exp_neg_posDef hM

end FurtherProofs.VerlindeVolume

end
