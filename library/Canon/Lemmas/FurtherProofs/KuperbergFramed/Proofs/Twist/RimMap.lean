/-
The surface around a disc, parametrised by the plane.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Place
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Rim

/-!
# The surface around a disc

In a twist chart the surface is a cylinder. It is parametrised by the plane, so that the real line
runs around the circle which bounds the disc, and the upper half plane lies on the left of it.

## Main definitions

* `FurtherProofs.KuperbergFramed.rimMap`: the parametrisation.

## Main results

* `FurtherProofs.KuperbergFramed.mfderiv_rimMap`: its differential in the charts of the surface.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The height of the point on the cylinder. -/
theorem cylinderCoord_rim (τ t : ℝ) :
    cylinderCoord τ !₂[0, t, 0] = !₂[Real.cos τ, Real.sin τ, t] := by
  simp [cylinderCoord]

/-- The derivative of the parametrisation of the cylinder. -/
def rimSlope (z : ℂ) : ℂ →L[ℝ] VecThree :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => cylinderSlope z.re !₂[0, z.im - 2, 0] !₂[w.re, w.im, 0]
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        rw [← map_smul]
        congr 1
        ext i
        fin_cases i <;> simp }

/-- It is the derivative. -/
theorem hasFDerivAt_rim (z : ℂ) :
    HasFDerivAt (fun z : ℂ => cylinderCoord z.re !₂[0, z.im - 2, 0]) (rimSlope z) z := by
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  simp only [cylinderCoord_rim]
  fin_cases i
  · refine hr.cos.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [rimSlope, cylinderSlope_apply, mul_comm]
  · refine hr.sin.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [rimSlope, cylinderSlope_apply, mul_comm]
  · refine (hi.sub_const 2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [rimSlope, cylinderSlope_apply]

/-- The parametrisation of the cylinder is smooth. -/
theorem contDiff_rim : ContDiff ℝ ∞ fun z : ℂ => cylinderCoord z.re !₂[0, z.im - 2, 0] := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  simp only [cylinderCoord_rim]
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hr.cos, hr.sin, hi.sub contDiff_const]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The surface around the disc**: the real line runs around the circle which bounds the disc. -/
def rimMap (E : VecThree → M) (z : ℂ) : M := E (cylinderCoord z.re !₂[0, z.im - 2, 0])

variable {E : VecThree → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The point of the parametrisation in the twist chart. -/
theorem rimMap_apply (E : VecThree → M) (z : ℂ) :
    rimMap E z = E !₂[Real.cos z.re, Real.sin z.re, z.im - 2] := by
  rw [rimMap, cylinderCoord_rim]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The parametrisation is periodic. -/
theorem rimMap_add_two_pi (E : VecThree → M) (z : ℂ) :
    rimMap E (z + (2 * π : ℝ)) = rimMap E z := by
  rw [rimMap_apply, rimMap_apply]
  simp

/-- The parametrisation is smooth. -/
theorem contMDiff_rimMap (hE : ContMDiff (𝓡 3) (𝓡 3) ∞ E) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (rimMap E) :=
  hE.comp contDiff_rim.contMDiff

/-- **The differential of the parametrisation** in the charts of the surface. -/
theorem mfderiv_rimMap (hE : ContMDiff (𝓡 3) (𝓡 3) ∞ E) (z w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (rimMap E) z w = mfderiv (𝓡 3) (𝓡 3)
      (fun u => E (cylinderCoord z.re u)) !₂[0, z.im - 2, 0] !₂[w.re, w.im, 0] := by
  have h1 := (hE.mdifferentiableAt (x := cylinderCoord z.re !₂[0, z.im - 2, 0])
    (by simp)).hasMFDerivAt
  have h2 := (h1.comp z (hasFDerivAt_rim z).hasMFDerivAt).mfderiv
  have h3 := (h1.comp (!₂[0, z.im - 2, 0] : VecThree)
    (hasFDerivAt_cylinderCoord z.re _).hasMFDerivAt).mfderiv
  refine (congrArg (fun L : ℂ →L[ℝ] VecThree => L w) h2).trans ?_
  exact (congrArg (fun L : VecThree →L[ℝ] VecThree => L !₂[w.re, w.im, 0]) h3).symm

/-- The factor between the normal and a tangent vector, both seen from the combing. -/
def turnFactor (N V : VecThree) : ℂ :=
  conj (lastTwo V) + V 0 * (conj (lastTwo N) / ((1 - N 0 : ℝ) : ℂ))

/-- The factor is continuous. -/
theorem continuousAt_turnFactor {x : VecThree × VecThree} (hx : x.1 0 ≠ 1) :
    ContinuousAt (fun q : VecThree × VecThree => turnFactor q.1 q.2) x := by
  have h1 : ∀ {f : VecThree × VecThree → VecThree}, Continuous f →
      Continuous fun q => ((f q 0 : ℝ) : ℂ) := fun hf =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hf)
  have h2 : Continuous fun v : VecThree => conj (lastTwo v) :=
    Complex.continuous_conj.comp continuous_lastTwo
  simp only [turnFactor, Complex.ofReal_sub, Complex.ofReal_one]
  exact (h2.comp continuous_snd).continuousAt.add ((h1 continuous_snd).continuousAt.mul
    ((h2.comp continuous_fst).continuousAt.div
      (continuous_const.sub (h1 continuous_fst)).continuousAt (sub_ne_zero.2 fun h0 =>
        hx (Complex.ofReal_injective (h0.symm.trans Complex.ofReal_one.symm)))))

/-- The product of the normal and the factor. -/
theorem lastTwo_mul_turnFactor {N V : VecThree} (hN : ‖N‖ = 1) (h1 : N 0 ≠ 1)
    (hV : V 0 * N 0 + V 1 * N 1 + V 2 * N 2 = 0) :
    lastTwo N * turnFactor N V = ⟨V 0, V 1 * N 2 - V 2 * N 1⟩ := by
  have h2 := TranslationFilling.norm_sq_three N
  rw [hN, one_pow] at h2
  have h3 : ((1 - N 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h1.symm)
  have h4 : lastTwo N * (conj (lastTwo N) / ((1 - N 0 : ℝ) : ℂ)) = ((1 + N 0 : ℝ) : ℂ) := by
    rw [mul_div_assoc', div_eq_iff h3, ← Complex.ofReal_mul, Complex.mul_conj, Complex.ofReal_inj,
      lastTwo, Complex.normSq_mk]
    linear_combination -h2
  rw [turnFactor, mul_add, mul_left_comm, h4]
  apply Complex.ext
  · simp [lastTwo]
    linear_combination hV
  · simp [lastTwo]
    ring

/-- **A tangent vector and the normal**, both seen from the combing. -/
theorem turnVector_eq_mul {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {p : M}
    (hN : gradVec F h p ≠ 0) (h1 : unitNormal F h p 0 ≠ 1) {v : TangentSpace (𝓡 3) p}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) :
    turnVector F h p v =
      lastTwo (gradVec F h p) * turnFactor (unitNormal F h p) ((F p).symm v) := by
  have hm := norm_gradVec F h p
  have hi : ∀ i, frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i := fun i => by
    rw [← gradVec_apply]
    conv_lhs => rw [← norm_smul_unitNormal hN]
    rfl
  have h2 : lastTwo (gradVec F h p) = (‖gradVec F h p‖ : ℝ) * lastTwo (unitNormal F h p) := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      exact hi 1
    · rw [Complex.im_ofReal_mul]
      exact hi 2
  have h3 : (F p).symm v 0 * unitNormal F h p 0 + (F p).symm v 1 * unitNormal F h p 1 +
      (F p).symm v 2 * unitNormal F h p 2 = 0 := by
    have h4 : ∑ i, (F p).symm v i * frameGradient F h p i = 0 :=
      (mfderiv_eq_sum_frameGradient F h p v).symm.trans hv
    rw [Fin.sum_univ_three, hi, hi, hi] at h4
    refine (mul_eq_zero.1 (?_ : ‖gradVec F h p‖ * _ = 0)).resolve_left (norm_ne_zero_iff.2 hN)
    linear_combination h4
  rw [h2, mul_assoc, lastTwo_mul_turnFactor (norm_unitNormal hN) h1 h3, turnVector, ← hm, hi, hi]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, mul_comm]
  · rw [Complex.im_ofReal_mul]
    ring

end FurtherProofs.KuperbergFramed

end
