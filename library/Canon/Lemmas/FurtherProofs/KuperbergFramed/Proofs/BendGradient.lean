/-
The bent surface and curves on it in the framing of a bend.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Diagram
import Canon.Lemmas.Lasagna.Twist.Winding.SameSigns
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BendFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentSurface
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# The gradient of a bent surface

## Main results

* `exists_frameGradient_bend`: the gradient of the bent surface in the framing of a bend.
-/

open Set Filter Metric Kuperberg Manifold
open Canon.BirthModel (Space height cutoff coeff)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Near the origin the height of the bend is a polynomial. -/
theorem height_eq_of_norm_le {p : Space} (hp : ‖p‖ ≤ 3) :
    height 1 (-1) 0 p = p 0 ^ 3 / 3 - p 0 + p 1 ^ 2 - p 2 ^ 2 := by
  have h : cutoff p = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg p])
  rw [height, coeff, h]
  ring

/-- The differential of this polynomial. -/
theorem hasFDerivAt_height {p : Space} (hp : ‖p‖ < 3) :
    ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (height 1 (-1) 0) L p ∧
      ∀ v, L v = (p 0 ^ 2 - 1) * v 0 + 2 * p 1 * v 1 - 2 * p 2 * v 2 := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun q : Space => q i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have h := (((((hc 0).pow 3).mul_const (3 : ℝ)⁻¹).sub (hc 0)).add ((hc 1).pow 2)).sub
    ((hc 2).pow 2)
  refine ⟨_, h.congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp] with q hq
    rw [height_eq_of_norm_le hq.le]
    rfl
  · simp
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ}
  {ψ : OpenPartialHomeomorph M Space}

/-- The coordinates of the vector `v` in the frame `(0, cos a, sin a)`, `(0, -sin a, cos a)`,
`(1, 0, 0)`. -/
def bendTurnInv (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos a * v 1 + Real.sin a * v 2, Real.cos a * v 2 - Real.sin a * v 1, v 0]

/-- The vector with these coordinates. -/
theorem bendTurn_bendTurnInv (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    bendTurn a (bendTurnInv a v) = v := by
  have h := Real.sin_sq_add_cos_sq a
  ext i
  fin_cases i
  · rfl
  · show Real.cos a * (Real.cos a * v 1 + Real.sin a * v 2) -
      Real.sin a * (Real.cos a * v 2 - Real.sin a * v 1) = v 1
    linear_combination v 1 * h
  · show Real.sin a * (Real.cos a * v 1 + Real.sin a * v 2) +
      Real.cos a * (Real.cos a * v 2 - Real.sin a * v 1) = v 2
    linear_combination v 2 * h

section Frame

variable (hF : ∀ y ∈ closedBall (0 : Space) 3, ∀ v : EuclideanSpace ℝ (Fin 3),
  F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (bendAngle y) v))
include hF

/-- The coordinates in the framing of a bend. -/
theorem frame_symm_bend {p : Space} (hp : ‖p‖ ≤ 3) (v : EuclideanSpace ℝ (Fin 3)) :
    (F (ψ.symm p)).symm (mfderiv (𝓡 3) (𝓡 3) ψ.symm p v) = bendTurnInv (bendAngle p) v := by
  rw [LinearEquiv.symm_apply_eq, hF p (mem_closedBall_zero_iff.2 hp), bendTurn_bendTurnInv]

/-- **The gradient of the bent surface** in the framing of a bend. -/
theorem exists_frameGradient_bend (hb : IsBentSurface h h' ψ) {p : Space} (hp : ‖p‖ < 3)
    (h0 : height 1 (-1) 0 p = 0) : ∃ r : ℝ, 0 < r ∧
      frameGradient F h' (ψ.symm p) 0 =
        r * (2 * p 1 * Real.cos (bendAngle p) - 2 * p 2 * Real.sin (bendAngle p)) ∧
      frameGradient F h' (ψ.symm p) 1 =
        r * (-2 * p 1 * Real.sin (bendAngle p) - 2 * p 2 * Real.cos (bendAngle p)) ∧
      frameGradient F h' (ψ.symm p) 2 = r * (p 0 ^ 2 - 1) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_height hp
  have hp' : p ∈ ψ.target := hb.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
  have hloc := Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas hp'
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm p := hloc.mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h' (ψ.symm p) :=
    hb.contMDiff_bent.mdifferentiableAt (by simp)
  have hcomp : ∀ v, fderiv ℝ (h' ∘ ψ.symm) p v =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (ψ.symm p) (mfderiv (𝓡 3) (𝓡 3) ψ.symm p v) := fun v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp p hd' hd]
    rfl
  have hz : h' (ψ.symm p) = 0 := by
    rw [← sign_eq_zero_iff, hb.sign_bent p (mem_closedBall_zero_iff.2 (by linarith)), h0, sign_zero]
  obtain ⟨r, hr, hrv⟩ := Lasagna.Winding.exists_pos_smul_fderiv (g := h' ∘ ψ.symm)
    hL.differentiableAt (mdifferentiableAt_iff_differentiableAt.1 (hd'.comp p hd)) h0
    (by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp] with q hq
      have hs := hb.sign_bent q (mem_closedBall_zero_iff.2 (by linarith))
      rcases lt_trichotomy (height 1 (-1) 0 q) 0 with hl | hl | hl
      · rw [sign_neg hl, sign_eq_neg_one_iff] at hs
        exact (Real.sign_of_neg hs).trans (Real.sign_of_neg hl).symm
      · rw [hl, sign_zero, sign_eq_zero_iff] at hs
        exact congrArg Real.sign (hs.trans hl.symm)
      · rw [sign_pos hl, sign_eq_one_iff] at hs
        exact (Real.sign_of_pos hs).trans (Real.sign_of_pos hl).symm)
    (fun h1 => by
      rw [hL.fderiv] at h1
      have e : ∀ v, L v = 0 := fun v => by rw [h1]; rfl
      have e0 := e (EuclideanSpace.single 0 1)
      have e1 := e (EuclideanSpace.single 1 1)
      have e2 := e (EuclideanSpace.single 2 1)
      rw [hLv] at e0 e1 e2
      simp at e0 e1 e2
      rw [height_eq_of_norm_le hp.le, e1, e2] at h0
      have e3 : p 0 ^ 2 = 1 := by linarith
      have e4 : p 0 = 0 := by linear_combination (-3 / 2) * h0 + p 0 / 2 * e3
      norm_num [e4] at e3)
    (fun h1 => by
      refine hb.regular_bent _ hz (ContinuousLinearMap.ext fun u => ?_)
      obtain ⟨v, rfl⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective u
      exact (hcomp v).symm.trans (congrArg (fun A => A v) h1))
  have key : ∀ i, frameGradient F h' (ψ.symm p) i =
      r * L (bendTurn (bendAngle p) (EuclideanSpace.single i 1)) := fun i => by
    rw [frameGradient, hF p (mem_closedBall_zero_iff.2 hp.le), ← hcomp, hrv, hL.fderiv]
  refine ⟨r, hr, ?_, ?_, ?_⟩ <;> rw [key, hLv] <;> simp [bendTurn]

end Frame

end FurtherProofs.KuperbergFramed
