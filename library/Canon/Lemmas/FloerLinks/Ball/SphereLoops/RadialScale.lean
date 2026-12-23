/-
Motions of space that scale the points along their rays.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial scaling

Scaling the points by a positive factor that does not fall along rays is an injective immersion of
space.  The factor that is `ε` where a function `N` is at most one and `1` where it is at least
`1 + η` is such a factor as soon as `N` does not fall along rays where it is above one.

## Main definitions

* `FloerLinks.SphereLoops.scaleFactor`: the factor.
* `FloerLinks.SphereLoops.radialMotion`: the motion from the identity to the scaling.
-/

open scoped ContDiff
open Function Real

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable (ε η : ℝ) (N : E₃ → ℝ)

/-- At time one the factor `ε` where `N ≤ 1`, rising to `1` where `1 + η ≤ N`; `1` at time zero. -/
def scaleFactor (s : ℝ) (x : E₃) : ℝ :=
  1 - smoothTransition s * ((1 - ε) * (1 - smoothTransition ((N x - 1) / η)))

variable {ε η N}

theorem scaleFactor_one (x : E₃) :
    scaleFactor ε η N 1 x = 1 - (1 - ε) * (1 - smoothTransition ((N x - 1) / η)) := by
  simp [scaleFactor, smoothTransition.one]

theorem scaleFactor_one_of_le (hη : 0 < η) {x : E₃} (hx : N x ≤ 1) :
    scaleFactor ε η N 1 x = ε := by
  rw [scaleFactor_one,
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
  ring

theorem scaleFactor_one_of_ge (hη : 0 < η) {x : E₃} (hx : 1 + η ≤ N x) :
    scaleFactor ε η N 1 x = 1 := by
  rw [scaleFactor_one, smoothTransition.one_of_one_le ((le_div_iff₀ hη).2 (by linarith))]
  ring

theorem contDiff_scaleFactor (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ fun p : ℝ × E₃ => scaleFactor ε η N p.1 p.2 :=
  contDiff_const.sub ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_const.mul
    (contDiff_const.sub (smoothTransition.contDiff.comp
      (((hN.comp contDiff_snd).sub contDiff_const).div_const η)))))

theorem scaleFactor_pos (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) (x : E₃) :
    0 < scaleFactor ε η N s x := by
  have h₁ : smoothTransition s * ((1 - ε) * (1 - smoothTransition ((N x - 1) / η))) ≤
      1 * ((1 - ε) * 1) :=
    mul_le_mul (smoothTransition.le_one s)
      (mul_le_mul_of_nonneg_left (by linarith [smoothTransition.nonneg ((N x - 1) / η)])
        (by linarith))
      (mul_nonneg (by linarith) (by linarith [smoothTransition.le_one ((N x - 1) / η)]))
      zero_le_one
  unfold scaleFactor
  linarith

/-- The factor does not fall along rays. -/
theorem fderiv_scaleFactor_nonneg (hN : ContDiff ℝ ∞ N) (hη : 0 < η) (hε1 : ε ≤ 1)
    (hNx : ∀ x, 1 < N x → 0 ≤ fderiv ℝ N x x) (s : ℝ) (x : E₃) :
    0 ≤ fderiv ℝ (scaleFactor ε η N s) x x := by
  have hT : HasDerivAt smoothTransition (deriv smoothTransition ((N x - 1) / η))
      ((N x - 1) / η) :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.hasDerivAt
  have hd : HasFDerivAt (fun y => (N y - 1) / η) (η⁻¹ • fderiv ℝ N x) x := by
    simp only [div_eq_inv_mul]
    exact (((hN.differentiable (by simp)) x).hasFDerivAt.sub_const 1).const_mul η⁻¹
  have h := (((((hT.comp_hasFDerivAt x hd).const_sub 1).const_mul (1 - ε)).const_mul
    (smoothTransition s)).const_sub 1)
  rw [show scaleFactor ε η N s = fun y =>
    1 - smoothTransition s * ((1 - ε) * (1 - smoothTransition ((N y - 1) / η))) from rfl]
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  rcases le_or_gt (N x) 1 with hle | hlt
  · have h0 : deriv smoothTransition ((N x - 1) / η) = 0 := by
      refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u => ?_)
      rw [smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
      exact smoothTransition.nonneg u
    simp [h0]
  · have h1 : 0 ≤ deriv smoothTransition ((N x - 1) / η) * (η⁻¹ * fderiv ℝ N x x) :=
      mul_nonneg smoothTransition.monotone.deriv_nonneg
        (mul_nonneg (inv_nonneg.2 hη.le) (hNx x hlt))
    have h2 : 0 ≤ smoothTransition s * (1 - ε) :=
      mul_nonneg (smoothTransition.nonneg s) (by linarith)
    nlinarith [mul_nonneg h2 h1]

variable (hN : ContDiff ℝ ∞ N) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hNx : ∀ x, 1 < N x → 0 ≤ fderiv ℝ N x x)

/-- The motion that scales the points by the factor. -/
def radialMotion : Lasagna.SpaceMotion ℝ where
  toFun s x := scaleFactor ε η N s x • x
  contDiff' := (contDiff_scaleFactor hN).smul contDiff_snd
  injective' s := by
    intro x y h
    let S : E₃ → ℝ := scaleFactor ε η N s
    have hS : ∀ z, 0 < S z := scaleFactor_pos hε hε1 s
    obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ y = c • x := ⟨S x / S y, div_pos (hS x) (hS y), by
      rw [div_eq_inv_mul, mul_smul]
      exact ((inv_smul_eq_iff₀ (hS y).ne').2 h).symm⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hmono : StrictMonoOn (fun r : ℝ => r * S (r • x)) (Set.Ioi 0) := by
      have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r * S (r • x))
          (1 * S (r • x) + r * fderiv ℝ S (r • x) x) r := fun r => by
        have h₁ : HasDerivAt (fun r : ℝ => r • x) x r := by
          simpa using (hasDerivAt_id r).smul_const x
        have hS' : ContDiff ℝ ∞ S :=
          (contDiff_scaleFactor (ε := ε) (η := η) hN).comp (contDiff_const.prodMk contDiff_id)
        have hfd : HasFDerivAt S (fderiv ℝ S (r • x)) (r • x) :=
          (hS'.differentiable (by simp) (r • x)).hasFDerivAt
        exact (hasDerivAt_id r).mul (hfd.comp_hasDerivAt_of_eq r h₁ rfl)
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun r _ => (hd r).continuousAt.continuousWithinAt) fun r hr => ?_
      rw [(hd r).deriv, one_mul]
      have := fderiv_scaleFactor_nonneg hN hη hε1 hNx s (r • x)
      rw [map_smul, smul_eq_mul] at this
      linarith [hS (r • x)]
    have e : (S (c • x) * c) • x = S x • x := by
      rw [mul_smul]
      exact h.symm
    have e' : c * S (c • x) = 1 * S ((1 : ℝ) • x) := by
      rw [one_smul, one_mul, mul_comm]
      exact smul_left_injective ℝ hx e
    rw [hmono.injOn hc (Set.mem_Ioi.2 zero_lt_one) e', one_smul]
  fderiv_injective' s x := by
    let S : E₃ → ℝ := scaleFactor ε η N s
    have hd : DifferentiableAt ℝ S x := ((contDiff_scaleFactor (ε := ε) (η := η) hN).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    rw [show (fun y => scaleFactor ε η N s y • y) = fun y => S y • id y from rfl,
      fderiv_fun_smul hd differentiableAt_id, injective_iff_map_eq_zero]
    intro v hv
    simp only [fderiv_id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id] at hv
    have hS : 0 < S x := scaleFactor_pos hε hε1 s x
    obtain ⟨l, rfl⟩ : ∃ l : ℝ, v = l • x := by
      refine ⟨-(fderiv ℝ S x v / S x), ?_⟩
      rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg,
        ← eq_neg_of_add_eq_zero_left hv, inv_smul_smul₀ hS.ne']
    rw [map_smul, smul_eq_mul, smul_smul, ← add_smul, smul_eq_zero] at hv
    rcases hv with hl | hx
    · have := fderiv_scaleFactor_nonneg hN hη hε1 hNx s x
      rw [mul_comm (S x), ← mul_add, mul_eq_zero] at hl
      rcases hl with hl | hl
      · rw [hl, zero_smul]
      · linarith
    · rw [hx, smul_zero]

theorem radialMotion_apply (s : ℝ) (x : E₃) :
    (radialMotion hN hη hε hε1 hNx).toFun s x = scaleFactor ε η N s x • x := rfl

theorem radialMotion_zero (x : E₃) : (radialMotion hN hη hε hε1 hNx).toFun 0 x = x := by
  simp [radialMotion_apply, scaleFactor, smoothTransition.zero]

end FloerLinks.SphereLoops

end
