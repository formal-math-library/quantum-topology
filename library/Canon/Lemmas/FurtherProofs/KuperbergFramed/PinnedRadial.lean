/-
The combing of a pinned framing is nowhere radial near the start of the fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StartSetPath

/-!
# The combing near the start of a fan

The first vector of a framing has the form of a presented framing on one side of a Heegaard surface.
In the ball of the chart in which the fan starts its projection to the surface turns around the
centre: it never has the direction of the ray from the centre, or the opposite one.

## Main results

* `FurtherProofs.KuperbergFramed.IsSidePinned.ne_radial`: the first vector is no sum of a normal
  vector and of a radial one.
* `FurtherProofs.KuperbergFramed.IsSidePinned.ne_add`: the same for other vectors.
-/

open Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- In the ball in which the fan starts the model field is radial at the centre only. -/
theorem eq_center_of_modelCombing_radial {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v : VecThree}
    (hv : v ∈ startBall σ) (hv2 : v 2 = 0)
    (h : modelCombing v 0 * (v 1 - σ / 2) = modelCombing v 1 * v 0) : v = !₂[0, σ / 2, 0] := by
  have hn : dist v !₂[0, σ / 2, 0] ≤ 1 / 2 := hv
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)] at hn
  simp only [modelCombing, hv2, Real.dist_eq, sq_abs, PiLp.toLp_apply, Matrix.cons_val] at h hn
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : (v 0 ^ 2 + (v 1 - σ / 2) ^ 2) * (σ + (v 1 - σ / 2)) = 0 := by
    linear_combination h - (v 1 - σ / 2) / 4 * hσ2
  have h2 : σ + (v 1 - σ / 2) ≠ 0 := fun h2 => by
    have h3 : (v 1 - σ / 2) ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_right h2, neg_sq, hσ2]
    nlinarith [sq_nonneg (v 0)]
  have h3 := (mul_eq_zero.1 h1).resolve_right h2
  have h4 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - σ / 2)]
  have h5 : v 1 - σ / 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - σ / 2)]
  ext i
  fin_cases i
  exacts [h4, sub_eq_zero.1 h5, hv2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- In the ball in which the fan starts the first vector of a pinned framing is on the surface no
sum of a normal vector and of one whose horizontal part is not parallel to that of the model. The
surface may be given by another function. -/
theorem IsSidePinned.ne_add (hF : IsSidePinned h σ γ χ δ F) {k : M → ℝ}
    (hχ : IsSurfaceChart o k χ) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {v r : VecThree}
    (hv : v ∈ startBall σ) (hv2 : v 2 = 0)
    (hr : modelCombing v 0 * r 1 ≠ modelCombing v 1 * r 0) (a b : ℝ) :
    a • gradVec F k (χ v) + b • ((F (χ v)).symm (mfderiv (𝓡 3) (𝓡 3) χ v r) : VecThree) ≠
      EuclideanSpace.single 0 1 := by
  intro he
  obtain ⟨c, hc, hFc⟩ := hF.model v hv
  obtain ⟨A, hA, -⟩ := hχ.2.2.1 v
  let L : VecThree →ₗ[ℝ] VecThree :=
    (F (χ v)).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) (𝓡 3) χ v).toLinearMap
  have hL (w : VecThree) : L w = ∑ j, w j • frameColumn F χ j v := symm_mfderiv_eq_sum v w
  have hm : (EuclideanSpace.single 0 1 : VecThree) = c • L (modelCombing v) := by
    rw [hL, ← symm_mfderiv_eq_sum, ← map_smul, ← hFc, LinearEquiv.symm_apply_apply]
  -- the difference of the two horizontal parts
  let n : VecThree := !₂[c * modelCombing v 0 - b * r 0, c * modelCombing v 1 - b * r 1, 0]
  have hn : L n =
      a • gradVec F k (χ v) - (c * modelCombing v 2 - b * r 2) • frameColumn F χ 2 v := by
    change a • gradVec F k (χ v) + b • L r = _ at he
    rw [hm, hL, hL] at he
    rw [hL]
    simp only [Fin.sum_univ_three, n, Matrix.cons_val] at he ⊢
    linear_combination (norm := module) -he
  have hn0 : L n = 0 := by
    have h1 (j : Fin 3) (hj : j ≠ 2) : inner ℝ (L n) (frameColumn F χ j v) = 0 := by
      have h2 := sum_frameColumn_mul_frameGradient (F := F) hk hχ hv2 hj
      have h3 : inner ℝ (frameColumn F χ 2 v) (frameColumn F χ j v) = 0 := hF.vertical v hv hv2 j hj
      have h4 : inner ℝ (gradVec F k (χ v)) (frameColumn F χ j v) = 0 := by
        simpa [PiLp.inner_apply, gradVec_apply] using h2
      rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h3, h4]
      simp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 2 [hL]
    rw [Fin.sum_univ_three, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, h1 0 (by decide), h1 1 (by decide)]
    simp [n]
  have h0 : n = 0 := A.map_eq_zero_iff.1 ((hA n).trans ((F (χ v)).symm.map_eq_zero_iff.1 hn0))
  have e0 : c * modelCombing v 0 - b * r 0 = 0 := congrArg (· 0) h0
  have e1 : c * modelCombing v 1 - b * r 1 = 0 := congrArg (· 1) h0
  exact hr (mul_left_cancel₀ hc.ne' (by linear_combination r 1 * e0 - r 0 * e1))

/-- **The first vector of a pinned framing is nowhere radial** in the ball in which the fan starts:
on the surface, outside the centre, it is no sum of a normal vector and of one along the ray from
the centre. -/
theorem IsSidePinned.ne_radial (hσ : σ = 1 ∨ σ = -1) (hF : IsSidePinned h σ γ χ δ F)
    (hχ : IsSurfaceChart o h χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {v : VecThree}
    (hv : v ∈ startBall σ) (hv2 : v 2 = 0) (hvc : v ≠ !₂[0, σ / 2, 0]) (a b : ℝ) :
    a • gradVec F h (χ v) + b • ((F (χ v)).symm (mfderiv (𝓡 3) (𝓡 3) χ v
      (v - !₂[0, σ / 2, 0] : VecThree)) : VecThree) ≠ EuclideanSpace.single 0 1 :=
  hF.ne_add hχ hh hv hv2 (fun h => hvc (eq_center_of_modelCombing_radial hσ hv hv2 (by
    simpa using h))) a b

end FurtherProofs.KuperbergFramed
