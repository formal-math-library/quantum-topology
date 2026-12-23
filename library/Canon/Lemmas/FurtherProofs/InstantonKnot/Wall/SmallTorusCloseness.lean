/-
Anti-self-dual connections over the product with a smaller torus are close to reducible ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Closeness
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# Connections over the product with a smaller torus

The components of a connection in the frame of the smaller torus are those over the wall, scaled
along the torus by a number between one and two.  So connections close to reducible ones are so in
both frames.

## Main result

* `FurtherProofs.InstantonKnot.exists_norm_sub_wallForm_le`: anti-self-dual connections over a
  slightly smaller torus are close to reducible ones.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One-forms along the frames of the other metric. -/
private theorem components_wallStretch (r : ℝ)
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) (i : Fin 4) :
    (wallStretch r).components a x i = ![1, 1, exp r, exp r] i • a x i := by
  have h : (wallStretch r).toFun x = Matrix.diagonal ![1, 1, exp r, exp r] := rfl
  simp [MetricFrame.Stretch.components_apply, h, Matrix.diagonal_apply, ite_smul]

/-- **Anti-self-dual connections over almost equal areas** are close to reducible ones. -/
theorem exists_norm_sub_wallForm_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r < δ,
    ∀ A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace,
      (wallLine r).toQuaternionBundle.IsSolution 0 A →
      ∃ θ, ∃ g ∈ (wallLine r).toQuaternionBundle.gaugeGroup,
        ∀ x, ‖(wallLine r).toQuaternionBundle.gaugeTransform g A x - wallForm θ x‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_norm_gaugeTransform_sub_wallForm_le (half_pos hε)
  refine ⟨min δ (log 2), lt_min hδ (log_pos one_lt_two), fun r hr A hA => ?_⟩
  obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hr
  replace hr2 := (lt_log_iff_exp_lt two_pos).1 hr2
  suffices h0 : ∀ F : QuaternionBundle (wallMetric r), F = wallBundle.stretch (wallStretch r) →
      F.IsSolution 0 A → ∃ θ, ∃ g ∈ F.gaugeGroup,
        ∀ x, ‖F.gaugeTransform g A x - wallForm θ x‖ ≤ ε from
    h0 _ (LineBundle.toQuaternionBundle_stretch (T := wallFrame) _ _) hA
  rintro _ rfl hA
  obtain ⟨B, rfl⟩ : ∃ B, (wallStretch r).components B = A :=
    ⟨_, (wallStretch r).components_components_inv A⟩
  have h1 := (wallBundle.isConnection_components (wallStretch r)).1 hA.isConnection
  have h2 : wallBundle.theory.equation (wallStretch r) B = 0 := funext fun x =>
    PiLp.ext (Fin.cases rfl fun i => (add_zero _).symm.trans (hA.selfDualCurvature_add i x))
  have h3 := one_le_exp (nonneg_of_equation h1 h2)
  obtain ⟨θ, g, hg, h4⟩ := h r hr1 B h1 h2
  refine ⟨exp r • θ, g, hg, fun x => ?_⟩
  have h5 (i : Fin 4) : ‖((wallBundle.stretch (wallStretch r)).gaugeTransform g
      ((wallStretch r).components B) x - wallForm (exp r • θ) x) i‖ ^ 2 ≤
        exp r ^ 2 * ‖(wallBundle.gaugeTransform g B x - wallForm θ x) i‖ ^ 2 := by
    have h6 : wallForm (exp r • θ) x i = ![1, 1, exp r, exp r] i • wallForm θ x i := by
      fin_cases i
      · exact (smul_zero _).symm
      · exact (smul_zero _).symm
      all_goals exact Quaternion.ext _ _ (mul_zero _).symm rfl (mul_zero _).symm (mul_zero _).symm
    have h7 : ‖![1, 1, exp r, exp r] i‖ ≤ exp r := by fin_cases i <;> simp [h3]
    rw [wallBundle.gaugeTransform_components, PiLp.sub_apply, PiLp.sub_apply,
      components_wallStretch, h6, ← smul_sub, norm_smul, mul_pow]
    gcongr
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2, ← mul_pow] at h6
  refine (abs_le_of_sq_le_sq' h6 (by positivity)).2.trans ?_
  nlinarith [h4 x, norm_nonneg (wallBundle.gaugeTransform g B x - wallForm θ x)]

end FurtherProofs.InstantonKnot

end
