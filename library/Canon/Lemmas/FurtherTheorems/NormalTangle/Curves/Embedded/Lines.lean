/-
Framed curves that move along straight lines.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.HalfLine
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Tangent
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Swing

/-!
# Framed curves that move along straight lines

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_line`: curves that move along straight lines carry
  their framing along.
-/

open Set Function FieldTheoryResults.FramedCurves
open scoped ContDiff Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Curves in the cube that move along straight lines, without double points and without turning
their velocities round, carry the framing along. -/
theorem IsCubeTangle.exists_line (h : IsCubeTangle f e)
    {Θ : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))} (hΘ : ContDiff ℝ ∞ Θ)
    (hc : ∀ w i, f w i + Θ (f w) i ∈ Icc (0 : ℝ) 1)
    (hb : ∀ w, (𝓡∂ 1).IsBoundaryPoint w → Θ (f w) height = 0)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun w => f w + s • Θ (f w))
    (hd : ∀ w, ∃ y, 0 < ⟪y, cross (e w)⟫ ∧
      0 < ⟪y, cross (e w) + fderiv ℝ Θ (f w) (cross (e w))⟫) :
    ∃ e', AreCubeIsotopic f e (fun w => f w + Θ (f w)) e' := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hsI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hf := h.contMDiff.continuous
  have hX : Continuous fun w => cross (e w) := continuous_cross.comp h.continuous
  -- the velocities
  let V : ℝ × W → EuclideanSpace ℝ (Fin (k + 2)) := fun p =>
    cross (e p.2) + Real.smoothTransition p.1 • fderiv ℝ Θ (f p.2) (cross (e p.2))
  have hV : Continuous V := (hX.comp continuous_snd).add ((hs.continuous.comp continuous_fst).smul
    (((hΘ.continuous_fderiv (by simp)).comp (hf.comp continuous_snd)).clm_apply
      (hX.comp continuous_snd)))
  have hpos : ∀ w, ∃ y, 0 < ⟪y, cross (e w)⟫ ∧ ∀ t, 0 < ⟪y, V (t, w)⟫ := fun w => by
    obtain ⟨y, h1, h2⟩ := hd w
    refine ⟨y, h1, fun t => ?_⟩
    simp only [V, inner_add_right, real_inner_smul_right] at h2 ⊢
    obtain ⟨h3, h4⟩ := hsI t
    rcases le_total 0 ⟪y, fderiv ℝ Θ (f w) (cross (e w))⟫ with h5 | h5 <;> nlinarith
  have hX0 : ∀ w, cross (e w) ≠ 0 := fun w => cross_ne_zero (h.linearIndependent w)
  have hV0 : ∀ p, V p ≠ 0 := fun p h0 => by
    obtain ⟨y, -, h2⟩ := hpos p.2
    simpa [h0] using h2 p.1
  let x : W → EuclideanSpace ℝ (Fin (k + 2)) := fun w => ‖cross (e w)‖⁻¹ • cross (e w)
  let y : ℝ × W → EuclideanSpace ℝ (Fin (k + 2)) := fun p => ‖V p‖⁻¹ • V p
  have hx1 : ∀ w, ‖x w‖ = 1 := fun w => norm_smul_inv_norm (𝕜 := ℝ) (hX0 w)
  have hy1 : ∀ p, ‖y p‖ = 1 := fun p => norm_smul_inv_norm (𝕜 := ℝ) (hV0 p)
  have hxy : ∀ p : ℝ × W, 1 + ⟪x p.2, y p⟫ ≠ 0 := fun p h0 => by
    obtain ⟨z, h1, h2⟩ := hpos p.2
    have h3 : x p.2 + y p = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, hx1, hy1]
      linarith
    have h4 := congrArg (⟪z, ·⟫) h3
    simp only [x, y, inner_add_right, real_inner_smul_right, inner_zero_right] at h4
    have h5 := mul_pos (inv_pos.2 (norm_pos_iff.2 (hX0 p.2))) h1
    have h6 := mul_pos (inv_pos.2 (norm_pos_iff.2 (hV0 p))) (h2 p.1)
    exact (add_pos h5 h6).ne' h4
  have hxc : Continuous x := (hX.norm.inv₀ fun w => norm_ne_zero_iff.2 (hX0 w)).smul hX
  have hyc : Continuous y := (hV.norm.inv₀ fun w => norm_ne_zero_iff.2 (hV0 w)).smul hV
  have hG : Continuous fun (p : ℝ × W) j => swing (x p.2) (y p) (e p.2 j) :=
    continuous_pi fun j => continuous_swing (hxc.comp continuous_snd) hyc
      (((continuous_apply j).comp h.continuous).comp continuous_snd) hxy
  refine ⟨_, fun p => f p.2 + Real.smoothTransition p.1 • Θ (f p.2), _, ⟨?_, hG, fun t => ?_⟩,
    fun w => ⟨⟨?_, ?_⟩, ?_, rfl⟩⟩
  · exact (h.contMDiff.comp contMDiff_snd).add ((hs.contMDiff.comp contMDiff_fst).smul
      ((hΘ.contMDiff.comp h.contMDiff).comp contMDiff_snd))
  · have hθ : ContDiff ℝ ∞ fun x => x + Real.smoothTransition t • Θ x :=
      contDiff_id.add (hΘ.const_smul _)
    have hv : ∀ w v, ∃ c : ℝ, mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2)))
        (fun w => f w + Real.smoothTransition t • Θ (f w)) w v = c • V (t, w) ∧
        (c = 0 → v = 0) := fun w v => by
      obtain ⟨c, hc⟩ := h.exists_smul_cross w v
      refine ⟨c, ?_, fun h0 => h.injective_mfderiv w (hc.trans ?_)⟩
      · rw [FloerAnalysis.OneManifold.mfderiv_comp_apply (hθ.differentiable (by simp))
          ((h.contMDiff w).mdifferentiableAt (by simp)), hc, fderiv_fun_add differentiableAt_fun_id
            ((hΘ.const_smul _).differentiable (by simp) _),
          fderiv_fun_const_smul (hΘ.differentiable (by simp) _), fderiv_fun_id]
        simp only [V, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_add,
          smul_comm c]
        rfl
      · rw [h0, zero_smul, map_zero]
        rfl
    refine ⟨hθ.contMDiff.comp h.contMDiff, hi _ (hsI t), fun w => ?_, fun w i => ?_, fun w hw => ?_,
      hG.comp (continuous_const.prodMk continuous_id), fun w => ?_, fun w v j => ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
      obtain ⟨c, hc, h0⟩ := hv w v
      exact h0 ((smul_eq_zero.1 (hc.symm.trans hv0)).resolve_right (hV0 _))
    · have h1 := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem (h.mem_Icc w i) (hc w i) (hsI t)
      simpa using h1
    · simpa [hb w hw] using h.height_eq w hw
    · refine (h.linearIndependent w).map' _ (LinearMap.ker_eq_bot'.2 fun v hv0 => ?_)
      rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_swing (hx1 w) (hy1 (t, w)) (hxy (t, w)), hv0,
        inner_zero_left]
    · obtain ⟨c, hc, -⟩ := hv w v
      have h0 : ⟪e w j, x w⟫ = 0 := by
        simp only [x]
        rw [real_inner_smul_right, real_inner_comm, inner_cross_apply, mul_zero]
      have h1 := inner_swing (hx1 w) (hy1 (t, w)) (hxy (t, w)) (e w j) (x w)
      rw [swing_left (hx1 w) (hxy (t, w)), h0] at h1
      have h2 : V (t, w) = ‖V (t, w)‖ • y (t, w) := by
        rw [smul_inv_smul₀ (norm_ne_zero_iff.2 (hV0 _))]
      have h3 : ⟪swing (x w) (y (t, w)) (e w j), c • V (t, w)⟫ = 0 := by
        rw [h2, real_inner_smul_right, real_inner_smul_right, h1, mul_zero, mul_zero]
      rw [hc]
      exact h3
  · simp
  · funext j
    have : y (0, w) = x w := by simp [y, x, V]
    simp only [this]
    exact swing_self (hx1 w) _
  · simp

end FurtherTheorems.FramedCurves
