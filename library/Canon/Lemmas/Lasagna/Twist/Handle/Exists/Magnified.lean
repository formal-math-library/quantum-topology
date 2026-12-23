/-
The magnified germ of a local diffeomorphism, extended to the whole space.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.GermExtension

/-!
# Magnified germs

Let `g` be smooth with bijective differential at the origin.  On a given ball the map
`x ↦ g (ε • x)` is, for small `ε`, so close to an affine isomorphism that, cut off outside a larger
ball, it is a diffeomorphism of the whole space.

## Main results

* `Manifold.eventually_exists_diffeomorph_eqOn_magnified`: the diffeomorphisms.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Magnified germs extend.**  For small positive `ε` a diffeomorphism of the space agrees on a
given ball with `x ↦ g (ε • x)`. -/
theorem eventually_exists_diffeomorph_eqOn_magnified {g : E → E} (hg : ContDiff ℝ ∞ g)
    (hd : Bijective (fderiv ℝ g 0)) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ∀ x ∈ closedBall (0 : E) R, h x = g (ε • x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap hd).toContinuousLinearEquiv
  have hL : ∀ v, L v = fderiv ℝ g 0 v := fun _ => rfl
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCU, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : E) R) (isOpen_ball (x := (0 : E)) (ε := R + 1))
    (closedBall_subset_ball (lt_add_one R))
  obtain ⟨M, hM⟩ := (hC.image (hχ.continuous_fderiv (by simp))).isBounded.exists_norm_le
  have hMd : ∀ x, ‖fderiv ℝ χ x‖ ≤ max M 0 := fun x => by
    by_cases hx : x ∈ C
    · exact (hM _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have he : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hχ0 y hy
      simp [he.fderiv_eq]
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  set η : ℝ := 1 / (2 * (1 + M' * (R + 1))) with hη
  have hη0 : 0 < η := by positivity
  let P : E → E →L[ℝ] E := fun z =>
    (L.symm : E →L[ℝ] E).comp (fderiv ℝ g z) - ContinuousLinearMap.id ℝ E
  have hP : Continuous P :=
    (continuous_const.clm_comp (hg.continuous_fderiv (by simp))).sub continuous_const
  have hP0 : P 0 = 0 := by
    ext v
    simp [P, ← hL]
  obtain ⟨δ, hδ, hPδ⟩ := Metric.continuousAt_iff.1 hP.continuousAt η hη0
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / (R + 1) by positivity))]
    with ε (hε : 0 < ε) (hεδ : ε < δ / (R + 1))
  let W : E → E := fun x => ε⁻¹ • L.symm (g (ε • x) - g 0) - x
  have hW : ContDiff ℝ ∞ W :=
    (((L.symm : E →L[ℝ] E).contDiff.comp
      ((hg.comp (contDiff_id.const_smul ε)).sub contDiff_const)).const_smul ε⁻¹).sub contDiff_id
  have hWd : ∀ x, HasFDerivAt W (P (ε • x)) x := fun x => by
    have h1 : HasFDerivAt (fun y : E => ε • y) (ε • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ε
    have h2 := ((L.symm : E →L[ℝ] E).hasFDerivAt.comp x
      (((hg.differentiable (by simp) (ε • x)).hasFDerivAt.comp x h1).sub_const
        (g 0))).const_smul ε⁻¹
    refine (h2.sub (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    simp [P, smul_smul, hε.ne']
  have hWsmall : ∀ x ∈ closedBall (0 : E) (R + 1), ‖fderiv ℝ W x‖ ≤ η := fun x hx => by
    rw [(hWd x).fderiv]
    have h := hPδ (x := ε • x) (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      rw [mem_closedBall_zero_iff] at hx
      calc ε * ‖x‖ ≤ ε * (R + 1) := mul_le_mul_of_nonneg_left hx hε.le
        _ < δ := (lt_div_iff₀ (by positivity)).1 hεδ)
    rw [hP0, dist_zero_right] at h
    exact h.le
  have hWle : ∀ x ∈ closedBall (0 : E) (R + 1), ‖W x‖ ≤ η * (R + 1) := fun x hx => by
    have h := (convex_closedBall (0 : E) (R + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hW.differentiable (by simp) y) hWsmall (mem_closedBall_self (by positivity)) hx
    have hW0 : W 0 = 0 := by simp [W]
    rw [hW0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hη0.le)
  let V : E → E := fun x => χ x • W x
  have hV : ContDiff ℝ ∞ V := hχ.smul hW
  have hVd : ∀ x, ‖fderiv ℝ V x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hx : x ∈ C
    · have hx' : x ∈ closedBall (0 : E) (R + 1) := ball_subset_closedBall (hCU hx)
      rw [show V = fun x => χ x • W x from rfl, fderiv_fun_smul
        (hχ.differentiable (by simp) x) (hW.differentiable (by simp) x)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hχI x).1, ContinuousLinearMap.norm_smulRight_apply]
      calc χ x * ‖fderiv ℝ W x‖ + ‖fderiv ℝ χ x‖ * ‖W x‖
          ≤ 1 * η + M' * (η * (R + 1)) :=
            add_le_add (mul_le_mul (hχI x).2 (hWsmall x hx') (norm_nonneg _) zero_le_one)
              (mul_le_mul (hMd x) (hWle x hx') (norm_nonneg _) hM0)
        _ = ((1 / 2 : ℝ≥0) : ℝ) := by rw [hη]; push_cast; field_simp
    · have he : V =ᶠ[𝓝 x] fun _ => (0 : E) :=
        eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by simp [V, hχ0 y hy]
      simp [he.fderiv_eq]
  obtain ⟨J, hJ, hJl, hJr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hV
    (show (1 / 2 : ℝ≥0) < 1 from NNReal.half_lt_self one_ne_zero) hVd
  let h : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    { toFun := fun x => g 0 + L (ε • (x + V x))
      invFun := fun y => J (ε⁻¹ • L.symm (y - g 0))
      left_inv := fun x => by simpa [smul_smul, hε.ne'] using hJl x
      right_inv := fun y => by
        have e := hJr (ε⁻¹ • L.symm (y - g 0))
        simp only at e
        show g 0 + L (ε • (J _ + V (J _))) = y
        rw [e]
        simp [smul_smul, hε.ne']
      contMDiff_toFun := (contDiff_const.add ((L : E →L[ℝ] E).contDiff.comp
        ((contDiff_id.add hV).const_smul ε))).contMDiff
      contMDiff_invFun := (hJ.comp (((L.symm : E →L[ℝ] E).contDiff.comp
        (contDiff_id.sub contDiff_const)).const_smul ε⁻¹)).contMDiff }
  refine ⟨h, fun x hx => ?_⟩
  show g 0 + L (ε • (x + V x)) = g (ε • x)
  simp [V, W, hχ1.self_of_nhdsSet x hx, smul_smul, hε.ne']

end Manifold

end
