/-
The handles of a 2-handlebody reverse orientation.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.DoubleReflection
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.FurtherNotions.SpinSurface.ConeMap

/-!
# The orientation of the handles

A 2-handlebody extends the orientation of the ball.  If the tube preserves the orientation of the
sphere, the coordinates `D² × D²` of the handles reverse orientation: along a ray of the attaching
region the point leaves the ball outwards and moves towards the centre of the first disc.

## Main results

* `FurtherNotions.QuadraticCorrection.hasLocalSign_handle`.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- The map of the ball has the sign `1` in the open ball. -/
theorem hasLocalSign_ball (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    oW.HasLocalSign b p 1 :=
  (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) p
    (by simp)).comp_preservesAt isOpen_univ continuousOn_id (injOn_id _) (mem_univ p)
    ((SpinSurface.isHandleMaps hW).isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp))
    (hW.2.2.2.2 p hp)

/-- **The handles reverse orientation.** -/
theorem hasLocalSign_handle (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : Kirby.toR4.symm y ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    oW.HasLocalSign (fun x => η i (Kirby.toR4.symm x)) y (-1) := by
  have h := SpinSurface.isHandleMaps hW
  set G : EuclideanSpace ℝ (Fin 4) → W := fun x => η i (Kirby.toR4.symm x) with hG
  set B : Set (EuclideanSpace ℝ (Fin 4)) := Kirby.toR4.symm ⁻¹' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hB : IsOpen B := (isOpen_ball.prod isOpen_ball).preimage Kirby.toR4.symm.continuous
  have hBc : IsPreconnected B := (((convex_ball _ _).prod (convex_ball _ _)).linear_preimage
    Kirby.toR4.symm.toLinearEquiv.toLinearMap).isPreconnected
  have hGc : ContinuousOn G B := (h.continuousOn_handle i).comp
    Kirby.toR4.symm.continuous.continuousOn fun x hx => hsub hx
  have hGi : InjOn G B := fun x hx x' hx' e =>
    Kirby.toR4.symm.injective (h.injOn_handle i (hsub hx) (hsub hx') e)
  -- polar coordinates of the first disc, from the rim inwards
  let κ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
    !₂[(2 - v 0) * Real.cos (v 1), (2 - v 0) * Real.sin (v 1), v 2, v 3]
  have hκ : ∀ v, Kirby.toR4.symm (κ v) =
      (((2 - v 0 : ℝ) : ℂ) * (Circle.exp (v 1) : ℂ), ⟨v 2, v 3⟩) := fun v => by
    rw [Kirby.toR4_symm_apply]
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
      simp [κ, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  let F : EuclideanSpace ℝ (Fin 4) → W := fun v => if v 0 ≤ 1 then b (T.cone i v) else G (κ v)
  have hFb : ∀ v : EuclideanSpace ℝ (Fin 4), v 0 ≤ 1 → F v = b (T.cone i v) := fun v hv => if_pos hv
  have hFη : ∀ v : EuclideanSpace ℝ (Fin 4), 1 ≤ v 0 → ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 → F v = G (κ v) := by
    intro v hv hw
    rcases hv.lt_or_eq with hv | hv
    · exact if_neg (not_le.2 hv)
    · rw [hFb v hv.ge, hG]
      simp only [hκ, ← hv]
      rw [show T.cone i v = T i (v 1, ⟨v 2, v 3⟩) by rw [Knot.Tube.cone, ← hv, one_smul],
        h.ball_tube i (v 1) hw]
      norm_num
  have hcone : ∀ v : EuclideanSpace ℝ (Fin 4), ‖T.cone i v‖ = |v 0| := fun v => by
    rw [Knot.Tube.cone, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  have hκm : ∀ v : EuclideanSpace ℝ (Fin 4), v 0 ∈ Icc (1 : ℝ) 2 → ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 →
      Kirby.toR4.symm (κ v) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun v hv hw => by
    rw [hκ]
    refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 hw⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hv.1, hv.2]
  let U : Set (EuclideanSpace ℝ (Fin 4)) :=
    {v | v 0 ∈ Ioo (0 : ℝ) 2 ∧ v 1 ∈ Ioo (-π) π ∧ ‖(⟨v 2, v 3⟩ : ℂ)‖ < 1}
  have hc : ∀ k : Fin 4, Continuous fun v : EuclideanSpace ℝ (Fin 4) => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hcw : Continuous fun v : EuclideanSpace ℝ (Fin 4) => (⟨v 2, v 3⟩ : ℂ) :=
    (continuous_snd.comp Kirby.toR4.symm.continuous :)
  have hU : IsOpen U := (isOpen_Ioo.preimage (hc 0)).inter
    ((isOpen_Ioo.preimage (hc 1)).inter (isOpen_lt hcw.norm continuous_const))
  have hUc : IsPreconnected U := by
    have hp : ∀ (i : Fin 4) (a b : ℝ),
        Convex ℝ ((fun v : EuclideanSpace ℝ (Fin 4) => v i) ⁻¹' Ioo a b) := fun i a b =>
      (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
    refine Convex.isPreconnected ((hp 0 _ _).inter ((hp 1 _ _).inter ?_))
    have := (convex_ball (0 : ℂ) 1).linear_preimage
      ((LinearMap.snd ℝ ℂ ℂ).comp Kirby.toR4.symm.toLinearEquiv.toLinearMap)
    rwa [show ((LinearMap.snd ℝ ℂ ℂ).comp Kirby.toR4.symm.toLinearEquiv.toLinearMap) ⁻¹'
      ball (0 : ℂ) 1 = {v | ‖(⟨v 2, v 3⟩ : ℂ)‖ < 1} from Set.ext fun v => mem_ball_zero_iff] at this
  have hκc : Continuous κ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    have h0 := hc 0
    have h1 := hc 1
    fin_cases k
    · exact (continuous_const.sub h0).mul (Real.continuous_cos.comp h1)
    · exact (continuous_const.sub h0).mul (Real.continuous_sin.comp h1)
    · exact hc 2
    · exact hc 3
  have hFc : ContinuousOn F U := by
    have h1 : ContinuousOn F {v | v 0 ∈ Icc (0 : ℝ) 1} :=
      (h.continuousOn_ball.comp (T.continuous_cone i).continuousOn fun v hv => by
        rw [mem_closedBall_zero_iff, hcone, abs_of_nonneg hv.1]
        exact hv.2).congr fun v hv => hFb v hv.2
    have h2 : ContinuousOn F {v | v 0 ∈ Icc (1 : ℝ) 2 ∧ ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1} :=
      ((h.continuousOn_handle i).comp (Kirby.toR4.symm.continuous.comp hκc).continuousOn
        fun v hv => hκm v hv.1 hv.2).congr fun v hv => hFη v hv.1.1 hv.2
    refine (h1.union_of_isClosed h2 (isClosed_Icc.preimage (hc 0)) ((isClosed_Icc.preimage
      (hc 0)).inter (isClosed_le hcw.norm continuous_const))).mono fun v hv => ?_
    rcases le_total (v 0) 1 with h0 | h0
    · exact Or.inl ⟨hv.1.1.le, h0⟩
    · exact Or.inr ⟨⟨h0, hv.1.2.le⟩, hv.2.2.le⟩
  have hFi : InjOn F U := by
    have hmix : ∀ v ∈ U, ∀ v' ∈ U, v 0 ≤ 1 → 1 < v' 0 → F v ≠ F v' := fun v hv v' hv' h0 h0' => by
      rw [hFb v h0, hFη v' h0'.le hv'.2.2.le]
      refine h.ball_ne_handle (by rw [hcone, abs_of_pos hv.1.1]; exact h0)
        (hκm v' ⟨h0'.le, hv'.1.2.le⟩ hv'.2.2.le) ?_
      rw [hκ, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hv'.1.2]
    have hang : ∀ v ∈ U, ∀ v' ∈ U, (∃ k : ℤ, v 1 - v' 1 = k * (2 * π)) → v 1 = v' 1 := by
      rintro v ⟨-, hv, -⟩ v' ⟨-, hv', -⟩ ⟨k, hk⟩
      have h1 : |(k : ℝ)| < 1 := by
        have h2 : |(k : ℝ) * (2 * π)| < 2 * π := by
          rw [← hk, abs_lt]
          constructor <;> linarith [hv.1, hv.2, hv'.1, hv'.2]
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
        exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h2
      have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [h3, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact hk
    have hext : ∀ v v' : EuclideanSpace ℝ (Fin 4), v 0 = v' 0 → v 1 = v' 1 →
        (⟨v 2, v 3⟩ : ℂ) = ⟨v' 2, v' 3⟩ → v = v' := fun v v' h0 h1 h2 => by
      ext k
      fin_cases k
      exacts [h0, h1, congrArg Complex.re h2, congrArg Complex.im h2]
    intro v hv v' hv' e
    rcases le_or_gt (v 0) 1 with h0 | h0 <;> rcases le_or_gt (v' 0) 1 with h0' | h0'
    · rw [hFb v h0, hFb v' h0'] at e
      have e1 := h.injOn_ball
        (mem_closedBall_zero_iff.2 (by rw [hcone, abs_of_pos hv.1.1]; exact h0))
        (mem_closedBall_zero_iff.2 (by rw [hcone, abs_of_pos hv'.1.1]; exact h0')) e
      have e0 := congrArg norm e1
      rw [hcone, hcone, abs_of_pos hv.1.1, abs_of_pos hv'.1.1] at e0
      rw [Knot.Tube.cone, Knot.Tube.cone, ← e0] at e1
      obtain ⟨-, e2, e3⟩ := T.injective
        (Subtype.ext (smul_right_injective _ hv.1.1.ne' e1))
      exact hext v v' e0 (hang v hv v' hv' e3) e2
    · exact absurd e (hmix v hv v' hv' h0 h0')
    · exact absurd e.symm (hmix v' hv' v hv h0' h0)
    · rw [hFη v h0.le hv.2.2.le, hFη v' h0'.le hv'.2.2.le] at e
      have e1 := h.injOn_handle i (hκm v ⟨h0.le, hv.1.2.le⟩ hv.2.2.le)
        (hκm v' ⟨h0'.le, hv'.1.2.le⟩ hv'.2.2.le) e
      rw [hκ, hκ] at e1
      have hp : 0 < 2 - v 0 := by linarith [hv.1.2]
      have hp' : 0 < 2 - v' 0 := by linarith [hv'.1.2]
      have e2 := congrArg Prod.fst e1
      have e0 := congrArg norm e2
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le,
        Real.norm_of_nonneg hp'.le] at e0
      have e3 : Circle.exp (v 1) = Circle.exp (v' 1) := by
        simp only [← e0] at e2
        exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.ne') e2)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e3
      exact hext v v' (by linarith) (hang v hv v' hv' ⟨k, by linarith⟩) (congrArg Prod.snd e1)
  -- the sign of the composite map
  set v₀ : EuclideanSpace ℝ (Fin 4) := !₂[1 / 2, 0, 0, 0]
  set v₁ : EuclideanSpace ℝ (Fin 4) := !₂[3 / 2, 0, 0, 0]
  have hv₀ : v₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · simp [v₀]; norm_num
    · simp [v₀, Real.pi_pos]
    · simp [v₀, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hv₁ : v₁ ∈ U := by
    refine ⟨?_, ?_, ?_⟩
    · simp [v₁]; norm_num
    · simp [v₁, Real.pi_pos]
    · simp [v₁, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hs₀ : oW.HasLocalSign F v₀ 1 := by
    have h1 : T.cone i v₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_ball_zero_iff, hcone]
      simp [v₀]
      norm_num
    refine ((hasLocalSign_ball hW h1).comp_isOrientationPreservingAt
      (T.preservesOrientation_sphere_iff_cone.1 hT i v₀ (by simp [v₀]) (by simp [v₀]))).congr ?_
    filter_upwards [(isOpen_Iio.preimage (hc 0)).mem_nhds (show v₀ 0 < 1 by simp [v₀]; norm_num)]
      with v hv using (hFb v (le_of_lt hv)).symm
  have hs₁ : oW.HasLocalSign (G ∘ κ) v₁ 1 := by
    refine (hs₀.of_isPreconnected (by norm_num) hU hFc hFi hUc Subset.rfl hv₀ hv₁).congr ?_
    filter_upwards [(isOpen_Ioi.preimage (hc 0)).mem_nhds
      (show 1 < v₁ 0 by simp [v₁]; norm_num), hU.mem_nhds hv₁] with v hv hvU
      using hFη v (le_of_lt hv) hvU.2.2.le
  -- the sign of the polar coordinates
  set R := (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 4) (1 : ℝ)})ᗮ.reflection
  have hR : ∀ x, R x = DoubleModels.reflect 4 x := DoubleModels.reflection_single_eq_reflect 4
  have hRκ : IsOrientationPreservingAt (R ∘ κ) v₁ := by
    refine EuclideanSpace.isOrientationPreservingAt_of_hasFDerivAt_apply
      (A := Matrix.diagonal ![1, 1 / 2, 1, 1]) (fun k => ?_)
      (Eventually.of_forall fun x => (R.continuous.comp hκc).continuousAt) ?_
    · have hp : ∀ j : Fin 4, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => v j)
          (EuclideanSpace.proj (𝕜 := ℝ) j) v₁ := fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
      fin_cases k
      · refine (((hp 0).const_sub 2).mul (hp 1).cos).neg.congr_fderiv ?_ |>.congr_of_eventuallyEq
          (Eventually.of_forall fun v => ?_)
        · ext v
          simp [v₁, Matrix.diagonal_apply]
        · show R (κ v) 0 = _
          rw [hR, DoubleModels.reflect_apply_zero]
          simp [κ]
      · refine (((hp 0).const_sub 2).mul (hp 1).sin).congr_fderiv ?_ |>.congr_of_eventuallyEq
          (Eventually.of_forall fun v => ?_)
        · ext v
          simp [v₁, Matrix.diagonal_apply]
          norm_num
        · show R (κ v) 1 = _
          rw [hR, DoubleModels.reflect_apply_of_ne _ _ (by decide)]
          simp [κ]
      · refine (hp 2).congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        · ext v
          simp [Matrix.diagonal_apply]
        · show R (κ v) 2 = _
          rw [hR, DoubleModels.reflect_apply_of_ne _ _ (by decide)]
          simp [κ]
      · refine (hp 3).congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        · ext v
          simp [Matrix.diagonal_apply]
        · show R (κ v) 3 = _
          rw [hR, DoubleModels.reflect_apply_of_ne _ _ (by decide)]
          simp [κ]
    · simp [Matrix.det_diagonal, Fin.prod_univ_four]
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) oW hB hGc hGi
    (y := κ v₁) (by
      show Kirby.toR4.symm (κ v₁) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
      rw [hκ]
      simp [v₁, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      norm_num)
  have hRR : R ((R ∘ κ) v₁) = κ v₁ := Submodule.reflection_reflection _ _
  have h1 := (Manifold.Orientation.HasLocalSign.comp_linear_add R.toContinuousLinearEquiv 0
    (d := -1) (Or.inr ⟨rfl, DoubleModels.det_reflection_single_neg 4⟩) (y := (R ∘ κ) v₁)
    (by rw [add_zero]; exact hRR ▸ hs)).comp_isOrientationPreservingAt hRκ
  have hU₁ : IsOpen (U ∩ {v | 1 < v 0}) := hU.inter (isOpen_lt continuous_const (hc 0))
  have hFG : EqOn F (G ∘ κ) (U ∩ {v | 1 < v 0}) := fun v hv => hFη v hv.2.le hv.1.2.2.le
  have h2 := (h1.congr (Eventually.of_forall fun v => by
    show G (R (R (κ v)) + 0) = (G ∘ κ) v
    rw [add_zero, Submodule.reflection_reflection]
    rfl)).unique hU₁ ((hFc.mono inter_subset_left).congr hFG.symm)
      ((hFi.mono inter_subset_left).congr hFG) ⟨hv₁, by simp [v₁]; norm_num⟩ hs₁
  obtain rfl : s = -1 := by linarith
  exact hs.of_isPreconnected (by norm_num) hB hGc hGi hBc Subset.rfl (by
    show Kirby.toR4.symm (κ v₁) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
    rw [hκ]
    simp [v₁, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    norm_num) hy

end FurtherNotions.QuadraticCorrection

end
