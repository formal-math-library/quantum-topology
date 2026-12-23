/-
The winding of the normal of a Heegaard surface about the first vector of a framing.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Winding

/-!
# The normal of the surface near a zero of the combing

At a zero of the combing of a framed diagram the first vector of the frame is normal to the
surface.  Around the zero the projection of this vector to the surface and the projection of the
normal to the plane of the last two vectors of the frame have the same winding number.

## Main results

* `FurtherProofs.KuperbergFramed.planePoint`: the points of the plane in a chart.
* `FurtherProofs.KuperbergFramed.eventually_hasWinding_frameGradient`: the winding number.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The point of the plane of the first two coordinates. -/
def planePoint : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

/-- Its coordinates. -/
theorem planePoint_apply (z : ℂ) : planePoint z = !₂[z.re, z.im, 0] := rfl

/-- Its third coordinate vanishes. -/
@[simp] theorem planePoint_apply_two (z : ℂ) : planePoint z 2 = 0 := rfl

/-- Its length. -/
theorem norm_planePoint (z : ℂ) : ‖planePoint z‖ = ‖z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [planePoint_apply]
  ring

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- The image of a coordinate vector under the differential of a chart, in the frame. -/
def frameColumn (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single k 1))

/-- It depends continuously on the point. -/
theorem continuous_frameColumn (hF : Manifold.IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (k : Fin 3) : Continuous (frameColumn F χ k) :=
  continuous_frame_symm_mfderiv hF hχ _

/-- The differential of a smooth function in a framing is continuous. -/
theorem continuous_frameGradient (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (i : Fin 3) : Continuous fun p => frameGradient F h p i := by
  have h1 : Continuous fun p : M => tangentMap I 𝓘(ℝ, ℝ) h
      (⟨p, F p (EuclideanSpace.single i 1)⟩ : TangentBundle I M) :=
    (hh.continuous_tangentMap (by simp)).comp
      (hF.1.comp (Continuous.prodMk_left (EuclideanSpace.single i (1 : ℝ))))
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp h1)

/-- The first two columns are orthogonal to the differential. -/
theorem sum_frameColumn_mul_frameGradient (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) {k : Fin 3}
    (hk : k ≠ 2) : ∑ i, frameColumn F χ k v i * frameGradient F h (χ v) i = 0 := by
  refine (mfderiv_eq_sum_frameGradient F h (χ v) _).symm.trans ?_
  have hh' : MDifferentiableAt I 𝓘(ℝ, ℝ) h (χ v) := hh.mdifferentiableAt (by simp)
  have hχ' : MDifferentiableAt (𝓡 3) I χ v := hχ.1.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp v (g := h) (f := χ) hh' hχ'
  have hd : DifferentiableAt ℝ (h ∘ χ) v :=
    mdifferentiableAt_iff_differentiableAt.1 (hh'.comp v hχ')
  have h3 : HasDerivAt (fun t : ℝ => v + t • (EuclideanSpace.single k (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).const_add v
  have h4 := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have h5 : (h ∘ χ) ∘ (fun t : ℝ => v + t • (EuclideanSpace.single k (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) = fun _ => 0 := funext fun t => by
    refine sign_eq_zero_iff.1 ((hχ.2.2.2 _).trans ?_)
    simp [hv, hk.symm]
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [← mfderiv_eq_fderiv, h1] at h6
  exact h6

/-- The determinant of the columns. -/
theorem det_frameColumn_pos (hF : Manifold.IsFraming o F) (hχ : IsSurfaceChart o h χ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    0 < frameColumn F χ 0 v 0 * (frameColumn F χ 1 v 1 * frameColumn F χ 2 v 2 -
        frameColumn F χ 1 v 2 * frameColumn F χ 2 v 1) -
      frameColumn F χ 1 v 0 * (frameColumn F χ 0 v 1 * frameColumn F χ 2 v 2 -
        frameColumn F χ 0 v 2 * frameColumn F χ 2 v 1) +
      frameColumn F χ 2 v 0 * (frameColumn F χ 0 v 1 * frameColumn F χ 1 v 2 -
        frameColumn F χ 0 v 2 * frameColumn F χ 1 v 1) := by
  have h1 := det_symm_mfderiv_pos hF (hχ.2.2.1 v)
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at h1
  simp only [Module.Basis.toMatrix_apply] at h1
  have h2 : ∀ j k : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
      ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single j (1 : ℝ)))) k =
        frameColumn F χ j v k := fun j k => rfl
  simp only [h2] at h1
  linarith

/-- **The first vector of the frame is normal to the surface** where the first two columns have no
first coordinate. -/
theorem isCombingZero_of_frameColumn_eq_zero (hF : Manifold.IsFraming o F)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 = 0) (h0 : frameColumn F χ 0 v 0 = 0) (h1 : frameColumn F χ 1 v 0 = 0) :
    IsCombingZero F h (χ v) := by
  have hd := det_frameColumn_pos hF hχ v
  have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv (k := 0) (by decide)
  have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv (k := 1) (by decide)
  rw [Fin.sum_univ_three, h0] at e0
  rw [Fin.sum_univ_three, h1] at e1
  rw [h0, h1, zero_mul, zero_mul, sub_zero, zero_add] at hd
  have hD : frameColumn F χ 0 v 1 * frameColumn F χ 1 v 2 -
      frameColumn F χ 0 v 2 * frameColumn F χ 1 v 1 ≠ 0 := right_ne_zero_of_mul hd.ne'
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination frameColumn F χ 1 v 2 * e0 - frameColumn F χ 0 v 2 * e1
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination frameColumn F χ 0 v 1 * e1 - frameColumn F χ 1 v 1 * e0

/-- Two continuous functions are the parts of a continuous function. -/
theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- **The winding number of the normal** around a zero of the combing at which the first vector of
the frame points to the upper side. -/
theorem eventually_hasWinding_frameGradient {w : ℤ} (hF : Manifold.IsFraming o F)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hχ : IsZeroChart o F h χ w) (hz : IsCombingZero F h (χ 0))
    (h0 : 0 < frameGradient F h (χ 0) 0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, HasWinding (fun z : ℂ =>
      ⟨frameGradient F h (χ (planePoint (ρ * z))) 1,
        frameGradient F h (χ (planePoint (ρ * z))) 2⟩) w := by
  obtain ⟨hS, hiso, a, ha, hper, hang⟩ := hχ
  have hE : ∀ k i, Continuous fun z : ℂ => frameColumn F χ k (planePoint z) i := fun k i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((continuous_frameColumn hF hS.1 k).comp planePoint.continuous)
  have hN : ∀ i, Continuous fun z : ℂ => frameGradient F h (χ (planePoint z)) i := fun i =>
    (continuous_frameGradient hF hh i).comp (hS.1.continuous.comp planePoint.continuous)
  -- the projection of the first vector to the surface
  let P : ℂ → ℂ := fun z =>
    ⟨frameColumn F χ 0 (planePoint z) 0, frameColumn F χ 1 (planePoint z) 0⟩
  have hPc : Continuous P := continuous_complex_mk (hE 0 0) (hE 1 0)
  have hzero : ∀ z : ℂ, ‖z‖ ≤ 1 → IsCombingZero F h (χ (planePoint z)) → z = 0 := fun z hz h1 => by
    have h2 := hiso _ ⟨planePoint_apply_two z, (norm_planePoint z).trans_le hz⟩ h1
    rw [← norm_eq_zero, ← norm_planePoint, h2, norm_zero]
  have hP0 : ∀ z, ‖z‖ ≤ 1 → P z = 0 → z = 0 := fun z hz h1 =>
    hzero z hz (isCombingZero_of_frameColumn_eq_zero hF hh hS (planePoint_apply_two z)
      (congrArg Complex.re h1) (congrArg Complex.im h1))
  have hPw : HasWinding P w := by
    refine HasWinding.of_isAngle ha hper fun s => ?_
    have h1 : planePoint (Circle.exp s) = !₂[Real.cos s, Real.sin s, 0] := by
      rw [planePoint_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    show IsAngle (frameColumn F χ 0 (planePoint (Circle.exp s)) 0)
      (frameColumn F χ 1 (planePoint (Circle.exp s)) 0) (a s)
    rw [h1]
    exact hang s
  -- near the zero
  let D : ℂ → ℝ := fun z =>
    frameColumn F χ 0 (planePoint z) 1 * frameColumn F χ 1 (planePoint z) 2 -
      frameColumn F χ 0 (planePoint z) 2 * frameColumn F χ 1 (planePoint z) 1
  have hDc : Continuous D := ((hE 0 1).mul (hE 1 2)).sub ((hE 0 2).mul (hE 1 1))
  have hD0 : 0 < D 0 := by
    have hd := det_frameColumn_pos hF hS 0
    have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hS (v := 0) rfl (k := 0) (by decide)
    have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hS (v := 0) rfl (k := 1) (by decide)
    have e2 := sum_symm_mfderiv_mul_frameGradient_nonneg F (hh.mdifferentiableAt (by simp))
      (hS.1.mdifferentiableAt (by simp)) (fun v => by
        rw [← sign_nonpos_iff, hS.2.2.2 v, sign_nonpos_iff]) fun v => by
        rw [← sign_nonneg_iff, hS.2.2.2 v, sign_nonneg_iff]
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at e0 e1 e2
    have e0' := (mul_eq_zero.1 e0).resolve_right h0.ne'
    have e1' := (mul_eq_zero.1 e1).resolve_right h0.ne'
    rw [e0', e1', zero_mul, zero_mul, sub_zero, zero_add] at hd
    have e2' : 0 ≤ frameColumn F χ 2 0 0 := nonneg_of_mul_nonneg_left e2 h0
    show 0 < frameColumn F χ 0 (planePoint 0) 1 * frameColumn F χ 1 (planePoint 0) 2 -
      frameColumn F χ 0 (planePoint 0) 2 * frameColumn F χ 1 (planePoint 0) 1
    rw [map_zero]
    exact pos_of_mul_pos_right hd e2'
  have hN0 : 0 < frameGradient F h (χ (planePoint 0)) 0 := by rwa [map_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hDc.continuousAt.eventually_const_lt hD0).and
      ((hN 0).continuousAt.eventually_const_lt hN0))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with ρ hρ
  have hρ0 := hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans_le (min_le_right _ _)
  have hρε : ρ < ε := hρ.2.trans_le (min_le_left _ _)
  have hnorm : ∀ z : ℂ, ‖(ρ * z : ℂ)‖ = ρ * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (ρ * z : ℂ) ∈ Metric.ball (0 : ℂ) ε :=
    fun z hz => by
      rw [mem_ball_zero_iff, hnorm]
      nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]
  have hsb : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.sphere_subset_closedBall
  have hρc : Continuous fun z : ℂ => (ρ * z : ℂ) := by fun_prop
  have hPρ : HasWinding (fun z => P (ρ * z)) w := by
    have hpos : ∀ t : unitInterval, 0 < 1 - (t : ℝ) * (1 - ρ) ∧ 1 - (t : ℝ) * (1 - ρ) ≤ 1 :=
      fun t => ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    refine (HasWinding.homotopy (H := fun t z => P ((1 - (t : ℝ) * (1 - ρ) : ℝ) * z))
      (hPc.comp (by fun_prop)).continuousOn (fun t z hz h1 => ?_) (hPw.congr fun z _ => by
        simp)).congr fun z _ => by simp
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h2 := hP0 _ (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos t).1.le, hz1, mul_one]
      exact (hpos t).2) h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact (hpos t).1.ne' (Complex.ofReal_eq_zero.1 h3)
    · rw [h3, norm_zero] at hz1
      exact zero_ne_one hz1
  let α : ℂ → ℂ := fun z =>
    ⟨-(frameColumn F χ 0 (planePoint z) 1 + frameColumn F χ 1 (planePoint z) 2) /
        (2 * frameGradient F h (χ (planePoint z)) 0),
      -(frameColumn F χ 1 (planePoint z) 1 - frameColumn F χ 0 (planePoint z) 2) /
        (2 * frameGradient F h (χ (planePoint z)) 0)⟩
  let β : ℂ → ℂ := fun z =>
    ⟨-(frameColumn F χ 0 (planePoint z) 1 - frameColumn F χ 1 (planePoint z) 2) /
        (2 * frameGradient F h (χ (planePoint z)) 0),
      -(frameColumn F χ 1 (planePoint z) 1 + frameColumn F χ 0 (planePoint z) 2) /
        (2 * frameGradient F h (χ (planePoint z)) 0)⟩
  have hlt : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖β (ρ * z)‖ < ‖α (ρ * z)‖ := fun z hz => by
    obtain ⟨h1, h2⟩ := hball _ (hmem z hz)
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← sub_pos]
    have h3 : Complex.normSq (α (ρ * z)) - Complex.normSq (β (ρ * z)) =
        D (ρ * z) / frameGradient F h (χ (planePoint (ρ * z))) 0 ^ 2 := by
      simp only [α, β, D, Complex.normSq_mk]
      field_simp
      ring
    rw [h3]
    positivity
  have hdisc : ∀ {f g : ℂ → ℝ}, Continuous f → Continuous g → ContinuousOn (fun z : ℂ =>
      (⟨-f (ρ * z) / (2 * frameGradient F h (χ (planePoint (ρ * z))) 0),
        -g (ρ * z) / (2 * frameGradient F h (χ (planePoint (ρ * z))) 0)⟩ : ℂ))
      (Metric.closedBall 0 1) := fun {f g} hf hg => by
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        2 * frameGradient F h (χ (planePoint (ρ * z))) 0 ≠ 0 := fun z hz =>
      mul_ne_zero two_ne_zero (hball _ (hmem z hz)).2.ne'
    have hden : Continuous fun z : ℂ => 2 * frameGradient F h (χ (planePoint (ρ * z))) 0 :=
      continuous_const.mul ((hN 0).comp hρc)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((hf.comp hρc).neg.continuousOn.div hden.continuousOn hne).prodMk
        ((hg.comp hρc).neg.continuousOn.div hden.continuousOn hne))
  refine HasWinding.of_linear (α := fun z => α (ρ * z)) (β := fun z => β (ρ * z))
    (hPρ.congr fun z hz => ?_) (continuous_complex_mk ((hN 1).comp hρc)
      ((hN 2).comp hρc)).continuousOn (hdisc ((hE 0 1).add (hE 1 2)) ((hE 1 1).sub (hE 0 2)))
    ((hdisc ((hE 0 1).sub (hE 1 2)) ((hE 1 1).add (hE 0 2))).mono hsb) (fun z hz h1 => ?_)
    (fun z hz => hlt z (hsb hz)) fun z hz h1 => ?_
  · obtain ⟨-, h2⟩ := hball _ (hmem z (hsb hz))
    have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hS (planePoint_apply_two (ρ * z))
      (k := 0) (by decide)
    have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hS (planePoint_apply_two (ρ * z))
      (k := 1) (by decide)
    rw [Fin.sum_univ_three] at e0 e1
    have h3 := h2.ne'
    apply Complex.ext
    · simp [α, β, P]
      field_simp
      linear_combination -2 * e0
    · simp [α, β, P]
      field_simp
      linear_combination -2 * e1
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h2 := hzero (ρ * z) (by rw [hnorm, hz1, mul_one]; exact hρ1.le)
      ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩
    rw [← norm_eq_zero, hnorm, hz1, mul_one] at h2
    exact hρ0.ne' h2
  · have h2 := hlt z hz
    have h3 : α (ρ * z) = 0 := h1
    rw [h3, norm_zero] at h2
    exact (norm_nonneg _).not_gt h2

end FurtherProofs.KuperbergFramed

end
