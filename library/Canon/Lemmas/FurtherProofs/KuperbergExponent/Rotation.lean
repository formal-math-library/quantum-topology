/-
The rotation and the twist along the upper circle with a finger.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Code
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Fan

/-!
# The rotation along the circle with the finger

Outside the box the circle with the finger is the upper circle, with the same rotation and twist.
Along the finger they are given by arguments of complex numbers.

## Main results

* `FurtherProofs.KuperbergExponent.isCircleRotation_modify`: the rotation of a circle which is
  changed along an arc.
* `FurtherProofs.KuperbergExponent.isCircleRotation_finger`: the rotation of the circle with the
  finger.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology Real
open Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergExponent

section Modify

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ}

/-- Two functions on overlapping open sets, glued to a continuous function. -/
theorem continuousOn_ite {f g : ℝ → ℝ} {a' a b b' : ℝ} (ha : a' < a) (hb : b < b')
    (hf : ContinuousOn f (Ioo a' b')) (hg : ContinuousOn g (Ioo 0 (2 * π)))
    (e : ∀ τ ∈ Ioo a' b', τ ∉ Icc a b → f τ = g τ) :
    ContinuousOn (fun τ => if τ ∈ Icc a b then f τ else g τ) (Ioo 0 (2 * π)) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : τ ∈ Icc a b
  · have hU : Ioo a' b' ∈ 𝓝 τ := isOpen_Ioo.mem_nhds ⟨by linarith [h.1], by linarith [h.2]⟩
    refine (hf.continuousAt hU).congr ?_
    filter_upwards [hU] with t ht
    split_ifs with h'
    · rfl
    · exact e t ht h'
  · refine (hg.continuousAt (isOpen_Ioo.mem_nhds hτ)).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with t ht
    rw [if_neg ht]

/-- The rotation and the twist of a circle which is changed along an arc, from their values along
the new arc. -/
theorem isCircleRotation_modify {c c' : Circle → M} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (H : IsCircleRotation F h c σ ϑ ψ θ ψ₀)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => c' (Circle.exp s))) {a' a b b' : ℝ} (ha' : 0 < a')
    (ha : a' < a) (hb : b < b') (hb' : b' < 2 * π)
    (heq : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Icc a b → c' (Circle.exp τ) = c (Circle.exp τ)) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a' b')) (hg : ContinuousOn g (Ioo a' b'))
    (hang : ∀ τ ∈ Ioo a' b', IsAngle
        (frameVelocity F c' τ 0 * Real.sqrt (∑ i, frameGradient F h (c' (Circle.exp τ)) i ^ 2))
        (frameVelocity F c' τ 1 * frameGradient F h (c' (Circle.exp τ)) 2 -
          frameVelocity F c' τ 2 * frameGradient F h (c' (Circle.exp τ)) 1) (f τ) ∧
      IsAngle (frameGradient F h (c' (Circle.exp τ)) 1) (frameGradient F h (c' (Circle.exp τ)) 2)
        (g τ))
    (hcmp : ∀ τ ∈ Ioo a' b', τ ∉ Icc a b → |f τ - ϑ τ| < 1 ∧ |g τ - ψ τ| < 1) :
    IsCircleRotation F h c' σ (fun τ => if τ ∈ Icc a b then f τ else ϑ τ)
      (fun τ => if τ ∈ Icc a b then g τ else ψ τ) θ ψ₀ := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := H
  have hold : ∀ τ ∈ Ioo 0 (2 * π), τ ∉ Icc a b → IsAngle
        (frameVelocity F c' τ 0 * Real.sqrt (∑ i, frameGradient F h (c' (Circle.exp τ)) i ^ 2))
        (frameVelocity F c' τ 1 * frameGradient F h (c' (Circle.exp τ)) 2 -
          frameVelocity F c' τ 2 * frameGradient F h (c' (Circle.exp τ)) 1) (ϑ τ) ∧
      IsAngle (frameGradient F h (c' (Circle.exp τ)) 1) (frameGradient F h (c' (Circle.exp τ)) 2)
        (ψ τ) := by
    intro τ hτ hab
    have e : (fun s : ℝ => c' (Circle.exp s)) =ᶠ[𝓝 τ] fun s : ℝ => c (Circle.exp s) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hab, isOpen_Ioo.mem_nhds hτ] with s h1 h2
      exact heq s (Ioo_subset_Icc_self h2) h1
    have e' := heq τ (Ioo_subset_Icc_self hτ) hab
    have hF : ∀ {p q : M}, p = q → ∀ X : EuclideanSpace ℝ (Fin 3),
        (F p).symm X = (F q).symm X := by
      rintro p _ rfl X
      rfl
    have hv : frameVelocity F c' τ = frameVelocity F c τ :=
      (congrArg (F (c' (Circle.exp τ))).symm (congrArg
        (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) e.mfderiv_eq)).trans (hF e' _)
    rw [hv, e']
    exact h4 τ hτ
  have hover : ∀ τ ∈ Ioo a' b', τ ∉ Icc a b → f τ = ϑ τ ∧ g τ = ψ τ := by
    intro τ hτ hab
    obtain ⟨o1, o2⟩ := hold τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hab
    obtain ⟨n1, n2⟩ := hang τ hτ
    obtain ⟨c1, c2⟩ := hcmp τ hτ hab
    rw [abs_lt] at c1 c2
    exact ⟨n1.unique o1 (by linarith [c1.2]) (by linarith [c1.1]),
      n2.unique o2 (by linarith [c2.2]) (by linarith [c2.1])⟩
  have hlow : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∉ Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT (ha'.trans ha)] with τ hτ h
    linarith [hτ.2, h.1]
  have hhigh : ∀ᶠ τ in 𝓝[<] (2 * π), τ ∉ Icc a b := by
    filter_upwards [Ioo_mem_nhdsLT (hb.trans hb')] with τ hτ h
    linarith [hτ.1, h.2]
  have e1 : c' 1 = c 1 := by
    have := heq 0 ⟨le_rfl, by positivity⟩ fun h => by linarith [h.1]
    rwa [Circle.exp_zero] at this
  refine ⟨hc', continuousOn_ite ha hb hf h2 fun τ hτ hab => (hover τ hτ hab).1,
    continuousOn_ite ha hb hg h3 fun τ hτ hab => (hover τ hτ hab).2, fun τ hτ => ?_,
    h5.congr' ?_, h6.congr' ?_, h7.congr' ?_, h8.congr' ?_, h9, by rwa [e1], by rwa [e1],
    by rwa [e1]⟩
  · beta_reduce
    split_ifs with hab
    · exact hang τ ⟨by linarith [hab.1], by linarith [hab.2]⟩
    · exact hold τ hτ hab
  · filter_upwards [hlow] with τ hτ
    rw [if_neg hτ]
  · filter_upwards [hhigh] with τ hτ
    rw [if_neg hτ]
  · filter_upwards [hlow] with τ hτ
    rw [if_neg hτ]
  · filter_upwards [hhigh] with τ hτ
    rw [if_neg hτ]

end Modify

/-- The pairs of the rotation and of the twist at a point of the surface, for a curve with the
direction `w`. -/
theorem pairs_surface {p : Space} (hp : height p = 0) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w 2 = 0) :
    (turn p).symm w 0 * √(∑ i, frameGradient frame height p i ^ 2) =
        combing p 0 * w 0 + combing p 1 * w 1 ∧
      (turn p).symm w 1 * frameGradient frame height p 2 -
          (turn p).symm w 2 * frameGradient frame height p 1 =
        combing p 0 * w 1 - combing p 1 * w 0 ∧
      frameGradient frame height p 1 = (1 - combing p 1)⁻¹ * -(combing p 0 * combing p 2) ∧
      frameGradient frame height p 2 =
        (1 - combing p 1)⁻¹ * (1 - combing p 1 - combing p 2 ^ 2) := by
  obtain ⟨u, hu, hu2, rfl⟩ : ∃ u, u ≠ 0 ∧ u 2 = 0 ∧ proj u = p := by
    refine ⟨lift p, lift_ne_zero p, ?_, proj_lift p⟩
    show radius p * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
    rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, mul_zero]
  have hsum := sum_sq_of_norm (norm_combing (proj u))
  have hb := combing_one_lt (proj u)
  have hb' : 1 - combing (proj u) 1 ≠ 0 := by linarith
  rw [sum_frameGradient_sq hu hu2, Real.sqrt_one, mul_one, turn_symm_apply_zero,
    frameGradient_height hu hu2, frameGradient_height hu hu2, turn_symm_apply, turn_symm_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_three, hw, mul_comm]
  · have h := turnMatrixOf_rotation hsum hb (w 1) (-(w 0))
    simp only [Fin.sum_univ_three, hw, mul_zero, add_zero, turnMatrix]
    rw [neg_neg] at h
    linarith
  · simp [turnMatrix, turnMatrixOf]
    field_simp
  · simp [turnMatrix, turnMatrixOf]
    field_simp

/-- The vector of the plane with the angular part `x` and the radial part `y` at the angle `φ`. -/
def polar (φ x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y * Real.cos φ - x * Real.sin φ, y * Real.sin φ + x * Real.cos φ, 0]

/-- The velocity of a curve in the surface, given in the coordinates of the box. -/
theorem frameVelocity_box {c : Circle → Space} {X Y : ℝ → ℝ} {x y τ : ℝ} (hX : HasDerivAt X x τ)
    (hY : HasDerivAt Y y τ)
    (hc : (fun t : ℝ => c (Circle.exp t)) =ᶠ[𝓝 τ] fun t => box !₂[X t, Y t, 0]) :
    frameVelocity frame c τ = (turn (c (Circle.exp τ))).symm
      (polar (π / 3 + boxUnit * X τ) (boxUnit * x) (boxUnit * y)) := by
  have hγ : HasDerivAt (fun t => (!₂[X t, Y t, 0] : EuclideanSpace ℝ (Fin 3))) !₂[x, y, 0] τ := by
    have h1 : HasDerivAt (fun t => ![X t, Y t, 0]) ![x, y, 0] τ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      exacts [hX, hY, hasDerivAt_const τ 0]
    exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt τ h1
  set v : EuclideanSpace ℝ (Fin 3) := !₂[X τ, Y τ, 0] with hv
  have hn : ‖boxLift v‖ = 7 * Real.exp (boxUnit * v 1) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_boxLift_sq, show v 2 = 0 from rfl]
    ring
  have hu := boxLift_ne_zero v
  have hp : proj (boxLift v) = c (Circle.exp τ) := hc.self_of_nhds.symm
  have hd : (mfderiv 𝓘(ℝ, ℝ) model (fun t : ℝ => c (Circle.exp t)) τ (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) model proj (boxLift v) (fderiv ℝ boxLift v
        !₂[x, y, 0]) := by
    rw [hc.mfderiv_eq]
    have h2 := (hasFDerivAt_boxLift v).1.hasFDerivAt.comp_hasDerivAt τ hγ
    have h3 := mfderiv_comp τ (mdifferentiableAt_proj hu) h2.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at h3
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h3).trans
      (congrArg (mfderiv (𝓡 3) model proj (boxLift v)) h2.deriv)
  have key : ∀ q, proj (boxLift v) = q → ∀ w : EuclideanSpace ℝ (Fin 3),
      (frame q).symm (mfderiv (𝓡 3) model proj (boxLift v) w : EuclideanSpace ℝ (Fin 3)) =
        (turn q).symm (‖boxLift v‖⁻¹ • w) := by
    rintro _ rfl w
    exact frame_symm_mfderiv hu w
  refine (congrArg (frame (c (Circle.exp τ))).symm hd).trans ((key _ hp _).trans ?_)
  have hr : 7 * Real.exp (boxUnit * v 1) ≠ 0 := by positivity
  rw [(hasFDerivAt_boxLift v).2, hn, smul_smul, inv_mul_cancel₀ hr, one_smul]
  congr 1
  ext i
  fin_cases i <;> simp [polar, hv] <;> ring

/-- The combing on the part of the surface which the finger sweeps. -/
theorem combing_box {x y : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) (hy : y ∈ Icc (-1 : ℝ) 1) :
    0 < combing (box !₂[x, y, 0]) 1 * Real.cos (π / 3 + boxUnit * x) -
        combing (box !₂[x, y, 0]) 0 * Real.sin (π / 3 + boxUnit * x) ∧
      0 < combing (box !₂[x, y, 0]) 0 * combing (box !₂[x, y, 0]) 2 := by
  obtain ⟨hu, hu', he⟩ := boxUnit_facts
  have hπ := Real.pi_gt_three
  set φ := π / 3 + boxUnit * x with hφ
  have hφ1 : π / 6 ≤ φ := by nlinarith [hx.1]
  have hφ2 : φ < π / 2 := by nlinarith [hx.2]
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 1 / 2 ≤ Real.sin φ := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1
  have hs1 := Real.sin_sq_add_cos_sq φ
  set R := 7 * Real.exp (boxUnit * y) with hR
  have hR1 : 49 / 8 ≤ R := by
    have : Real.exp (-boxUnit) ≤ Real.exp (boxUnit * y) := Real.exp_le_exp.2 (by nlinarith [hy.1])
    rw [Real.exp_neg, he] at this
    norm_num at this
    linarith
  have hR2 : R ≤ 8 := by
    have : Real.exp (boxUnit * y) ≤ Real.exp boxUnit := Real.exp_le_exp.2 (by nlinarith [hy.2])
    rw [he] at this
    linarith
  have hn : ‖(!₂[Real.cos φ, Real.sin φ, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [sq_abs]
  have hm : R ∈ Icc (1 / 8 : ℝ) 8 := ⟨by linarith, hR2⟩
  have hb : box !₂[x, y, 0] = proj (R • !₂[Real.cos φ, Real.sin φ, 0]) := rfl
  have hN : 0 < ‖combVec R !₂[Real.cos φ, Real.sin φ, 0]‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (combVec_ne_zero hm hn))
  have hΦ : profilePhi R (Real.cos φ) (Real.sin φ) < 0 := by
    rw [profilePhi, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith)]
    unfold discPhi
    split_ifs with h7 <;> nlinarith [pow_pos (show 0 < Real.sin φ by linarith) 3]
  have hG : profileG R (Real.sin φ) = Real.sin φ := by
    rw [profileG, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith)]
  rw [hb, combing_proj hm hn]
  set N := ‖combVec R !₂[Real.cos φ, Real.sin φ, 0]‖⁻¹
  simp [combVec, hG]
  constructor
  · have : 0 < N * (Real.sin φ * Real.cos φ) := by positivity
    nlinarith
  · have : 0 < N * N * (-profilePhi R (Real.cos φ) (Real.sin φ) * (Real.cos φ * Real.cos φ)) :=
      mul_pos (mul_pos hN hN) (mul_pos (neg_pos.2 hΦ) (mul_pos hc hc))
    nlinarith

/-- The two circles in the coordinates of the box. -/
theorem circles_exp (x : ℝ) :
    lowerCircle 0 (Circle.exp (π / 3 + boxUnit * x)) = box !₂[x, 0, 0] ∧
      upperCircle 0 (Circle.exp (4 * π / 3 + boxUnit * x)) = box !₂[x, 1, 0] := by
  constructor
  · show circleAt 7 1 _ = _
    rw [circleAt_exp, box, boxLift]
    congr 1
    ext i
    fin_cases i <;> simp [circleDir]
  · have e : 4 * π / 3 + boxUnit * x = π / 3 + boxUnit * x + π := by ring
    show circleAt 8 (-1) _ = _
    rw [circleAt_exp, box, boxLift, e]
    congr 1
    ext i
    fin_cases i <;> simp [circleDir, boxUnit_facts.2.2, Real.cos_add_pi, Real.sin_add_pi] <;>
      norm_num

/-- The circle with the finger in the coordinates of the box. -/
theorem fingerCircle_exp {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    fingerCircle 0 (Circle.exp (4 * π / 3 + boxUnit * x)) = box !₂[fingerX x, fingerY x, 0] := by
  rw [fingerCircle, (circles_exp x).2, fingerMap_box hx]

/-- Outside the finger the circle is the upper circle. -/
theorem fingerCircle_eq {τ : ℝ} (hτ : τ ∈ Icc 0 (2 * π))
    (h : τ ∉ Icc (4 * π / 3 - 2 * boxUnit) (4 * π / 3 + 2 * boxUnit)) :
    fingerCircle 0 (Circle.exp τ) = upperCircle 0 (Circle.exp τ) := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  obtain ⟨x, rfl⟩ : ∃ x, 4 * π / 3 + boxUnit * x = τ := ⟨(τ - 4 * π / 3) / boxUnit, by
    field_simp
    ring⟩
  have h2 : 2 ≤ |x| := by
    by_contra hc
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hc)
    exact h ⟨by nlinarith, by nlinarith⟩
  by_cases h3 : x ∈ Icc (-3 : ℝ) 3
  · rw [fingerCircle_exp h3, (circles_exp x).2, (finger_eq_self h2).1, (finger_eq_self h2).2]
  · refine fingerMap_eq_self ?_
    rw [(circles_exp x).2]
    rintro ⟨w, hw, e⟩
    have h0 : w 0 ∈ Icc (-3 : ℝ) 3 := hw 0
    have h1 : w 2 ∈ Icc (-(1 / 5) : ℝ) (1 / 5) := hw 2
    have hd := (fingerBox_subset hw).2.1
    have r1 := exp_boxUnit_mul_mem.1 hd.1
    have r2 := exp_boxUnit_mul_mem.2 hd.2
    have nw := norm_boxLift_sq w
    have nx := norm_boxLift_sq !₂[x, 1, 0]
    simp [boxUnit_facts.2.2] at nx
    norm_num at nx
    have nx' : ‖boxLift !₂[x, 1, 0]‖ = 8 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), nx]
      norm_num
    set r := 7 * Real.exp (boxUnit * w 1) with hr
    have h5 : w 2 ^ 2 ≤ 1 / 25 := by nlinarith [h1.1, h1.2]
    have e' : boxLift w = boxLift !₂[x, 1, 0] := by
      refine eq_of_proj_eq (boxLift_ne_zero _) (boxLift_ne_zero _) e ?_ ?_ <;> rw [nx'] <;>
        nlinarith [norm_nonneg (boxLift w), mul_nonneg (sq_nonneg r) (sq_nonneg (w 2)),
          mul_le_mul_of_nonneg_left h5 (sq_nonneg r)]
    have c0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) e'
    have c1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) e'
    simp [boxLift, ← hr, boxUnit_facts.2.2] at c0 c1
    norm_num at c0 c1
    have sw := Real.sin_sq_add_cos_sq (π / 3 + boxUnit * w 0)
    have sx := Real.sin_sq_add_cos_sq (π / 3 + boxUnit * x)
    have r8 : r = 8 := by
      rw [← sq_eq_sq₀ (by linarith) (by norm_num)]
      linear_combination
        (r * Real.cos (π / 3 + boxUnit * w 0) + 8 * Real.cos (π / 3 + boxUnit * x)) * c0 +
        (r * Real.sin (π / 3 + boxUnit * w 0) + 8 * Real.sin (π / 3 + boxUnit * x)) * c1 -
        r ^ 2 * sw + 64 * sx
    have hone : Real.cos (π / 3 + boxUnit * w 0 - (π / 3 + boxUnit * x)) = 1 := by
      rw [r8] at c0 c1
      rw [Real.cos_sub]
      linear_combination Real.cos (π / 3 + boxUnit * x) / 8 * c0 +
        Real.sin (π / 3 + boxUnit * x) / 8 * c1 + sx
    have hπ := Real.pi_gt_three
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [h0.1, hτ.2])
      (by nlinarith [h0.2, hτ.1])).1 hone
    refine h3 ?_
    rwa [← mul_left_cancel₀ hu.ne' (show boxUnit * w 0 = boxUnit * x by linarith)]

/-- The rotation and the twist of the two circles of the diagram without crossings. -/
theorem isCircleRotation_circles :
    IsCircleRotation frame height (lowerCircle 0) (-1) (fun τ => -rotAngle τ) lowerTwist (-(1 / 2))
        (3 / 4) ∧
      IsCircleRotation frame height (upperCircle 0) 1 rotAngle upperTwist (1 / 2) (1 / 4) := by
  obtain ⟨r1, r2, r3, r4⟩ := rotAngle_spec
  obtain ⟨u1, u2, u3, u4⟩ := upperTwist_spec
  obtain ⟨l1, l2, l3, l4⟩ := lowerTwist_spec
  have hint : ∀ a : ℝ, 0 < a → a < 1 → ∀ z : ℤ, a ≠ z := by
    intro a h0 h1 z e
    rw [e] at h0 h1
    have h0' : (0 : ℤ) < z := by exact_mod_cast h0
    have h1' : z < (1 : ℤ) := by exact_mod_cast h1
    omega
  constructor
  · exact isCircleRotation_circle (Or.inl ⟨rfl, rfl⟩) r1.neg l1
      (fun τ hτ => by simpa [rotPair] using (r2 τ hτ).mirror) l2 (by simpa using r3.neg) r4.neg l3
      (by rw [show (3 / 4 : ℝ) - 1 * -(1 / 2) = 5 / 4 by norm_num]; exact l4)
      (hint _ (by norm_num) (by norm_num))
  · show IsCircleRotation frame height (circleAt 8 (-1)) 1 rotAngle upperTwist (1 / 2) (1 / 4)
    simpa using isCircleRotation_circle (Or.inr ⟨rfl, rfl⟩) r1 u1 r2 u2 r3 r4 u3
      (show Tendsto upperTwist (𝓝[<] (2 * π)) (𝓝 (1 / 4 - (-1) * (1 / 2))) by norm_num; exact u4)
      (hint _ (by norm_num) (by norm_num))

/-- The coordinate along the finger at an angle of the circle. -/
def fingerParam (τ : ℝ) : ℝ := (τ - 4 * π / 3) / boxUnit

/-- The pair of the rotation along the finger. -/
def fingerRot (τ : ℝ) : ℂ :=
  let n := combing (fingerCircle 0 (Circle.exp τ))
  let w := polar (π / 3 + boxUnit * fingerX (fingerParam τ)) (deriv fingerX (fingerParam τ))
    (deriv fingerY (fingerParam τ))
  ⟨n 0 * w 0 + n 1 * w 1, n 0 * w 1 - n 1 * w 0⟩

/-- The pair of the twist along the finger. -/
def fingerTwist (τ : ℝ) : ℂ :=
  let n := combing (fingerCircle 0 (Circle.exp τ))
  ⟨-(n 0 * n 2), 1 - n 1 - n 2 ^ 2⟩

/-- The pairs along the finger depend continuously on the angle. -/
theorem continuous_fingerPairs : Continuous fingerRot ∧ Continuous fingerTwist := by
  have hc : Continuous fun τ : ℝ => fingerCircle 0 (Circle.exp τ) :=
    fingerMap.continuous.comp isCircleRotation_circles.2.1.continuous
  have hn : ∀ i, Continuous fun τ : ℝ => combing (fingerCircle 0 (Circle.exp τ)) i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_combing.comp hc)
  have hp : Continuous fingerParam := by
    unfold fingerParam
    fun_prop
  have hX := contDiff_finger.1.continuous.comp hp
  have hX' := (contDiff_finger.1.continuous_deriv (by simp)).comp hp
  have hY' := (contDiff_finger.2.continuous_deriv (by simp)).comp hp
  have hφ : Continuous fun τ => π / 3 + boxUnit * fingerX (fingerParam τ) :=
    continuous_const.add (continuous_const.mul hX)
  have hw0 : Continuous fun τ => polar (π / 3 + boxUnit * fingerX (fingerParam τ))
      (deriv fingerX (fingerParam τ)) (deriv fingerY (fingerParam τ)) 0 :=
    (hY'.mul (Real.continuous_cos.comp hφ)).sub (hX'.mul (Real.continuous_sin.comp hφ))
  have hw1 : Continuous fun τ => polar (π / 3 + boxUnit * fingerX (fingerParam τ))
      (deriv fingerX (fingerParam τ)) (deriv fingerY (fingerParam τ)) 1 :=
    (hY'.mul (Real.continuous_sin.comp hφ)).add (hX'.mul (Real.continuous_cos.comp hφ))
  have hmk : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → Continuous fun τ => (⟨f τ, g τ⟩ : ℂ) :=
    fun hf hg => Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  exact ⟨hmk (((hn 0).mul hw0).add ((hn 1).mul hw1)) (((hn 0).mul hw1).sub ((hn 1).mul hw0)),
    hmk ((hn 0).mul (hn 2)).neg ((continuous_const.sub (hn 1)).sub ((hn 2).pow 2))⟩

/-- The finger never runs back, and where it stops sideways it goes up or down. -/
theorem finger_slopes (x : ℝ) :
    0 ≤ deriv fingerX x ∧ (deriv fingerX x = 0 → deriv fingerY x ≠ 0) := by
  obtain ⟨h1, h2⟩ := fingerX_slope_nonneg x
  rw [(hasDerivAt_fingerX x).deriv]
  refine ⟨h1, fun h => ?_⟩
  rcases le_total x 0 with hx | hx
  · rw [((hasDerivAt_fingerY x).1 hx).deriv]
    exact neg_ne_zero.2 (h2 h)
  · rw [((hasDerivAt_fingerY x).2 hx).deriv]
    exact h2 h

/-- The finger stays in the box. -/
theorem finger_mem {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    fingerX x ∈ Icc (-3 : ℝ) 3 ∧ fingerY x ∈ Icc (-1 : ℝ) 1 := by
  have hm : Monotone fingerX := monotone_of_deriv_nonneg
    (contDiff_finger.1.differentiable (by simp)) fun x => (finger_slopes x).1
  have h1 := hm hx.1
  have h2 := hm hx.2
  rw [(finger_eq_self (x := -3) (by norm_num)).1] at h1
  rw [(finger_eq_self (x := 3) (by norm_num)).1] at h2
  obtain ⟨h3, h4⟩ := dip_mem x
  exact ⟨⟨h1, h2⟩, by rw [fingerY]; linarith, by rw [fingerY]; linarith⟩

/-- The coordinate along the finger. -/
theorem fingerParam_spec {τ : ℝ}
    (hτ : τ ∈ Ioo (4 * π / 3 - 3 * boxUnit) (4 * π / 3 + 3 * boxUnit)) :
    fingerParam τ ∈ Ioo (-3 : ℝ) 3 ∧ fingerCircle 0 (Circle.exp τ) =
      box !₂[fingerX (fingerParam τ), fingerY (fingerParam τ), 0] := by
  have hu := boxUnit_facts.1
  have h : fingerParam τ ∈ Ioo (-3 : ℝ) 3 := by
    rw [fingerParam]
    constructor
    · rw [lt_div_iff₀ hu]
      linarith [hτ.1]
    · rw [div_lt_iff₀ hu]
      linarith [hτ.2]
  refine ⟨h, ?_⟩
  rw [← fingerCircle_exp (Ioo_subset_Icc_self h), fingerParam, mul_div_cancel₀ _ hu.ne',
    add_sub_cancel]

/-- The pairs along the finger avoid a half line. -/
theorem fingerPairs_mem {τ : ℝ} (hτ : τ ∈ Ioo (4 * π / 3 - 3 * boxUnit) (4 * π / 3 + 3 * boxUnit)) :
    fingerRot τ ∈ Complex.slitPlane ∧ 0 < (-fingerTwist τ).re := by
  obtain ⟨hx, e⟩ := fingerParam_spec hτ
  obtain ⟨m1, m2⟩ := finger_mem (Ioo_subset_Icc_self hx)
  obtain ⟨c1, c2⟩ := combing_box m1 m2
  obtain ⟨s1, s2⟩ := finger_slopes (fingerParam τ)
  rw [← e] at c1 c2
  refine ⟨?_, by simpa [fingerTwist] using c2⟩
  rw [Complex.mem_slitPlane_iff]
  simp only [fingerRot, polar]
  generalize combing (fingerCircle 0 (Circle.exp τ)) = n at c1
  generalize π / 3 + boxUnit * fingerX (fingerParam τ) = φ at c1
  generalize deriv fingerX (fingerParam τ) = x' at s1 s2
  generalize deriv fingerY (fingerParam τ) = y' at s2
  by_contra h
  rw [not_or, not_not, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  simp at h1 h2
  set A := n 0 * Real.cos φ + n 1 * Real.sin φ with hA
  set B := n 1 * Real.cos φ - n 0 * Real.sin φ with hB
  have e1 : x' * A = y' * B := by
    rw [hA, hB]
    linarith
  have e2 : y' * A + x' * B ≤ 0 := by
    rw [hA, hB]
    linarith
  have h0 : x' = 0 := by
    by_contra h0
    have hx' : 0 < x' := lt_of_le_of_ne s1 (Ne.symm h0)
    have h3 : 0 < x' * (A ^ 2 + B ^ 2) := mul_pos hx' (by positivity)
    have h4 : B * (y' * A + x' * B) = x' * (A ^ 2 + B ^ 2) := by linear_combination (-A) * e1
    linarith [mul_nonpos_of_nonneg_of_nonpos c1.le e2]
  rw [h0, zero_mul] at e1
  exact (mul_ne_zero (s2 h0) c1.ne') e1.symm

/-- The points of the circle with the finger lie on the surface. -/
theorem height_fingerCircle (z : Circle) : height (fingerCircle 0 z) = 0 := by
  rw [fingerCircle, height_fingerMap, height]
  show ((circleAt 8 (-1) z).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
  rw [(circleAt_eq (by norm_num) (by norm_num) z).1]
  rfl

/-- A full turn more is also an angle. -/
theorem _root_.Kuperberg.IsAngle.add_one {x y a : ℝ} (h : IsAngle x y a) : IsAngle x y (1 + a) := by
  have e : 2 * π * (1 + a) = 2 * π * a + 2 * π := by ring
  rwa [IsAngle, e, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The velocity along the finger, in the frame. -/
theorem frameVelocity_finger {τ : ℝ}
    (hτ : τ ∈ Ioo (4 * π / 3 - 3 * boxUnit) (4 * π / 3 + 3 * boxUnit)) :
    frameVelocity frame (fingerCircle 0) τ = (turn (fingerCircle 0 (Circle.exp τ))).symm
      (polar (π / 3 + boxUnit * fingerX (fingerParam τ)) (deriv fingerX (fingerParam τ))
        (deriv fingerY (fingerParam τ))) := by
  have hu := boxUnit_facts.1.ne'
  have hp : HasDerivAt fingerParam (1 / boxUnit) τ :=
    ((hasDerivAt_id τ).sub_const (4 * π / 3)).div_const boxUnit
  have hX := ((contDiff_finger.1.differentiable (by simp) (fingerParam τ)).hasDerivAt).comp τ hp
  have hY := ((contDiff_finger.2.differentiable (by simp) (fingerParam τ)).hasDerivAt).comp τ hp
  rw [frameVelocity_box hX hY]
  · congr 2 <;> field_simp
  · filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
    exact (fingerParam_spec ht).2

/-- The angles of the rotation and of the twist along the finger. -/
theorem isAngle_finger {τ : ℝ} (hτ : τ ∈ Ioo (4 * π / 3 - 3 * boxUnit) (4 * π / 3 + 3 * boxUnit)) :
    IsAngle (frameVelocity frame (fingerCircle 0) τ 0 *
          √(∑ i, frameGradient frame height (fingerCircle 0 (Circle.exp τ)) i ^ 2))
        (frameVelocity frame (fingerCircle 0) τ 1 *
            frameGradient frame height (fingerCircle 0 (Circle.exp τ)) 2 -
          frameVelocity frame (fingerCircle 0) τ 2 *
            frameGradient frame height (fingerCircle 0 (Circle.exp τ)) 1)
        (1 + (fingerRot τ).arg / (2 * π)) ∧
      IsAngle (frameGradient frame height (fingerCircle 0 (Circle.exp τ)) 1)
        (frameGradient frame height (fingerCircle 0 (Circle.exp τ)) 2)
        (1 / 2 + (-fingerTwist τ).arg / (2 * π)) := by
  obtain ⟨m1, m2⟩ := fingerPairs_mem hτ
  obtain ⟨p1, p2, p3, p4⟩ := pairs_surface (height_fingerCircle (Circle.exp τ))
    (w := polar (π / 3 + boxUnit * fingerX (fingerParam τ)) (deriv fingerX (fingerParam τ))
        (deriv fingerY (fingerParam τ))) rfl
  rw [frameVelocity_finger hτ, p1, p2, p3, p4]
  have hb := combing_one_lt (fingerCircle 0 (Circle.exp τ))
  refine ⟨(isAngle_arg (Complex.slitPlane_ne_zero m1)).add_one, ?_⟩
  have h := (isAngle_arg (Complex.slitPlane_ne_zero (Or.inl m2))).quarter.quarter
  simp only [Complex.neg_re, Complex.neg_im, neg_neg] at h
  rw [show 1 / 2 + (-fingerTwist τ).arg / (2 * π) =
    (-fingerTwist τ).arg / (2 * π) + 1 / 4 + 1 / 4 by ring]
  exact h.smul (inv_pos.2 (show 0 < 1 - combing (fingerCircle 0 (Circle.exp τ)) 1 by linarith))

/-- Off the negative real axis the argument is less than half a turn. -/
theorem abs_arg_turns_lt {z : ℂ} (hz : z ∈ Complex.slitPlane) : |z.arg / (2 * π)| < 1 / 2 := by
  obtain ⟨h1, h2, -⟩ := arg_turns_range z
  refine abs_lt.2 ⟨h1, lt_of_le_of_ne h2 fun h => (Complex.mem_slitPlane_iff_arg.1 hz).1 ?_⟩
  field_simp at h
  exact h

/-- The rotation of the upper circle on its second half. -/
theorem rotAngle_mem {τ : ℝ} (h1 : π < τ) (h2 : τ < 2 * π) : rotAngle τ ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hs := (sin_sign (by linarith [Real.pi_pos]) h2).2 h1
  have hc := cos_lt_one (by linarith [Real.pi_pos]) h2
  have h := (arg_turns_range (Complex.I * rotPair (-1) τ)).2.2.1 (by
    have h0 : Real.sin τ ^ 3 < 0 := by nlinarith [mul_pos (neg_pos.2 hs) (neg_pos.2 hs)]
    simp [rotPair]
    linarith)
  rw [abs_lt] at h
  rw [rotAngle, if_neg (not_le.2 h1)]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The rotation along the circle with the finger. -/
def fingerRotation (τ : ℝ) : ℝ :=
  if τ ∈ Icc (4 * π / 3 - 2 * boxUnit) (4 * π / 3 + 2 * boxUnit) then
    1 + (fingerRot τ).arg / (2 * π) else rotAngle τ

/-- The twist along the circle with the finger. -/
def fingerTwisting (τ : ℝ) : ℝ :=
  if τ ∈ Icc (4 * π / 3 - 2 * boxUnit) (4 * π / 3 + 2 * boxUnit) then
    1 / 2 + (-fingerTwist τ).arg / (2 * π) else upperTwist τ

/-- **The rotation and the twist along the circle with the finger.** -/
theorem isCircleRotation_finger : IsCircleRotation frame height (fingerCircle 0) 1 fingerRotation
    fingerTwisting (1 / 2) (1 / 4) := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  have hπ := Real.pi_gt_three
  refine isCircleRotation_modify isCircleRotation_circles.2
    (fingerMap.contMDiff.comp isCircleRotation_circles.2.1)
    (a' := 4 * π / 3 - 3 * boxUnit) (b' := 4 * π / 3 + 3 * boxUnit) (by linarith) (by linarith)
    (by linarith) (by linarith) (fun τ hτ h => fingerCircle_eq hτ h)
    (continuousOn_const.add (continuousOn_arg_comp continuous_fingerPairs.1
      fun τ hτ => (fingerPairs_mem hτ).1))
    (continuousOn_const.add (continuousOn_arg_comp continuous_fingerPairs.2.neg
      fun τ hτ => Or.inl (fingerPairs_mem hτ).2)) (fun τ hτ => isAngle_finger hτ) fun τ hτ _ => ?_
  have h1 := abs_lt.1 (abs_arg_turns_lt (fingerPairs_mem hτ).1)
  have h2 := abs_lt.1 (abs_arg_turns_lt (Or.inl (fingerPairs_mem hτ).2))
  have hτ' : π < τ ∧ τ < 2 * π := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h3 := rotAngle_mem hτ'.1 hτ'.2
  have h4 := abs_lt.1 (abs_arg_turns_lt (twistPair_upper ⟨by linarith [hτ'.1], hτ'.2⟩))
  rw [upperTwist, abs_lt, abs_lt]
  exact ⟨⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩,
    by linarith [h2.1, h4.2], by linarith [h2.2, h4.1]⟩

end FurtherProofs.KuperbergExponent
