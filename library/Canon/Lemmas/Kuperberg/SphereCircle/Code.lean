/-
The framed diagram of genus one of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.SphereCircle.Angles
import Canon.Lemmas.Kuperberg.SphereCircle.Presented
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The numbers of the diagram of genus one of the product of the 2-sphere and the circle

The diagram with the circles `Kuperberg.SphereCircle.lowerCircle` and
`Kuperberg.SphereCircle.upperCircle`, framed by `Kuperberg.SphereCircle.frame`, has no crossings,
a lower circle of total rotation `-1/2` and an upper circle of total rotation `1/2`.

## Main results

* `Kuperberg.SphereCircle.isFramedHeegaardCode`: the numbers of the diagram.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Module
open Kuperberg.IsPresentedFraming (modelCombing)

namespace Kuperberg.SphereCircle

/-- The inverse rotation is the transpose. -/
theorem turn_symm_apply (p : Space) (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (turn p).symm a i = ∑ k, turnMatrix (combing p) k i * a k := by
  show Matrix.toLpLin 2 2 (turnMatrix (combing p)).transpose a i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The entry of the rotation which enters the angle of rotation. -/
theorem turnMatrixOf_rotation {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h1 : b < 1) (x y : ℝ) :
    (turnMatrixOf a b c 0 1 * -y + turnMatrixOf a b c 1 1 * x) * turnMatrixOf a b c 2 2 -
        (turnMatrixOf a b c 0 2 * -y + turnMatrixOf a b c 1 2 * x) * turnMatrixOf a b c 2 1 =
      a * x + b * y := by
  have hD : 1 - b ≠ 0 := by linarith
  simp [turnMatrixOf]
  field_simp
  grind

/-- The last row of the rotation has length one. -/
theorem turnMatrixOf_row {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h1 : b < 1) :
    turnMatrixOf a b c 2 0 ^ 2 + turnMatrixOf a b c 2 1 ^ 2 + turnMatrixOf a b c 2 2 ^ 2 = 1 := by
  have hD : 1 - b ≠ 0 := by linarith
  simp [turnMatrixOf]
  field_simp
  grind

/-- The gradient of the height in the frame has length one on the surface. -/
theorem sum_frameGradient_sq {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hz : u 2 = 0) :
    ∑ i, frameGradient frame height (proj u) i ^ 2 = 1 := by
  rw [Fin.sum_univ_three, frameGradient_height hu hz, frameGradient_height hu hz,
    frameGradient_height hu hz]
  exact turnMatrixOf_row (sum_sq_of_norm (norm_combing _)) (combing_one_lt _)

/-- The direction of the point of a circle at the angle `τ`. -/
noncomputable def circleDir (ρ τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * Real.cos τ, ρ * Real.sin τ, 0]

/-- The point of a circle at the angle `τ`. -/
theorem circleAt_exp (R ρ τ : ℝ) : circleAt R ρ (Circle.exp τ) = proj (R • circleDir ρ τ) := by
  simp [circleAt, equator, circleDir, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The direction has length one. -/
theorem norm_circleDir {ρ : ℝ} (hρ : ρ ^ 2 = 1) (τ : ℝ) : ‖circleDir ρ τ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [circleDir, mul_pow, hρ, sq_abs]

/-- The combing along one of the two circles. -/
theorem combVec_circle {R ρ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1)) (τ : ℝ) :
    combVec R (circleDir ρ τ) =
      !₂[circPhi ρ τ * (ρ * Real.cos τ), circSecond ρ τ, -(ρ * Real.cos τ)] := by
  have e : profilePhi R (circleDir ρ τ 0) (circleDir ρ τ 1) = circPhi ρ τ ∧
      profileG R (circleDir ρ τ 1) = circleDir ρ τ 1 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [profilePhi, profileG, circPhi, circleDir]
      unfold discPhi
      ring
    · norm_num [profilePhi, profileG, circPhi, circleDir]
      unfold discPhi
      ring
  rw [combVec, e.1, e.2]
  ext i
  fin_cases i <;> simp [circleDir, circSecond]
  ring

/-- Rotation and twist of one of the two circles, from angles of its two pairs. -/
theorem isCircleRotation_circle {R ρ θ ψ₀ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1))
    {ϑ ψ : ℝ → ℝ} (hϑc : ContinuousOn ϑ (Ioo 0 (2 * π)))
    (hψc : ContinuousOn ψ (Ioo 0 (2 * π)))
    (hϑ : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (rotPair ρ τ).re (rotPair ρ τ).im (ϑ τ))
    (hψ : ∀ τ ∈ Ioo 0 (2 * π), IsAngle (twistPair ρ τ).re (twistPair ρ τ).im (ψ τ))
    (hϑ0 : Tendsto ϑ (𝓝[>] 0) (𝓝 0)) (hϑ1 : Tendsto ϑ (𝓝[<] (2 * π)) (𝓝 θ))
    (hψ0 : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (hψ1 : Tendsto ψ (𝓝[<] (2 * π)) (𝓝 (ψ₀ - ρ * θ)))
    (hz : ∀ z : ℤ, ψ₀ ≠ z) :
    IsCircleRotation frame height (circleAt R ρ) (-ρ) ϑ ψ θ ψ₀ := by
  have hρ : ρ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hR : R ∈ Icc (1 / 8 : ℝ) 8 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hR0 : 0 < R := by linarith [hR.1]
  have hs := norm_circleDir hρ
  have hne : ∀ τ, R • circleDir ρ τ ≠ 0 := fun τ =>
    smul_ne_zero hR0.ne' (norm_pos_iff.1 (by rw [hs]; exact one_pos))
  have hn : ∀ τ, ‖R • circleDir ρ τ‖ = R := fun τ => by
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  have hz2 : ∀ τ, (R • circleDir ρ τ) 2 = 0 := fun τ => by simp [circleDir]
  have hN : ∀ τ, ‖combVec R (circleDir ρ τ)‖ = circLength ρ τ := fun τ => by
    rw [combVec_circle h, EuclideanSpace.norm_eq, Fin.sum_univ_three, circLength]
    simp [mul_pow, hρ, sq_abs]
  have hpos : ∀ τ, 0 < circLength ρ τ := fun τ => by
    rw [← hN]
    exact norm_pos_iff.2 (combVec_ne_zero hR (hs τ))
  have hcomb : ∀ τ, combing (proj (R • circleDir ρ τ)) = (circLength ρ τ)⁻¹ •
      !₂[circPhi ρ τ * (ρ * Real.cos τ), circSecond ρ τ, -(ρ * Real.cos τ)] := fun τ => by
    rw [combing_proj hR (hs τ), hN, combVec_circle h]
  have hcurve : ∀ τ, HasDerivAt (fun s => R • circleDir ρ s)
      (R • !₂[-(ρ * Real.sin τ), ρ * Real.cos τ, 0]) τ := by
    intro τ
    have h1 : HasDerivAt (fun s => ![ρ * Real.cos s, ρ * Real.sin s, 0])
        ![-(ρ * Real.sin τ), ρ * Real.cos τ, 0] τ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using (Real.hasDerivAt_cos τ).const_mul ρ
      · simpa using (Real.hasDerivAt_sin τ).const_mul ρ
      · simpa using hasDerivAt_const τ (0 : ℝ)
    exact ((PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt τ h1).const_smul R
  have hV : ∀ τ, frameVelocity frame (circleAt R ρ) τ =
      (turn (proj (R • circleDir ρ τ))).symm !₂[-(ρ * Real.sin τ), ρ * Real.cos τ, 0] := by
    intro τ
    have e : (fun s : ℝ => circleAt R ρ (Circle.exp s)) = proj ∘ fun s => R • circleDir ρ s :=
      funext fun s => circleAt_exp R ρ s
    rw [frameVelocity, e, circleAt_exp]
    have hd : mfderiv 𝓘(ℝ, ℝ) model (proj ∘ fun s => R • circleDir ρ s) τ = _ :=
      mfderiv_comp τ (mdifferentiableAt_proj (hne τ))
        (hcurve τ).differentiableAt.mdifferentiableAt
    rw [hd, mfderiv_eq_fderiv]
    refine (congrArg (frame (proj (R • circleDir ρ τ))).symm (congrArg
      (mfderiv (𝓡 3) model proj (R • circleDir ρ τ))
      (show fderiv ℝ (fun s => R • circleDir ρ s) τ 1 = R • !₂[-(ρ * Real.sin τ), ρ * Real.cos τ, 0]
        by rw [(hcurve τ).hasFDerivAt.fderiv]; simp))).trans ?_
    refine (frame_symm_mfderiv (hne τ) _).trans ?_
    rw [hn, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  refine ⟨fun τ => ?_, hϑc, hψc, fun τ hτ => ?_, hϑ0, hϑ1, hψ0,
    by rwa [neg_mul, ← sub_eq_add_neg], hz, ?_⟩
  · have e : (fun s : ℝ => circleAt R ρ (Circle.exp s)) = proj ∘ fun s => R • circleDir ρ s :=
      funext fun s => circleAt_exp R ρ s
    rw [e]
    refine ContMDiffAt.comp τ (contMDiffAt_proj (hne τ)) (ContDiff.contMDiff ?_).contMDiffAt
    unfold circleDir
    refine ContDiff.const_smul R ((contDiff_piLp (p := 2)).2 fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const
  · set n := combing (proj (R • circleDir ρ τ)) with hn'
    have hsum := sum_sq_of_norm (norm_combing (proj (R • circleDir ρ τ)))
    have hb := combing_one_lt (proj (R • circleDir ρ τ))
    have c0 : n 0 = (circLength ρ τ)⁻¹ * (circPhi ρ τ * (ρ * Real.cos τ)) := by
      rw [hn', hcomb]; simp
    have c1 : n 1 = (circLength ρ τ)⁻¹ * circSecond ρ τ := by rw [hn', hcomb]; simp
    have c2 : n 2 = (circLength ρ τ)⁻¹ * -(ρ * Real.cos τ) := by rw [hn', hcomb]; simp
    rw [circleAt_exp, sum_frameGradient_sq (hne τ) (hz2 τ), Real.sqrt_one, mul_one,
      frameGradient_height (hne τ) (hz2 τ), frameGradient_height (hne τ) (hz2 τ), hV,
      turn_symm_apply, turn_symm_apply, turn_symm_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, add_zero, turnMatrix]
    rw [turnMatrixOf_rotation hsum hb]
    constructor
    · have hre : turnMatrixOf (n 0) (n 1) (n 2) 0 0 * -(ρ * Real.sin τ) +
          turnMatrixOf (n 0) (n 1) (n 2) 1 0 * (ρ * Real.cos τ) =
          (circLength ρ τ)⁻¹ * (rotPair ρ τ).re := by
        simp [turnMatrixOf, rotPair, c0, c1, circSecond]
        linear_combination (Real.cos τ * Real.sin τ * (circLength ρ τ)⁻¹) * hρ
      have him : n 0 * (ρ * Real.cos τ) + n 1 * (ρ * Real.sin τ) =
          (circLength ρ τ)⁻¹ * (rotPair ρ τ).im := by
        have hf : circPhi ρ τ + Real.sin τ ^ 2 = (rotPair ρ τ).im := by
          simp [rotPair, circPhi, discPhi]
          linear_combination (-(ρ * Real.sin τ ^ 3 / 2) - Real.sin τ ^ 2) * hρ
        rw [← hf]
        simp [c0, c1, circSecond]
        linear_combination ((circLength ρ τ)⁻¹ * (circPhi ρ τ * Real.cos τ ^ 2 +
          (circPhi ρ τ + 1) * Real.sin τ ^ 2)) * hρ +
          ((circLength ρ τ)⁻¹ * circPhi ρ τ) * Real.sin_sq_add_cos_sq τ
      rw [hre, him]
      exact (hϑ τ hτ).smul (inv_pos.2 (hpos τ))
    · have hD : 0 < circLength ρ τ ^ 2 * (1 - n 1) :=
        mul_pos (pow_pos (hpos τ) 2) (by linarith)
      have hL : circLength ρ τ ^ 2 =
          circPhi ρ τ ^ 2 * Real.cos τ ^ 2 + circSecond ρ τ ^ 2 + Real.cos τ ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hl := (hpos τ).ne'
      have h1n : 1 - n 1 ≠ 0 := by linarith
      have hre : turnMatrixOf (n 0) (n 1) (n 2) 2 1 =
          (circLength ρ τ ^ 2 * (1 - n 1))⁻¹ * (twistPair ρ τ).re := by
        simp [turnMatrixOf, twistPair, c0, c2]
        field_simp
        linear_combination (circPhi ρ τ * Real.cos τ ^ 2) * hρ
      have him : turnMatrixOf (n 0) (n 1) (n 2) 2 2 =
          (circLength ρ τ ^ 2 * (1 - n 1))⁻¹ * (twistPair ρ τ).im := by
        simp [turnMatrixOf, twistPair, c2]
        field_simp
        rw [c1]
        field_simp
        linear_combination hL - (Real.cos τ ^ 2) * hρ
      rw [hre, him]
      exact (hψ τ hτ).smul (inv_pos.2 hD)
  · have h1 : circleAt R ρ 1 = proj (R • circleDir ρ 0) := by
      rw [← circleAt_exp, Circle.exp_zero]
    rw [h1, frameGradient_height (hne 0) (hz2 0), frameGradient_height (hne 0) (hz2 0),
      frameGradient_height (hne 0) (hz2 0), turnMatrix, hcomb]
    have hl : circLength ρ 0 = 1 := by simp [circLength, circSecond, circPhi, discPhi]
    simp [turnMatrixOf, circSecond, circPhi, discPhi, hl, hρ]
    rintro rfl
    norm_num at hρ

/-- A continuous pair which is never opposite to a reference direction gives a combing index. -/
theorem hasCombingIndex_of_slitPlane {χ : EuclideanSpace ℝ (Fin 3) → Space}
    (hχ : ContMDiff (𝓡 3) model ∞ χ) {w : ℤ} {a₀ : ℝ → ℝ} (hc : Continuous a₀)
    (hp : ∀ s, a₀ (s + 2 * π) = a₀ s + w) {P : ℝ → Fin 2 → ℝ}
    (hP : ∀ s, P s 0 = (frame (χ !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) model χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 0 (1 : ℝ))) 0 ∧
      P s 1 = (frame (χ !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) model χ !₂[Real.cos s, Real.sin s, 0] (EuclideanSpace.single 1 (1 : ℝ))) 0)
    (hne : ∀ s, (⟨P s 0 * Real.cos (2 * π * a₀ s) + P s 1 * Real.sin (2 * π * a₀ s),
      P s 1 * Real.cos (2 * π * a₀ s) - P s 0 * Real.sin (2 * π * a₀ s)⟩ : ℂ) ∈
        Complex.slitPlane) :
    HasCombingIndex frame χ w := by
  set Z : ℝ → ℂ := fun s => ⟨P s 0 * Real.cos (2 * π * a₀ s) + P s 1 * Real.sin (2 * π * a₀ s),
      P s 1 * Real.cos (2 * π * a₀ s) - P s 0 * Real.sin (2 * π * a₀ s)⟩
  have hcir : Continuous fun s : ℝ => (!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [Real.continuous_cos, Real.continuous_sin, continuous_const]
  have hc0 : Continuous fun s => P s 0 := by
    simp only [fun s => (hP s).1]
    exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      (continuous_frame_symm_mfderiv isFraming_frame hχ _)).comp hcir
  have hc1 : Continuous fun s => P s 1 := by
    simp only [fun s => (hP s).2]
    exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      (continuous_frame_symm_mfderiv isFraming_frame hχ _)).comp hcir
  have hZ : Continuous Z := by
    have h : Continuous fun s => (P s 0 * Real.cos (2 * π * a₀ s) +
        P s 1 * Real.sin (2 * π * a₀ s),
        P s 1 * Real.cos (2 * π * a₀ s) - P s 0 * Real.sin (2 * π * a₀ s)) := by
      fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h
  have hper : ∀ s, Z (s + 2 * π) = Z s := by
    intro s
    have e : 2 * π * a₀ (s + 2 * π) = 2 * π * a₀ s + (w : ℝ) * (2 * π) := by rw [hp]; ring
    have e0 : P (s + 2 * π) 0 = P s 0 ∧ P (s + 2 * π) 1 = P s 1 := by
      rw [(hP _).1, (hP _).2, (hP _).1, (hP _).2, Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact ⟨rfl, rfl⟩
    simp only [Z, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, e0.1, e0.2]
  refine ⟨fun s => a₀ s + (Z s).arg / (2 * π), ?_, fun s => ?_, fun s => ?_⟩
  · exact hc.add (continuousOn_univ.1 (continuousOn_arg_comp hZ fun s _ => hne s))
  · show a₀ (s + 2 * π) + (Z (s + 2 * π)).arg / (2 * π) = a₀ s + (Z s).arg / (2 * π) + w
    rw [hper, hp]
    ring
  · rw [← (hP s).1, ← (hP s).2]
    obtain ⟨h1, h2⟩ := isAngle_arg (Complex.slitPlane_ne_zero (hne s))
    set b := (Z s).arg / (2 * π)
    have hsc := Real.sin_sq_add_cos_sq (2 * π * a₀ s)
    show IsAngle _ _ (a₀ s + b)
    rw [IsAngle, show 2 * π * (a₀ s + b) = 2 * π * a₀ s + 2 * π * b by ring, Real.sin_add,
      Real.cos_add]
    exact ⟨by linear_combination h1, by linarith [h2]⟩

/-- Where a pair has as second coordinate a positive multiple of the sine, and where the first
coordinate is opposite to the cosine when the sine vanishes, the reference `(-cos, sin)` is
never opposite. -/
theorem slitPlane_of_saddle {X Y g s : ℝ} (hg : 0 < g) (hY : Y = g * Real.sin s)
    (hX : Real.sin s = 0 → X * Real.cos s < 0) :
    (⟨X * -Real.cos s + Y * Real.sin s, Y * -Real.cos s - X * Real.sin s⟩ : ℂ) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : Y * -Real.cos s - X * Real.sin s = 0
  · refine Or.inl ?_
    show 0 < X * -Real.cos s + Y * Real.sin s
    rcases eq_or_ne (Real.sin s) 0 with h0 | h0
    · rw [h0]
      linarith [hX h0]
    · have hX' : X = -(g * Real.cos s) := by
        have : Real.sin s * (X + g * Real.cos s) = 0 := by rw [hY] at h; linear_combination -h
        linarith [(mul_eq_zero.1 this).resolve_left h0]
      have := Real.sin_sq_add_cos_sq s
      rw [hX', hY]
      nlinarith
  · exact Or.inr h

/-- The chart at a base point. -/
noncomputable def baseChart (R ρ : ℝ) : EuclideanSpace ℝ (Fin 3) → Space :=
  boxChart !₂[R * ρ, 0, 0] ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The conditions on the chart at a base point. -/
theorem isBox_base {R ρ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1)) :
    IsBox !₂[R * ρ, 0, 0] ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      5 (1 / 2) := by
  have hc : ‖(!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = R := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨?_, by norm_num, rfl, fun x => by simp, fun x hx => ?_⟩
  · show 0 < LinearMap.det ((1 / 2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  · have h1 := norm_add_le (!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3)) ((1 / 2 : ℝ) • x)
    have h2 := norm_sub_le_norm_add (!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3)) ((1 / 2 : ℝ) • x)
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at h1 h2
    have hx' : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨by linarith, by linarith, by norm_num⟩

/-- The combing near a base point has a positive second coefficient, and its first coefficient
changes its sign along the axis of the chart. -/
theorem combing_near_base {R ρ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1))
    {N x y : ℝ} (hN : R - 1 / 2 ≤ N) (hN' : N ≤ R + 1 / 2) (hs : x ^ 2 + y ^ 2 = 1)
    (hx : 0 < ρ * x) (hy : |y| ≤ 1 / 12) :
    ∃ m φ : ℝ, 0 < m ∧ -1 < φ ∧ combing (proj (N • !₂[x, y, 0])) 0 = m * (φ * x) ∧
      combing (proj (N • !₂[x, y, 0])) 1 = m * ((φ + 1) * y) ∧
      (y = 0 → (N = R - 1 / 2 → 0 < φ) ∧ (N = R + 1 / 2 → φ < 0)) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have hy3 : -(1 / 100) ≤ -(y ^ 3) / 2 - y ^ 2 := by nlinarith
  set s : EuclideanSpace ℝ (Fin 3) := !₂[x, y, 0] with hs'
  have hn : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [hs', sq_abs, hs]
  suffices H : ∃ R' φ, R' ∈ Icc (1 / 8 : ℝ) 8 ∧ proj (N • s) = proj (R' • s) ∧
      profilePhi R' x y = φ ∧ profileG R' y = y ∧ -1 < φ ∧
      (y = 0 → (N = R - 1 / 2 → 0 < φ) ∧ (N = R + 1 / 2 → φ < 0)) by
    obtain ⟨R', φ, hR', hp, hφ, hG, h1, h2⟩ := H
    refine ⟨‖combVec R' s‖⁻¹, φ, inv_pos.2 (norm_pos_iff.2 (combVec_ne_zero hR' hn)), h1, ?_, ?_,
      h2⟩
    · rw [hp, combing_proj hR' hn]
      simp [combVec, hs', hφ]
    · rw [hp, combing_proj hR' hn]
      simp [combVec, hs', hφ, hG]
      ring_nf
      exact Or.inl trivial
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨N, _, ⟨by linarith, by linarith⟩, rfl, rfl, ?_, ?_, fun hy0 => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [profileG, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith)]
    · rw [profilePhi, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith)]
      unfold discPhi
      split_ifs with h7 <;> nlinarith
    · subst hy0 e
      have : x = 1 := by
        rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with e | e <;> linarith
      norm_num [profilePhi, discPhi, this]
    · subst hy0 e
      have : x = 1 := by
        rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with e | e <;> linarith
      norm_num [profilePhi, discPhi, this]
  · have hx0 : x < 0 := by linarith
    have hx9 : x ≤ -(9 / 10) := by nlinarith
    rcases le_or_gt N 8 with h8 | h8
    · refine ⟨N, _, ⟨by linarith, h8⟩, rfl, rfl, ?_, ?_, fun hy0 => ⟨fun e => ?_, fun e => ?_⟩⟩
      · rw [profileG, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_neg (by linarith)]
      · rw [profilePhi, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
        unfold discPhi
        linarith
      · subst hy0 e
        have : x = -1 := by
          rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with e | e <;> linarith
        norm_num [profilePhi, discPhi, this]
      · linarith
    · refine ⟨N / 64, _, ⟨by linarith, by linarith⟩, ?_, rfl, ?_, ?_,
        fun hy0 => ⟨fun e => ?_, fun e => ?_⟩⟩
      · have hne : N • s ≠ 0 := smul_ne_zero (by linarith) (norm_pos_iff.1 (by rw [hn]; exact one_pos))
        rw [← proj_zpow_smul hne (-1), smul_smul, zpow_neg_one, div_eq_inv_mul]
      · rw [profileG, if_pos (by linarith)]
      · rw [profilePhi, if_pos (by linarith)]
        unfold discPhi
        nlinarith
      · linarith
      · subst hy0 e
        have : x = -1 := by
          rcases sq_eq_one_iff.1 (show x ^ 2 = 1 by linarith) with e | e <;> linarith
        norm_num [profilePhi, discPhi, this]

/-- The chart at a base point shows a zero of index `-1`. -/
theorem isBaseChart_base {R ρ : ℝ} (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1)) :
    IsBaseChart orientation frame height (baseChart R ρ) ∧
      baseChart R ρ 0 = circleAt R ρ 1 := by
  have hbox := isBox_base h
  have hR : 7 ≤ R ∧ R ≤ 8 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hρ : ρ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hcR : ‖(!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = R := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [mul_pow, hρ, Real.sqrt_sq (show 0 ≤ R by linarith)]
  refine ⟨⟨isSurfaceChart_boxChart hbox, fun v hv hzero => ?_, ?_⟩, ?_⟩
  · obtain ⟨hv2, hv1⟩ := hv
    set u : EuclideanSpace ℝ (Fin 3) := !₂[R * ρ, 0, 0] + (1 / 2 : ℝ) • v with hu
    have hp : baseChart R ρ v = proj u := boxChart_eq hv1
    have hub : R - 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ R + 1 / 2 := by
      have h1 := norm_add_le (!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3)) ((1 / 2 : ℝ) • v)
      have h2 := norm_sub_le_norm_add (!₂[R * ρ, 0, 0] : EuclideanSpace ℝ (Fin 3)) ((1 / 2 : ℝ) • v)
      rw [hcR, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith [hR.1])
    have hh : height (proj u) = 0 := by
      rw [height_proj hu0]
      simp [hu, hv2]
    rw [hp] at hzero
    have key : ∀ X : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖X‖ → ‖X‖ ≤ 8 → proj u = proj X → u = X :=
      fun X h1 h2 e => eq_of_proj_eq hu0 (norm_pos_iff.1 (by linarith)) e (by linarith)
        (by linarith)
    have hcirc : ∀ (R' ρ' : ℝ), R' = 7 ∧ ρ' = 1 ∨ R' = 8 ∧ ρ' = -1 →
        proj u = circleAt R' ρ' 1 → v = 0 := by
      intro R' ρ' h' e
      have hX : R' • equator ρ' 1 = !₂[R' * ρ', 0, 0] := by
        ext i
        fin_cases i <;> simp [equator]
      rw [circleAt, hX] at e
      have hn' : ‖(!₂[R' * ρ', 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = R' := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hR' : 7 ≤ R' ∧ R' ≤ 8 := by rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      have eu := key _ (by rw [hn']; linarith) (by rw [hn']; linarith) e
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) eu
      simp [hu] at e0
      have hv0 : -1 ≤ v 0 ∧ v 0 ≤ 1 := abs_le.1 ((PiLp.norm_apply_le v 0).trans hv1)
      have hvR : R * ρ = R' * ρ' := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num at e0 ⊢ <;> linarith
      rw [hu, hvR, add_eq_left] at eu
      exact (smul_eq_zero.1 eu).resolve_left (by norm_num)
    rcases eq_of_isCombingZero hh hzero with e | e | ⟨σ, hσ, e⟩
    · exact hcirc 7 1 (Or.inl ⟨rfl, rfl⟩) e
    · exact hcirc 8 (-1) (Or.inr ⟨rfl, rfl⟩) e
    · exfalso
      have hn1 : ‖centre σ‖ = 1 := norm_centre (by rcases hσ with rfl | rfl <;> norm_num)
      have eu := key _ hn1.ge (by rw [hn1]; norm_num) e
      rw [eu, hn1] at hub
      linarith [hR.1, hub.1]
  · refine hasCombingIndex_of_slitPlane (isSurfaceChart_boxChart hbox).1
      (a₀ := fun s => 1 / 2 - s / (2 * π)) (by fun_prop) (fun s => by field_simp; ring)
      (P := fun s => ![_, _]) (fun s => ⟨rfl, rfl⟩) fun s => ?_
    have e : 2 * π * (1 / 2 - s / (2 * π)) = π - s := by field_simp
    rw [e, Real.cos_pi_sub, Real.sin_pi_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set v : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0] with hv
    have hvn : ‖v‖ ≤ 1 := le_of_eq (by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [hv, sq_abs])
    rw [hbox.frame_symm_boxChart hvn, hbox.frame_symm_boxChart hvn]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    set u : EuclideanSpace ℝ (Fin 3) := !₂[R * ρ, 0, 0] + (1 / 2 : ℝ) • v with hu
    have hsum := Real.sin_sq_add_cos_sq s
    have hN2 : ‖u‖ ^ 2 = (R * ρ + Real.cos s / 2) ^ 2 + (Real.sin s / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [hu, hv, mul_pow, sq_abs]
      ring
    have hc1 := Real.neg_one_le_cos s
    have hc2 := Real.cos_le_one s
    have hρc : -1 ≤ ρ * Real.cos s ∧ ρ * Real.cos s ≤ 1 := by
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> constructor <;> linarith
    have hN : R - 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ R + 1 / 2 := by
      have hN4 : ‖u‖ ^ 2 = R ^ 2 + R * (ρ * Real.cos s) + 1 / 4 := by
        rw [hN2]
        linear_combination R ^ 2 * hρ + hsum / 4
      constructor <;>
        nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_left hρc.1 (show 0 ≤ R by linarith),
          mul_le_mul_of_nonneg_left hρc.2 (show 0 ≤ R by linarith)]
    have hN0 : 0 < ‖u‖ := by linarith [hR.1]
    set x := ‖u‖⁻¹ * (R * ρ + Real.cos s / 2) with hx
    set y := ‖u‖⁻¹ * (Real.sin s / 2) with hy
    have hus : u = ‖u‖ • !₂[x, y, 0] := by
      ext i
      fin_cases i
      · show u 0 = ‖u‖ * x
        rw [hx, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
        simp [hu, hv]
        ring
      · show u 1 = ‖u‖ * y
        rw [hy, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
        simp [hu, hv]
        ring
      · simp [hu, hv]
    obtain ⟨m, φ, hm, hφ, e0, e1, hsign⟩ := combing_near_base h hN.1 hN.2
      (x := x) (y := y)
      (by rw [hx, hy, mul_pow, mul_pow, ← mul_add, ← hN2]; field_simp)
      (by
        rw [hx, mul_left_comm]
        refine mul_pos (inv_pos.2 hN0) ?_
        rw [mul_add, mul_left_comm, ← sq, hρ, mul_one]
        linarith [hρc.1])
      (by
        rw [hy, abs_mul, abs_of_pos (inv_pos.2 hN0), inv_mul_le_iff₀ hN0, abs_div,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        linarith [Real.abs_sin_le_one s, hN.1])
    rw [← hus] at e0 e1
    simp only [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
      e0, e1]
    refine slitPlane_of_saddle (g := ‖u‖⁻¹ * (1 / 2) * m * (φ + 1) * (‖u‖⁻¹ / 2)) ?_ ?_ fun h0 => ?_
    · have : 0 < φ + 1 := by linarith
      positivity
    · rw [hy]
      ring
    · have hy0 : y = 0 := by rw [hy, h0]; ring
      obtain ⟨hlow, hhigh⟩ := hsign hy0
      have hc : Real.cos s = 1 ∨ Real.cos s = -1 :=
        sq_eq_one_iff.1 (by rw [h0] at hsum; linarith)
      have hN3 : ‖u‖ = R + ρ * Real.cos s / 2 := by
        rw [← sq_eq_sq₀ hN0.le (by linarith [hρc.1]), hN2, h0]
        linear_combination (R ^ 2 - Real.cos s ^ 2 / 4) * hρ
      have hm' : 0 < ‖u‖⁻¹ * (1 / 2) * m := by positivity
      have hxs : 0 < ρ * x := by
        rw [hx, mul_left_comm]
        refine mul_pos (inv_pos.2 hN0) ?_
        rw [mul_add, mul_left_comm, ← sq, hρ, mul_one]
        linarith [hρc.1]
      have key : φ * (ρ * Real.cos s) < 0 := by
        rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hc with hc | hc <;> rw [hc] at hN3 ⊢
        · linarith [hhigh (by linarith)]
        · linarith [hlow (by linarith)]
        · linarith [hlow (by linarith)]
        · linarith [hhigh (by linarith)]
      have e : ‖u‖⁻¹ * (1 / 2 * (m * (φ * x))) * Real.cos s =
          (‖u‖⁻¹ * (1 / 2) * m) * ((φ * (ρ * Real.cos s)) * (ρ * x)) := by
        linear_combination (-(‖u‖⁻¹ * (1 / 2) * m * φ * x * Real.cos s)) * hρ
      rw [e]
      exact mul_neg_of_pos_of_neg hm' (mul_neg_of_neg_of_pos key hxs)
  · rw [baseChart, boxChart_eq (by simp), circleAt]
    congr 1
    ext i
    fin_cases i <;> simp [equator]

/-- The point of the chart around the centres which a fan leaves. -/
noncomputable def pairPoint (σ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[0, σ / 2, 0]

/-- The two points lie on the circle of radius `1/2`. -/
theorem norm_pairPoint {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖pairPoint σ‖ = 1 / 2 := by
  rw [pairPoint, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  rcases hσ with rfl | rfl <;> simp

/-- The image of the point is the centre of the fan. -/
theorem indexLin_pairPoint (σ : ℝ) :
    !₂[0, fanH, 0] + indexLin (pairPoint σ) = centre σ := by
  ext i
  fin_cases i <;> simp [indexLin_apply, pairPoint, centre]
  ring

/-- The small chart around the centre of a fan. -/
noncomputable def centreChart (σ : ℝ) : EuclideanSpace ℝ (Fin 3) → Space :=
  boxChart (centre σ) ((1 / 4 : ℝ) • indexLin)

/-- A point of the small chart, read in the chart around both centres. -/
theorem centre_add (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    centre σ + ((1 / 4 : ℝ) • indexLin) x =
      !₂[0, fanH, 0] + indexLin (pairPoint σ + (1 / 4 : ℝ) • x) := by
  rw [map_add, ← add_assoc, indexLin_pairPoint, map_smul]
  rfl

/-- The conditions on the small chart. -/
theorem isBox_centre {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsBox (centre σ) ((1 / 4 : ℝ) • indexLin) (1 / 6) (1 / 4 * (2 * fanQ)) := by
  refine ⟨?_, by norm_num [fanQ], rfl, fun x => by simp [indexLin_apply, mul_assoc],
    fun x hx => ?_⟩
  · show 0 < LinearMap.det ((1 / 4 : ℝ) • indexLin.toLinearMap)
    rw [LinearMap.det_smul]
    exact mul_pos (by positivity) isBox_indexLin.1
  · have h : ‖pairPoint σ + (1 / 4 : ℝ) • x‖ ^ 2 ≤ 3 := by
      have h1 := norm_add_le (pairPoint σ) ((1 / 4 : ℝ) • x)
      rw [norm_pairPoint hσ, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] at h1
      have hx2 : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
      nlinarith [norm_nonneg (pairPoint σ + (1 / 4 : ℝ) • x)]
    rw [centre_add]
    obtain ⟨h1, h2, -⟩ := indexLin_band h
    exact ⟨by linarith, by linarith, by norm_num⟩

/-- The centre of a fan is a zero of the projection of the combing, of the type of its side. -/
theorem frameGradient_centre {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsCombingZero frame height (proj (centre σ)) ∧
      frameGradient frame height (proj (centre σ)) 0 = σ := by
  have hu : centre σ ≠ 0 :=
    norm_pos_iff.1 (by rw [norm_centre (by rcases hσ with rfl | rfl <;> norm_num)]; exact one_pos)
  have hz : centre σ 2 = 0 := rfl
  have hm : modelCombing (pairPoint σ) = !₂[0, 0, σ / 2] := by
    ext i
    rcases hσ with rfl | rfl <;> fin_cases i <;> simp [modelCombing, pairPoint] <;> norm_num
  have hc : combing (proj (centre σ)) = !₂[0, 0, σ] := by
    rw [← indexLin_pairPoint σ, combing_indexLin (by rw [norm_pairPoint hσ]; norm_num), hm,
      norm_indexLin]
    have hn : ‖(!₂[0, 0, σ / 2] : EuclideanSpace ℝ (Fin 3))‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      rcases hσ with rfl | rfl <;> simp
    rw [hn]
    ext i
    fin_cases i <;> simp [indexLin_apply]
    norm_num [fanQ]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [frameGradient_height hu hz, turnMatrix, hc] <;>
    simp [turnMatrixOf]
  rcases hσ with rfl | rfl <;> norm_num

/-- The small chart around the centre of a fan shows a zero of index `1`. -/
theorem isZeroChart_centre {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsZeroChart orientation frame height (centreChart σ) 1 ∧
      centreChart σ 0 = proj (centre σ) := by
  have hbox := isBox_centre hσ
  have hsurf := isSurfaceChart_boxChart hbox
  have h0 : centreChart σ 0 = proj (centre σ) := by
    rw [centreChart, boxChart_eq (by simp), map_zero, add_zero]
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 →
      ‖pairPoint σ + (1 / 4 : ℝ) • v‖ ≤ 1 := fun v hv => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pairPoint hσ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
    linarith
  have hread : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 →
      centreChart σ v = indexChart (pairPoint σ + (1 / 4 : ℝ) • v) := fun v hv => by
    rw [centreChart, boxChart_eq hv, centre_add, indexChart, boxChart_eq (hnorm v hv)]
  refine ⟨⟨hsurf, fun v hv hz => ?_, ?_⟩, h0⟩
  · have hh : height (centreChart σ v) = 0 := by
      have h := hsurf.2.2.2 v
      rw [hv.1, sign_zero, sign_eq_zero_iff] at h
      exact h
    have hw := hnorm v hv.2
    rcases eq_of_isCombingZero hh hz with e | e | ⟨τ, hτ, e⟩
    · rw [hread v hv.2] at e
      exact absurd e (indexChart_ne_circle hw 0 1).1
    · rw [hread v hv.2] at e
      exact absurd e (indexChart_ne_circle hw 0 1).2
    · rw [hread v hv.2, ← indexLin_pairPoint τ,
        ← boxChart_eq (c := !₂[0, fanH, 0]) (T := indexLin)
          (by rw [norm_pairPoint hτ]; norm_num)] at e
      have e' := (isSurfaceChart_boxChart isBox_indexLin).2.1 e
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) e'
      simp [pairPoint] at e1
      have hv1 := abs_le.1 ((PiLp.norm_apply_le v 1).trans hv.2)
      have hστ : σ = τ := by
        rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
          first | rfl | (exfalso; linarith [hv1.1, hv1.2])
      rw [hστ, add_eq_left] at e'
      exact (smul_eq_zero.1 e').resolve_left (by norm_num)
  · refine hasCombingIndex_of_slitPlane hsurf.1 (a₀ := fun s => s / (2 * π) - σ / 4)
      (by fun_prop) (fun s => by field_simp; ring) (P := fun s => ![_, _])
      (fun s => ⟨rfl, rfl⟩) fun s => ?_
    have e : 2 * π * (s / (2 * π) - σ / 4) = s - σ * (π / 2) := by
      field_simp
      ring
    have es : Real.cos (s - σ * (π / 2)) = σ * Real.sin s ∧
        Real.sin (s - σ * (π / 2)) = -(σ * Real.cos s) := by
      rcases hσ with rfl | rfl <;>
        simp [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    rw [e, es.1, es.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set v : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0] with hv
    have hvn : ‖v‖ ≤ 1 := le_of_eq (by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [hv, sq_abs])
    rw [hbox.frame_symm_boxChart hvn, hbox.frame_symm_boxChart hvn, centre_add]
    set w := pairPoint σ + (1 / 4 : ℝ) • v with hw
    have hw3 : ‖w‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg w, hnorm v hvn]
    rw [combing_indexLin hw3]
    have ha : 0 < ‖!₂[0, fanH, 0] + indexLin w‖⁻¹ := inv_pos.2 (by
      linarith [(indexLin_band hw3).1])
    have hsc := Real.sin_sq_add_cos_sq s
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hm0 : modelCombing w 0 = σ * Real.sin s / 4 + (Real.sin s ^ 2 - Real.cos s ^ 2) / 16 := by
      simp [modelCombing, hw, hv, pairPoint]
      linear_combination hσ2 / 4
    have hm1 : modelCombing w 1 = -(σ * Real.cos s) / 4 - Real.sin s * Real.cos s / 8 := by
      simp [modelCombing, hw, hv, pairPoint]
      ring
    have hσs : -1 ≤ σ * Real.sin s := by
      rcases hσ with rfl | rfl <;> linarith [Real.neg_one_le_sin s, Real.sin_le_one s]
    have hb : 0 < ‖indexLin (modelCombing w)‖⁻¹ := by
      refine inv_pos.2 ?_
      rw [norm_indexLin]
      refine mul_pos (by norm_num [fanQ]) (norm_pos_iff.2 fun h => ?_)
      rw [h] at hm0 hm1
      simp at hm0 hm1
      nlinarith
    have i0 : ∀ m, inner ℝ (indexLin m) (((1 / 4 : ℝ) • indexLin) (EuclideanSpace.single 0 1)) =
        1 / 4 * (2 * fanQ) ^ 2 * m 0 := fun m => by
      simp [indexLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have i1 : ∀ m, inner ℝ (indexLin m) (((1 / 4 : ℝ) • indexLin) (EuclideanSpace.single 1 1)) =
        1 / 4 * (2 * fanQ) ^ 2 * m 1 := fun m => by
      simp [indexLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    simp only [inner_smul_left, conj_trivial, i0, i1, hm0, hm1]
    refine Or.inl ?_
    show (0 : ℝ) < _
    generalize ‖!₂[0, fanH, 0] + indexLin w‖⁻¹ = a at ha ⊢
    generalize ‖indexLin (modelCombing w)‖⁻¹ = b at hb ⊢
    have hk : (0 : ℝ) < 1 / 4 * (2 * fanQ) ^ 2 := by norm_num [fanQ]
    have hpos : 0 < a * b * (1 / 4 * (2 * fanQ) ^ 2) * (1 / 4 + σ * Real.sin s / 16) :=
      mul_pos (mul_pos (mul_pos ha hb) hk) (by linarith)
    set K := a * b * (1 / 4 * (2 * fanQ) ^ 2)
    linear_combination hpos - (K * (Real.sin s ^ 2 / 4 + Real.cos s ^ 2 / 4)) * hσ2
      - (K * (1 / 4 + σ * Real.sin s / 16)) * hsc

/-- The disc of the chart around the centres holds the two centres and no other zero. -/
theorem isOppositePair_indexChart : IsOppositePair orientation frame height indexChart := by
  obtain ⟨hu, hu0⟩ := isZeroChart_centre (σ := 1) (Or.inl rfl)
  obtain ⟨hl, hl0⟩ := isZeroChart_centre (σ := -1) (Or.inr rfl)
  obtain ⟨zu, gu⟩ := frameGradient_centre (σ := 1) (Or.inl rfl)
  obtain ⟨zl, gl⟩ := frameGradient_centre (σ := -1) (Or.inr rfl)
  have hmem : ∀ σ, (σ = 1 ∨ σ = -1) → proj (centre σ) ∈ indexChart '' unitDisc := fun σ hσ =>
    ⟨pairPoint σ, ⟨rfl, by rw [norm_pairPoint hσ]; norm_num⟩,
      by rw [indexChart, boxChart_eq (by rw [norm_pairPoint hσ]; norm_num), indexLin_pairPoint]⟩
  refine ⟨centreChart 1, centreChart (-1), hu, hl, by rw [hu0, gu]; exact one_pos,
    by rw [hl0, gl]; norm_num, ?_⟩
  rw [hu0, hl0]
  ext p
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hz⟩
    have hh : height (indexChart v) = 0 := by
      have h := (isSurfaceChart_boxChart isBox_indexLin).2.2.2 v
      rw [hv.1, sign_zero, sign_eq_zero_iff] at h
      exact h
    rcases eq_of_isCombingZero hh hz with e | e | ⟨σ, hσ, e⟩
    · exact absurd e (indexChart_ne_circle hv.2 0 1).1
    · exact absurd e (indexChart_ne_circle hv.2 0 1).2
    · rcases hσ with rfl | rfl
      · exact Or.inl e
      · exact Or.inr e
  · rintro (rfl | rfl)
    · exact ⟨hmem 1 (Or.inl rfl), zu⟩
    · exact ⟨hmem (-1) (Or.inr rfl), zl⟩

/-- The chart around the centres shows the zero of index `2`. -/
theorem isIndexTwoChart_indexChart : IsIndexTwoChart orientation frame height indexChart := by
  refine isIndexTwoChart_of_hasCombingIndex isFraming_frame
    (isSurfaceChart_boxChart isBox_indexLin) ?_ isOppositePair_indexChart
  refine hasCombingIndex_of_slitPlane (isSurfaceChart_boxChart isBox_indexLin).1
    (a₀ := fun s => s / π + 1 / 2) (by fun_prop) (fun s => by field_simp; ring)
    (P := fun s => ![_, _]) (fun s => ⟨rfl, rfl⟩) fun s => ?_
  have e : 2 * π * (s / π + 1 / 2) = 2 * s + π := by field_simp
  rw [e, Real.cos_add_pi, Real.sin_add_pi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  set v : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0] with hv
  have hvn : ‖v‖ ≤ 1 := le_of_eq (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [hv, sq_abs])
  have hv3 : ‖v‖ ^ 2 ≤ 3 := by nlinarith [norm_nonneg v]
  rw [isBox_indexLin.frame_symm_boxChart hvn, isBox_indexLin.frame_symm_boxChart hvn,
    combing_indexLin hv3]
  have hu : 0 < ‖!₂[0, fanH, 0] + indexLin v‖⁻¹ := inv_pos.2 (by
    linarith [(indexLin_band hv3).1])
  have hm : modelCombing v ≠ 0 := by
    intro h
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
    simp [modelCombing, hv] at e0 e1 e2
    rw [e2] at e0
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hl : 0 < ‖indexLin (modelCombing v)‖⁻¹ := inv_pos.2 (by
    rw [norm_indexLin]
    exact mul_pos (by norm_num [fanQ]) (norm_pos_iff.2 hm))
  have i0 : ∀ m, inner ℝ (indexLin m) (indexLin (EuclideanSpace.single 0 1)) =
      (2 * fanQ) ^ 2 * m 0 := fun m => by
    simp [indexLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have i1 : ∀ m, inner ℝ (indexLin m) (indexLin (EuclideanSpace.single 1 1)) =
      (2 * fanQ) ^ 2 * m 1 := fun m => by
    simp [indexLin_apply, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp only [inner_smul_left, conj_trivial, i0, i1]
  refine Or.inl ?_
  show (0 : ℝ) < _
  have hm0 : modelCombing v 0 = -(Real.cos (2 * s) + 1 / 4) := by
    simp [modelCombing, hv, Real.cos_two_mul']
    ring
  have hm1 : modelCombing v 1 = -Real.sin (2 * s) := by
    simp [modelCombing, hv, Real.sin_two_mul]
    ring
  rw [hm0, hm1]
  have hsc := Real.sin_sq_add_cos_sq (2 * s)
  have hc := Real.neg_one_le_cos (2 * s)
  have hk : (0 : ℝ) < (2 * fanQ) ^ 2 := by norm_num [fanQ]
  generalize ‖!₂[0, fanH, 0] + indexLin v‖⁻¹ = a at hu ⊢
  generalize ‖indexLin (modelCombing v)‖⁻¹ = b at hl ⊢
  have hpos : 0 < a * b * (2 * fanQ) ^ 2 * (1 + Real.cos (2 * s) / 4) :=
    mul_pos (mul_pos (mul_pos hu hl) hk) (by linarith)
  linear_combination hpos + (-(a * b * (2 * fanQ) ^ 2)) * hsc

/-- The numbers of the framed diagram of genus one. -/
theorem isFramedHeegaardCode (n t : Fin 0 → ℤ) :
    IsFramedHeegaardCode orientation frame lowerBody upperBody lowerCircle upperCircle
      (fun _ => (-(1 / 2), ([] : List (Fin 0)))) (fun _ => (1 / 2, [])) n t := by
  obtain ⟨r1, r2, r3, r4⟩ := rotAngle_spec
  obtain ⟨u1, u2, u3, u4⟩ := upperTwist_spec
  obtain ⟨l1, l2, l3, l4⟩ := lowerTwist_spec
  have hint : ∀ a : ℝ, 0 < a → a < 1 → ∀ z : ℤ, a ≠ z := by
    intro a h0 h1 z e
    rw [e] at h0 h1
    have h0' : (0 : ℤ) < z := by exact_mod_cast h0
    have h1' : z < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hl : IsCircleRotation frame height (circleAt 7 1) (-1) (fun τ => -rotAngle τ) lowerTwist
      (-(1 / 2)) (3 / 4) :=
    isCircleRotation_circle (Or.inl ⟨rfl, rfl⟩) r1.neg l1
      (fun τ hτ => by
        have h := (r2 τ hτ).mirror
        simpa [rotPair] using h) l2
      (by simpa using r3.neg) r4.neg l3
      (by rw [show (3 / 4 : ℝ) - 1 * -(1 / 2) = 5 / 4 by norm_num]; exact l4)
      (hint _ (by norm_num) (by norm_num))
  have hu : IsCircleRotation frame height (circleAt 8 (-1)) 1 rotAngle upperTwist (1 / 2)
      (1 / 4) := by
    simpa using isCircleRotation_circle (Or.inr ⟨rfl, rfl⟩) r1 u1 r2 u2 r3 r4 u3
      (show Tendsto upperTwist (𝓝[<] (2 * π)) (𝓝 (1 / 4 - (-1) * (1 / 2))) by norm_num; exact u4)
      (hint _ (by norm_num) (by norm_num))
  obtain ⟨bl, bl0⟩ := isBaseChart_base (R := 7) (ρ := 1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨bu, bu0⟩ := isBaseChart_base (R := 8) (ρ := -1) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨isFraming_frame, isHeegaardDiagram, height, contMDiff_height, rfl, rfl, fun p hp => ?_,
    fun _ τ => -rotAngle τ, fun _ => lowerTwist, fun _ => rotAngle, fun _ => upperTwist,
    fun _ => 3 / 4, fun _ => 1 / 4,
    fun _ => ⟨hl, ⟨-1, by norm_num⟩, _, bl, bl0⟩,
    fun _ => ⟨hu, ⟨0, by norm_num⟩, _, bu, bu0⟩,
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, fun i₀ j₀ z w e => absurd e (lowerCircle_ne_upperCircle i₀ j₀ z w),
      fun _ => ⟨List.Pairwise.nil, isEmptyElim⟩, fun _ => ⟨List.Pairwise.nil, isEmptyElim⟩⟩,
    indexChart, isIndexTwoChart_indexChart,
    fun v hv i z => indexChart_ne_circle hv.2 i z, fun p hp hz => ?_⟩
  · by_contra hall
    simp only [not_exists, not_not] at hall
    have hl : lift p 2 = 0 := by
      show radius p * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
      rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, mul_zero]
    have h := sum_frameGradient_sq (lift_ne_zero p) hl
    rw [proj_lift] at h
    simp [hall] at h
  · rcases eq_of_isCombingZero hp hz with e | e | ⟨σ, hσ, e⟩
    · exact Or.inl ⟨0, e⟩
    · exact Or.inr (Or.inl ⟨0, e⟩)
    · refine Or.inr (Or.inr ⟨!₂[0, σ / 2, 0], ⟨rfl, ?_⟩, ?_⟩)
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        rcases hσ with rfl | rfl <;> simp <;> norm_num
      · have hn : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          rcases hσ with rfl | rfl <;> simp <;> norm_num
        rw [indexChart, boxChart_eq hn, e]
        congr 1
        ext i
        fin_cases i <;> simp [indexLin_apply, centre]
        all_goals ring

end Kuperberg.SphereCircle
