/-
The rotation of the framing along the doubles of vertical lines in a spun planar domain.
-/
import Canon.Lemmas.Kuperberg.FramedCliffordReverse
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GradTurn
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunFrame

/-!
# The rotation of the framing along vertical circles

A vertical line in a planar domain doubles to a circle in the middle surface of the spun domain.
Here are the rotation and the twist of the turned quaternion frame along it.

## Main results

* `FurtherProofs.KuperbergHennings.exists_isCircleRotation`
-/

open scoped Manifold ContDiff Topology Real
open Module Set Filter Kuperberg Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {f : Plane → ℝ} (h : IsDefining f)

/-- Positive multiples of a plane vector have the same angles. -/
theorem isAngle_mul {x y a k : ℝ} (hk : 0 < k) (h : IsAngle x y a) : IsAngle (k * x) (k * y) a :=
  ⟨by linear_combination k * h.1, by nlinarith [mul_pos hk h.2]⟩

/-- The image in `ℝ² × ℝ²` of the velocity of a closed curve. -/
theorem valDeriv_velocity {c : Circle → h.Carrier} {τ : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ) {w : Ambient}
    (hw : HasDerivAt (fun s => h.val (c (Circle.exp s))) w τ) :
    valDeriv h (c (Circle.exp τ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) = w := by
  have h1 := mfderiv_comp τ ((h.contMDiff_val (c (Circle.exp τ))).mdifferentiableAt (by simp)) hc
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient) (h.val ∘ fun s => c (Circle.exp s)) τ = _ :=
    hw.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [h2] at h1
  refine (congrArg (fun T : ℝ →L[ℝ] Ambient => T 1) h1).symm.trans ?_
  simp

/-- The length of the gradient of the last coordinate in the frame. -/
theorem sum_frameGradient_spunFrame (x : h.Carrier) :
    ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2 =
      halfGrad f (h.val x).1 0 ^ 2 + halfGrad f (h.val x).1 1 ^ 2 + (h.val x).2 0 ^ 2 := by
  rw [frameGradient_spunFrame, Fin.sum_univ_three]
  simp
  ring

/-- On the middle surface the length of the gradient is that of the normal. -/
theorem sum_frameGradient_eq_spunNormSq {x : h.Carrier} (hx : (h.val x).2 1 = 0) :
    ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2 = spunNormSq f (h.val x) := by
  rw [sum_frameGradient_spunFrame, spunNormSq, hx]
  ring

/-- The first coordinate in the frame of a tangent vector of the middle surface. -/
theorem spunFrame_symm_apply_zero {x : h.Carrier} (hx : (h.val x).2 1 = 0)
    {V : TangentSpace (𝓡 3) x} (hV : (valDeriv h x V).2 1 = 0) : (spunFrame h x).symm V 0 =
      (halfGrad f (h.val x).1 0 * (valDeriv h x V).2 0 - (h.val x).2 0 * (valDeriv h x V).1 0) /
        ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2 := by
  rw [spunFrame_symm_apply, sum_frameGradient_eq_spunNormSq h hx]
  congr 1
  simp [dot, spunVec, hx, hV]
  ring

/-- The vertical speed of a tangent vector of the middle surface, in the frame. -/
theorem spunFrame_symm_cross {x : h.Carrier} (hx : (h.val x).2 1 = 0) {V : TangentSpace (𝓡 3) x}
    (hV : (valDeriv h x V).2 1 = 0) :
    (spunFrame h x).symm V 1 * frameGradient (spunFrame h) (height h) x 2 -
      (spunFrame h x).symm V 2 * frameGradient (spunFrame h) (height h) x 1 =
        -(valDeriv h x V).1 1 := by
  have h1 := spunNormSq_pos h x
  have h2 := (fderiv_spinFun_eq h (h.val x) (valDeriv h x V)).symm.trans
    (h.fderiv_spinFun_mfderiv_val x V)
  rw [hx, hV] at h2
  rw [spunFrame_symm_apply, spunFrame_symm_apply, frameGradient_spunFrame, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← sub_div, div_eq_iff h1.ne', spunNormSq, hx]
  simp [dot, spunVec, hx, hV]
  linear_combination (halfGrad f (h.val x).1 1 / 2) * h2

/-- The angle in the frame of a velocity whose first and last coordinates vanish. -/
theorem isAngle_spunFrame {x : h.Carrier} (hx : (h.val x).2 1 = 0) {V : TangentSpace (𝓡 3) x}
    {y' u' a : ℝ} (hV : valDeriv h x V = (!₂[0, y'], !₂[u', 0]))
    (ha : IsAngle (halfGrad f (h.val x).1 0 * u')
      (-(√(∑ i, frameGradient (spunFrame h) (height h) x i ^ 2) * y')) a) :
    IsAngle ((spunFrame h x).symm V 0 * √(∑ i, frameGradient (spunFrame h) (height h) x i ^ 2))
      ((spunFrame h x).symm V 1 * frameGradient (spunFrame h) (height h) x 2 -
        (spunFrame h x).symm V 2 * frameGradient (spunFrame h) (height h) x 1) a := by
  have h1 : (valDeriv h x V).2 1 = 0 := by rw [hV]; rfl
  rw [spunFrame_symm_cross h hx h1, spunFrame_symm_apply_zero h hx h1, hV]
  have h2 : 0 < ∑ i, frameGradient (spunFrame h) (height h) x i ^ 2 := by
    rw [sum_frameGradient_eq_spunNormSq h hx]
    exact spunNormSq_pos h x
  have h3 := Real.sqrt_pos.2 h2
  have h4 := isAngle_mul (inv_pos.2 h3) ha
  rw [neg_mul_eq_mul_neg, inv_mul_cancel_left₀ h3.ne'] at h4
  convert h4 using 1
  · nth_rewrite 1 [← Real.sq_sqrt h2.le]
    simp
    field_simp
  · rfl

/-- The derivative of a plane curve. -/
theorem hasDerivAt_plane {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun t => (!₂[a t, b t] : Plane)) !₂[a', b'] t := by
  have h1 : HasDerivAt (fun t => ![a t, b t]) ![a', b'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt t h1

/-- A plane curve with smooth coordinates is smooth. -/
theorem contDiff_plane {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun t => (!₂[a t, b t] : Plane) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> assumption

/-- The derivative of the last coordinate. -/
theorem mfderiv_height (x : h.Carrier) (V : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (height h) x V = (valDeriv h x V).2 1 :=
  mfderiv_clm_comp_val h ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ Plane Plane)) x V

/-- **The rotation of the turned frame along a vertical circle** on the middle surface. -/
theorem exists_isCircleRotation {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s : h.Carrier → ℝ}
    (hs : Continuous s) {c : Circle → h.Carrier} {x₀ y₀ y₁ : ℝ} {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t) (hy : 0 < σ * (y₀ - y₁))
    (hc : ∀ z : Circle, h.val (c z) =
      (!₂[x₀, y₁ + (y₀ - y₁) * (1 + (z : ℂ).re) / 2], !₂[σ * (z : ℂ).im * R (z : ℂ).re, 0]))
    (hA : ∀ᶠ y in 𝓝 y₀, halfGrad f !₂[x₀, y] 0 = 0) (hA1 : 0 < halfGrad f !₂[x₀, y₁] 0)
    (hB : 0 < σ * halfGrad f !₂[x₀, y₀] 1)
    (hs1 : s (c 1) * |halfGrad f !₂[x₀, y₀] 1| = σ) :
    ∃ ϑ ψ, IsCircleRotation (gradTurn (spunFrame h) (height h) s) (height h) c σ ϑ ψ (1 / 2)
      (σ / 4) := by
  let yf : ℝ → ℝ := fun τ => y₁ + (y₀ - y₁) * (1 + Real.cos τ) / 2
  let uf : ℝ → ℝ := fun τ => σ * Real.sin τ * R (Real.cos τ)
  let m : ℝ → ℝ := fun τ =>
    √(∑ i, frameGradient (spunFrame h) (height h) (c (Circle.exp τ)) i ^ 2)
  let A : ℝ → ℝ := fun τ => halfGrad f !₂[x₀, yf τ] 0
  have hyf : ContDiff ℝ ∞ yf := by fun_prop
  have huf : ContDiff ℝ ∞ uf :=
    (contDiff_const.mul Real.contDiff_sin).mul (hR.comp Real.contDiff_cos)
  have hval : ∀ τ, h.val (c (Circle.exp τ)) = (!₂[x₀, yf τ], !₂[uf τ, 0]) := fun τ => by
    rw [hc]
    simp [yf, uf, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hc1 : h.val (c 1) = (!₂[x₀, y₀], !₂[0, 0]) := by
    rw [hc, show y₁ + (y₀ - y₁) * (1 + ((1 : Circle) : ℂ).re) / 2 = y₀ by simp; ring]
    simp
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ : ℝ => c (Circle.exp τ) := by
    refine h.contMDiff_of_comp_val (contMDiff_iff_contDiff.2 ?_)
    simp only [hval]
    exact (contDiff_plane contDiff_const hyf).prodMk (contDiff_plane huf contDiff_const)
  have hder : ∀ τ, HasDerivAt (fun t => h.val (c (Circle.exp t)))
      (!₂[0, deriv yf τ], !₂[deriv uf τ, 0]) τ := fun τ => by
    simp only [hval]
    exact (hasDerivAt_plane (hasDerivAt_const τ x₀)
      ((hyf.differentiable (by simp)) τ).hasDerivAt).prodMk
      (hasDerivAt_plane ((huf.differentiable (by simp)) τ).hasDerivAt (hasDerivAt_const τ 0))
  have hyf' : ∀ τ, deriv yf τ = -((y₀ - y₁) * Real.sin τ / 2) := fun τ => by
    have h1 := ((((Real.hasDerivAt_cos τ).const_add 1).const_mul (y₀ - y₁)).div_const
      2).const_add y₁
    rw [show deriv yf τ = _ from h1.deriv]
    ring
  have huf' : ∀ τ, deriv uf τ =
      σ * (Real.cos τ * R (Real.cos τ) - Real.sin τ ^ 2 * deriv R (Real.cos τ)) := fun τ => by
    have h1 := ((Real.hasDerivAt_sin τ).const_mul σ).mul
      (((hR.differentiable (by simp)) (Real.cos τ)).hasDerivAt.comp τ (Real.hasDerivAt_cos τ))
    rw [show deriv uf τ = _ from h1.deriv]
    simp only [Function.comp_apply]
    ring
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hm0 : ∀ τ, 0 < m τ := fun τ => by
    have h1 := spunNormSq_pos h (c (Circle.exp τ))
    refine Real.sqrt_pos.2 ?_
    rw [sum_frameGradient_spunFrame]
    rw [spunNormSq, hval] at h1
    rw [hval]
    simpa using h1
  have hg : ∀ i, Continuous fun τ => halfGrad f (!₂[x₀, yf τ]) i := fun i =>
    (continuous_halfGrad h i).comp (contDiff_plane contDiff_const hyf).continuous
  have hmc : Continuous m := by
    have h1 : ∀ τ, m τ = √(halfGrad f (!₂[x₀, yf τ]) 0 ^ 2 + halfGrad f (!₂[x₀, yf τ]) 1 ^ 2 +
        uf τ ^ 2) := fun τ => by
      simp only [m]
      rw [sum_frameGradient_spunFrame, hval]
      simp
    rw [funext h1]
    exact ((((hg 0).pow 2).add ((hg 1).pow 2)).add (huf.continuous.pow 2)).sqrt
  have hsin : ∀ τ ∈ Ioo 0 (2 * π), Real.sin τ = 0 → τ = π := fun τ hτ h0 => by
    rcases lt_trichotomy τ π with h1 | h1 | h1
    · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi hτ.1 h1).ne'
    · exact h1
    · have h2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith [hτ.2])
      rw [Real.sin_sub_pi, h0] at h2
      simp at h2
  let Zϑ : ℝ → ℂ := fun τ => ⟨-(σ * (A τ * deriv uf τ)), σ * (m τ * deriv yf τ)⟩
  let Zψ : ℝ → ℂ := fun τ => ⟨A τ, -uf τ⟩
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ2
  have hy0 : y₀ - y₁ ≠ 0 := fun h0 => by simp [h0] at hy
  have hRτ : ∀ τ, 0 < R (Real.cos τ) := fun τ => hR0 _ ⟨Real.neg_one_le_cos τ, Real.cos_le_one τ⟩
  have hAπ : 0 < A π := by simpa [A, yf] using hA1
  have hZϑ : ∀ τ ∈ Ioo 0 (2 * π), Zϑ τ ∈ Complex.slitPlane := fun τ hτ => by
    rw [Complex.mem_slitPlane_iff]
    by_cases h0 : Real.sin τ = 0
    · left
      rw [hsin τ hτ h0]
      simp only [Zϑ, huf', Real.sin_pi, Real.cos_pi]
      have h1 := mul_pos hAπ (hRτ π)
      rw [Real.cos_pi] at h1
      nlinarith
    · right
      simp only [Zϑ, hyf']
      exact mul_ne_zero hσ0 (mul_ne_zero (hm0 τ).ne'
        (neg_ne_zero.2 (div_ne_zero (mul_ne_zero hy0 h0) two_ne_zero)))
  have hZψ : ∀ τ ∈ Ioo 0 (2 * π), Zψ τ ∈ Complex.slitPlane := fun τ hτ => by
    rw [Complex.mem_slitPlane_iff]
    by_cases h0 : Real.sin τ = 0
    · left
      rw [hsin τ hτ h0]
      exact hAπ
    · right
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hσ0 h0) (hRτ τ).ne')
  have hsc : Continuous fun τ => s (c (Circle.exp τ)) := hs.comp hsm.continuous
  have hcϑ : Continuous Zϑ := by
    have h1 : Continuous fun τ => deriv uf τ := huf.continuous_deriv (by simp)
    have h2 : Continuous fun τ => deriv yf τ := hyf.continuous_deriv (by simp)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul ((hg 0).mul h1)).neg.prodMk (continuous_const.mul (hmc.mul h2)))
  have hcψ : Continuous Zψ :=
    Complex.equivRealProdCLM.symm.continuous.comp ((hg 0).prodMk huf.continuous.neg)
  have hπ := Real.pi_pos
  have hend : ∀ τ₀, Real.cos τ₀ = 1 → (∀ᶠ τ in 𝓝 τ₀, A τ = 0) ∧ s (c (Circle.exp τ₀)) * m τ₀ = σ :=
      fun τ₀ h0 => by
    have hy1 : yf τ₀ = y₀ := by simp only [yf, h0]; ring
    have h1 : ∀ᶠ τ in 𝓝 τ₀, A τ = 0 :=
      (hyf.continuous.tendsto τ₀).eventually (by rw [hy1]; exact hA)
    have h3 : Real.sin τ₀ = 0 := by nlinarith [Real.sin_sq_add_cos_sq τ₀]
    have h2 : Circle.exp τ₀ = 1 := by
      exact Circle.ext (Complex.ext (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h0])
        (by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h3]))
    refine ⟨h1, ?_⟩
    rw [← hs1, h2]
    congr 1
    simp only [m]
    rw [sum_frameGradient_spunFrame, hval]
    have h4 : halfGrad f !₂[x₀, y₀] 0 = 0 := hA.self_of_nhds
    simp only [hy1, uf, h3]
    simp [h4, Real.sqrt_sq_eq_abs]
  have hA0 : ∀ᶠ τ in 𝓝[>] 0, A τ = 0 := nhdsWithin_le_nhds (hend 0 Real.cos_zero).1
  have hA2 : ∀ᶠ τ in 𝓝[<] (2 * π), A τ = 0 := nhdsWithin_le_nhds (hend _ Real.cos_two_pi).1
  have hsin0 : ∀ᶠ τ in 𝓝[>] 0, 0 < Real.sin τ := by
    filter_upwards [Ioo_mem_nhdsGT hπ] with τ hτ
    exact Real.sin_pos_of_pos_of_lt_pi hτ.1 hτ.2
  have hsin2 : ∀ᶠ τ in 𝓝[<] (2 * π), Real.sin τ < 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith)] with τ hτ
    have h2 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hτ.1) (by linarith [hτ.2])
    rw [Real.sin_sub_pi] at h2
    linarith
  have harctan : Real.arctan σ = σ * (π / 4) := by
    rcases hσ with h2 | h2 <;> simp [h2, Real.arctan_one, Real.arctan_neg]
  refine ⟨fun τ => (1 + σ) / 4 + Complex.arg (Zϑ τ) / (2 * π) -
      Real.arctan (s (c (Circle.exp τ)) * m τ) / π,
    fun τ => σ / 2 + Complex.arg (Zψ τ) / (2 * π), hsm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_const.add (ContinuousOn.div_const (fun τ hτ =>
      ((Complex.continuousAt_arg (hZϑ τ hτ)).comp hcϑ.continuousAt).continuousWithinAt) _)).sub
      ((Real.continuous_arctan.comp (hsc.mul hmc)).div_const _).continuousOn
  · exact continuousOn_const.add (ContinuousOn.div_const (fun τ hτ =>
      ((Complex.continuousAt_arg (hZψ τ hτ)).comp hcψ.continuousAt).continuousWithinAt) _)
  · intro τ hτ
    have hx : (h.val (c (Circle.exp τ))).2 1 = 0 := by rw [hval]; rfl
    have hV := valDeriv_velocity h ((hsm τ).mdifferentiableAt (by simp)) (hder τ)
    have h1 : IsAngle (A τ * deriv uf τ) (-(m τ * deriv yf τ))
        ((1 + σ) / 4 + Complex.arg (Zϑ τ) / (2 * π)) := by
      have h2 : IsAngle (-(σ * (A τ * deriv uf τ))) (σ * (m τ * deriv yf τ))
          (Complex.arg (Zϑ τ) / (2 * π)) :=
        isAngle_arg ((Complex.mem_slitPlane_iff.1 (hZϑ τ hτ)).imp LT.lt.ne' id)
      rcases hσ with h3 | h3
      · rw [h3] at h2 ⊢
        have h4 := h2.neg_neg
        rw [one_mul, one_mul, neg_neg] at h4
        convert h4 using 1
        ring
      · rw [h3] at h2 ⊢
        rw [neg_one_mul, neg_one_mul, neg_neg] at h2
        convert h2 using 1
        ring
    constructor
    · have h2 := isAngle_gradTurn (s := s) (by rw [mfderiv_height, hV]; rfl)
        (isAngle_spunFrame h hx hV (by rw [hval]; exact h1))
      exact h2
    · rw [frameGradient_gradTurn, frameGradient_gradTurn]
      refine isAngle_mul (turnFactor_pos _ _ _ _) ?_
      rw [frameGradient_spunFrame, hval]
      have h2 : IsAngle (A τ) (-uf τ) (Complex.arg (Zψ τ) / (2 * π)) :=
        isAngle_arg ((Complex.mem_slitPlane_iff.1 (hZψ τ hτ)).imp LT.lt.ne' id)
      have h3 := h2.neg_neg
      rw [neg_neg] at h3
      change IsAngle (-A τ) (uf τ) _
      rcases hσ with h4 | h4
      · rw [h4]
        convert h3 using 1
        ring
      · rw [h4]
        convert h3.add_int (-1) using 1
        push_cast
        ring
  · have h2 : Tendsto (fun τ => s (c (Circle.exp τ)) * m τ) (𝓝[>] 0) (𝓝 σ) :=
      ((hsc.mul hmc).tendsto' 0 σ (hend 0 Real.cos_zero).2).mono_left nhdsWithin_le_nhds
    have h3 : (1 + σ) / 4 + -(π / 2) / (2 * π) - Real.arctan σ / π = 0 := by
      rw [harctan]
      field_simp
      ring
    refine (Tendsto.sub (tendsto_const_nhds.congr' ?_)
      (((Real.continuous_arctan.tendsto σ).comp h2).div_const _)).trans_eq (congrArg 𝓝 h3)
    filter_upwards [hA0, hsin0] with τ h4 h5
    rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨?_, ?_⟩]
    · simp [Zϑ, h4]
    · simp only [Zϑ, hyf']
      have := mul_pos (mul_pos hy (hm0 τ)) h5
      linarith
  · have h2 : Tendsto (fun τ => s (c (Circle.exp τ)) * m τ) (𝓝[<] (2 * π)) (𝓝 σ) :=
      ((hsc.mul hmc).tendsto' _ σ (hend _ Real.cos_two_pi).2).mono_left nhdsWithin_le_nhds
    have h3 : (1 + σ) / 4 + π / 2 / (2 * π) - Real.arctan σ / π = 1 / 2 := by
      rw [harctan]
      field_simp
      ring
    rw [← h3]
    refine Tendsto.sub (tendsto_const_nhds.congr' ?_)
      (((Real.continuous_arctan.tendsto σ).comp h2).div_const _)
    filter_upwards [hA2, hsin2] with τ h4 h5
    rw [Complex.arg_eq_pi_div_two_iff.2 ⟨?_, ?_⟩]
    · simp [Zϑ, h4]
    · simp only [Zϑ, hyf']
      have := mul_pos (mul_pos hy (hm0 τ)) (neg_pos.2 h5)
      linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA0, hsin0] with τ h4 h5
    have h6 := mul_pos h5 (hRτ τ)
    rcases hσ with h2 | h2
    · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h4, by simp only [Zψ, uf, h2]; linarith⟩, h2]
      field_simp
      ring
    · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨h4, by simp only [Zψ, uf, h2]; linarith⟩, h2]
      field_simp
      ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA2, hsin2] with τ h4 h5
    have h6 := mul_pos (neg_pos.2 h5) (hRτ τ)
    rcases hσ with h2 | h2
    · rw [Complex.arg_eq_pi_div_two_iff.2 ⟨h4, by simp only [Zψ, uf, h2]; linarith⟩, h2]
      field_simp
      ring
    · rw [Complex.arg_eq_neg_pi_div_two_iff.2 ⟨h4, by simp only [Zψ, uf, h2]; linarith⟩, h2]
      field_simp
      ring
  · intro z hz
    have h3 : 4 * (z : ℝ) = 1 ∨ 4 * (z : ℝ) = -1 := by
      rcases hσ with h2 | h2 <;> rw [h2] at hz
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h3 with h3 | h3
    · have h4 : 4 * z = 1 := by exact_mod_cast h3
      omega
    · have h4 : 4 * z = -1 := by exact_mod_cast h3
      omega
  · rw [frameGradient_gradTurn, frameGradient_spunFrame, hc1]
    simp [hA.self_of_nhds]
  · rw [frameGradient_gradTurn, frameGradient_spunFrame, hc1]
    simp
  · rw [frameGradient_gradTurn, frameGradient_spunFrame, hc1]
    have h2 := mul_pos (turnFactor_pos (spunFrame h) (height h) s (c 1)) hB
    simp
    linarith

end FurtherProofs.KuperbergHennings

end
