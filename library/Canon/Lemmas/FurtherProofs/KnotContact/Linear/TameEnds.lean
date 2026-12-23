/-
Functions that do not see the scale of short covectors, or of long ones, are bounded along discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.OtherFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTarget

/-!
# Tame functions along discs

At each end of a disc the covectors tend to zero or to infinity.  So a function off the zero section
that does not see the scale of covectors that are short, or long, is bounded along a disc, with its
derivative at the scale.

## Main results

* `KnotContact.IsAsymptoticToCylinder.short_or_long`: the covectors at the ends.
* `KnotContact.IsDisc.exists_norm_comp_le`: functions along discs.
* `KnotContact.IsDisc.exists_isBoundedChange`: changes of frame along discs.
-/

open Set Filter Topology
open scoped ContDiff
open ScaledHalfPlane (scale)

noncomputable section

namespace KnotContact

/-- Near an end the covectors are short, or they are long. -/
theorem IsAsymptoticToCylinder.short_or_long {u U : ℂ → Phase} {x σ κ r : ℝ}
    (h : IsAsymptoticToCylinder u x σ U) (hU : IsCylinderMap U κ) (hκ : κ ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) : ∃ R,
      (∀ w ∈ endStrip, R ≤ σ * w.re → ‖(u (x + Complex.exp w)).2‖ < r) ∨
      ∀ w ∈ endStrip, R ≤ σ * w.re → r⁻¹ < ‖(u (x + Complex.exp w)).2‖ := by
  obtain ⟨a, ha, R, hR⟩ := h.exists_norm_le hU
  have hc : ContinuousOn (fun θ : ℝ => ‖(U (θ * Complex.I)).2‖) (Icc 0 Real.pi) :=
    ((hU.1.continuous.comp (by fun_prop)).snd.norm).continuousOn
  obtain ⟨θ₀, hθ₀, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.pi_pos.le) hc
  obtain ⟨θ₁, hθ₁, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 Real.pi_pos.le) hc
  have h0 := norm_pos_iff.2 (hU.2.1 (θ₀ * Complex.I))
  have h1 := norm_pos_iff.2 (hU.2.1 (θ₁ * Complex.I))
  have hw (w : ℂ) : ‖(U w).2‖ = Real.exp (κ * σ * (σ * w.re)) * ‖(U (w.im * Complex.I)).2‖ := by
    rw [hU.eq_scaleFibre w, scaleFibre, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases hσ with rfl | rfl <;> ring_nf
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  rcases (mul_ne_zero hκ hσ0).lt_or_gt with hs | hs
  · have h2 : Tendsto (fun t : ℝ => 3 * a * (Real.exp (κ * σ * t) * ‖(U (θ₁ * Complex.I)).2‖)) atTop
        (𝓝 (3 * a * (0 * ‖(U (θ₁ * Complex.I)).2‖))) := ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hs)).mul_const _).const_mul _
    rw [zero_mul, mul_zero] at h2
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_lt_const hr)
    refine ⟨max R N, .inl fun w hw1 hw2 => ?_⟩
    refine (hR w hw1 ((le_max_left _ _).trans hw2)).2.trans_lt (lt_of_le_of_lt ?_
      (hN _ ((le_max_right _ _).trans hw2)))
    rw [hw]
    gcongr
    exact hM hw1
  · have h2 : Tendsto (fun t : ℝ => a * (Real.exp (κ * σ * t) * ‖(U (θ₀ * Complex.I)).2‖)) atTop
        atTop := ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs)).atTop_mul_const
          h0).const_mul_atTop ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_gt_atTop r⁻¹)
    refine ⟨max R N, .inr fun w hw1 hw2 => (hN _ ((le_max_right _ _).trans hw2)).trans_le
      (le_trans ?_ (hR w hw1 ((le_max_left _ _).trans hw2)).1)⟩
    rw [hw w]
    gcongr
    exact hm hw1

namespace IsDisc

variable {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {P : DiscProblem} {u : ℂ → Phase}
  {U : Option (Fin P.arity) → ℂ → Phase} {κ : Option (Fin P.arity) → ℝ} {X : Finset ℂ}

/-- **Tame functions** are bounded along discs, with their derivatives at the scale. -/
theorem exists_norm_comp_le (hu : IsDisc L J P.puncture u (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hX : P.IsMarkedBy X) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Phase → E} (hG : ContDiffOn ℝ ∞ G {y | y.2 ≠ 0})
    {r : ℝ} (hr : 0 < r) (hi : ∀ (c : ℝ) (y : Phase), 0 < c → y.2 ≠ 0 →
      (‖y.2‖ < r ∧ c * ‖y.2‖ < r ∨ r⁻¹ < ‖y.2‖ ∧ r⁻¹ < c * ‖y.2‖) → G (scaleFibre c y) = G y) :
    ∃ C, ∀ z ∈ upperHalf \ X, ‖G (u z)‖ ≤ C ∧
      scale X z * ‖fderivWithin ℝ (fun z => G (u z)) upperHalf z‖ ≤ C := by
  have hGu := hG.comp hu.contDiffOn hu.fibre_ne_zero
  refine hX.exists_norm_fderiv_le (hX.sdiff_eq ▸ hGu) fun e => ?_
  have ha : IsAsymptoticToCylinder u (e.elim 0 P.puncture : ℝ) (endSign e) (U e) := by
    cases e
    exacts [hu.asymptotic_top, hu.asymptotic _]
  obtain ⟨R₀, hR₀⟩ := exists_mapsTo_endPoint P.puncture e
  have hR₀' : {w ∈ endStrip | R₀ + 1 ≤ endSign e * w.re} ⊆ stripTail (endSign e) R₀ :=
    fun w hw => ⟨hw.1, by show R₀ < _; linarith [hw.2]⟩
  obtain ⟨R₁, hR₁⟩ := ha.short_or_long (hU e) (hκ e) (endSign_eq e) hr
  -- the function with the covectors scaled to a fixed length
  let S (ρ : ℝ) (y : Phase) : Phase := scaleFibre (ρ / ‖y.2‖) y
  have hS {ρ : ℝ} (hρ : 0 < ρ) : ContDiffOn ℝ ∞ (fun y => G (S ρ y)) {y | y.2 ≠ 0} :=
    hG.comp (contDiff_fst.contDiffOn.prodMk ((contDiffOn_const.div (contDiff_snd.contDiffOn.norm ℝ
      fun _ hy => hy) fun y (hy : y.2 ≠ 0) => norm_ne_zero_iff.2 hy).smul contDiff_snd.contDiffOn))
      fun y hy => smul_ne_zero (div_pos hρ (norm_pos_iff.2 hy)).ne' hy
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ > 0, ∀ w ∈ endStrip, max R₀ R₁ < endSign e * w.re →
      G (u (endPoint P.puncture e w)) = G (S ρ (u (endPoint P.puncture e w))) := by
    have h2 : ∀ w ∈ endStrip, max R₀ R₁ < endSign e * w.re →
        0 < ‖(u (endPoint P.puncture e w)).2‖ := fun w hw hwR => norm_pos_iff.2
      (hu.fibre_ne_zero _ (hR₀ ⟨hw, (le_max_left _ _).trans_lt hwR⟩))
    rcases hR₁ with h3 | h3
    · refine ⟨r / 2, half_pos hr, fun w hw hwR => (hi _ _ (div_pos (half_pos hr) (h2 w hw hwR))
        (norm_pos_iff.1 (h2 w hw hwR)) (.inl ⟨h3 w hw ((le_max_right _ _).trans hwR.le), ?_⟩)).symm⟩
      rw [div_mul_cancel₀ _ (h2 w hw hwR).ne']
      exact half_lt_self hr
    · refine ⟨2 * r⁻¹, by positivity, fun w hw hwR => (hi _ _ (div_pos (by positivity)
        (h2 w hw hwR)) (norm_pos_iff.1 (h2 w hw hwR))
          (.inr ⟨h3 w hw ((le_max_right _ _).trans hwR.le), ?_⟩)).symm⟩
      rw [div_mul_cancel₀ _ (h2 w hw hwR).ne']
      linarith [inv_pos.2 hr]
  have h2 := isExpDecaying_comp (hS hρ) (fun c y hc hy => congrArg G (Prod.ext rfl (by
    change (ρ / ‖c • y.2‖) • c • y.2 = (ρ / ‖y.2‖) • y.2
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, div_mul_eq_div_div_swap,
      div_mul_cancel₀ _ hc.ne']))) (hU e) (endSign_eq e)
    ((hu.contDiffOn.comp (contDiff_endPoint _ e).contDiffOn hR₀).mono hR₀') ha
  exact IsExpDecaying.isEndBounded_of_sub (endSign_eq e)
    (T := fun θ => G (S ρ (U e (θ * Complex.I))))
    (h2.congr fun w hw hwR => congrArg (· - _) (h1 w hw hwR))
    ((hS hρ).comp ((hU e).1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
      fun θ _ => (hU e).2.1 _) (hGu.comp (contDiff_endPoint _ e).contDiffOn hR₀)

/-- **Changes of frame** are bounded along discs, if neither frame sees the scale of covectors that
are short, or long. -/
theorem exists_isBoundedChange (hu : IsDisc L J P.puncture u (U none) fun i => U (some i))
    (hU : ∀ e, IsCylinderMap (U e) (κ e)) (hκ : ∀ e, κ e ≠ 0) (hX : P.IsMarkedBy X)
    {F₁ F₂ : FramedTarget} (h₁ : F₁.IsComplex) (h₂ : F₂.IsComplex) {r : ℝ} (hr : 0 < r)
    (hi : ∀ (c : ℝ) (y : Phase), 0 < c → y.2 ≠ 0 →
      (‖y.2‖ < r ∧ c * ‖y.2‖ < r ∨ r⁻¹ < ‖y.2‖ ∧ r⁻¹ < c * ‖y.2‖) →
        (∀ ζ, F₁.frame (scaleFibre c y) ζ = scaleFibre c (F₁.frame y ζ)) ∧
          ∀ ζ, F₂.frame (scaleFibre c y) ζ = scaleFibre c (F₂.frame y ζ)) :
    ∃ C, FramedTarget.IsBoundedChange F₁ F₂ X C u := by
  refine hu.exists_norm_comp_le hU hκ hX
    (G := fun y => (F₁.frame y).inverse.comp (F₂.frame y)) ((h₁.contDiffOn_inverse contDiffOn_id
      fun _ hy => hy).clm_comp h₂.contDiffOn_frame) hr fun c y hc hy h => ?_
  obtain ⟨h3, h4⟩ := hi c y hc hy h
  have hy' : (scaleFibre c y).2 ≠ 0 := smul_ne_zero hc.ne' hy
  ext1 ζ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h4,
    (h₁.isInvertible hy').inverse_apply_eq, h3, (h₁.isInvertible hy).self_apply_inverse]

end IsDisc

end KnotContact

end
