/-
The jump of a function across a radius of a band.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve

/-!
# Jumps across a radius

When a closed curve is the radius at the angle zero of a band, a function on its two sides
changes along the levels of the band by its jump across the curve, up to one sign.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_sideSign`: the sign.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The sign of a radius.**  Across the radius at the angle zero a function changes by a fixed
sign times its jump across the curve on the radius. -/
theorem exists_sideSign {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hv : ∀ u, velocity c u ≠ 0)
    {D : ℝ × ℝ → S} (hD : IsBand D)
    (hmem : ∀ p : ℝ × ℝ, |p.2| < 1 → (D p ∈ range c ↔ ∃ l : ℤ, p.1 = l * (2 * π)))
    {θ t₀ : ℝ} (ht₀ : |t₀| < 1) (hθ : c (Circle.exp θ) = D (0, t₀)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ f : S → ℤ,
      (∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ w in 𝓝 y, f w = f y) →
      ∀ n, HasJump f c θ n →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, f (D (ε, t₀)) - f (D (-ε, t₀)) = s * n := by
  set x := c (Circle.exp θ) with hx
  set L := bandDeriv D (0, t₀) with hL
  have hrad : IsRadialFamily D (fun _ : Unit => c) fun _ => {s | ∃ l : ℤ, s = l * (2 * π)} := by
    refine ⟨fun _ => hc, fun _ p hp => hmem p hp, fun _ y hy => ?_⟩
    filter_upwards [Metric.ball_mem_nhds y Real.two_pi_pos] with w hw hw'
    obtain ⟨l, rfl⟩ := hw'
    obtain ⟨m, rfl⟩ := hy
    rw [Metric.mem_ball, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hw
    have h1 : |((l - m : ℤ) : ℝ)| < 1 := by
      push_cast
      exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    rw [← Int.cast_abs] at h1
    have h2 : |l - m| < 1 := by exact_mod_cast h1
    rw [Int.abs_lt_one_iff, sub_eq_zero] at h2
    rw [h2]
  obtain ⟨μ, hμ, hμv⟩ := hrad.exists_velocity_eq hD (fun _ u => hv u) (p := (0, t₀)) ht₀
    (i := ()) hθ
  have hchart : HasFDerivAt (fun q => chartAt ℂ x (D q)) L ((0 : ℝ), t₀) := by
    have hd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 (fun q => chartAt ℂ x (D q)) ((0 : ℝ), t₀) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
        (IsManifold.chart_mem_maximalAtlas x) (hθ ▸ mem_chart_source ℂ x)).comp _
        ((hD.contMDiff _).of_le (by simp))
    have h := ((contMDiffAt_iff_contDiffAt.1 hd).differentiableAt one_ne_zero).hasFDerivAt
    refine h.congr_fderiv ?_
    rw [hL, bandDeriv, (hD.contMDiff.mdifferentiableAt (by simp)).mfderiv, hθ]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ, id]
    rfl
  have hline : ∀ r : ℝ, HasDerivAt (fun ε => chartAt ℂ x (D (r * ε, t₀))) (L (r, 0)) 0 := fun r =>
    hchart.comp_hasDerivAt_of_eq 0
      ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r : HasDerivAt (fun ε => r * ε) r 0).prodMk
        (hasDerivAt_const 0 t₀)) (by simp)
  have hcv : coordVelocity c x (Circle.exp θ) = velocity c (Circle.exp θ) := by
    rw [coordVelocity, ← hx, tangentCoordChange_self (mem_extChartAt_source x)]
  have harea : ∀ r : ℝ, (conj (coordVelocity c x (Circle.exp θ)) * L (r, 0)).im =
      -(μ * r) * signedArea (L (1, 0)) (L (0, 1)) := fun r => by
    have h := Isotopy.signedArea_map L (0, μ) (r, 0)
    rw [hcv, hμv, ← hL]
    simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  have hne : μ * signedArea (L (1, 0)) (L (0, 1)) ≠ 0 :=
    mul_ne_zero hμ (Isotopy.signedArea_unit_ne_zero (hD.bandDeriv_injective ht₀))
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      0 < -(μ * s) * signedArea (L (1, 0)) (L (0, 1)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1, Or.inl rfl, by push_cast; linarith⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
  refine ⟨s, hs, fun f hf n hn => ?_⟩
  have hcs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ) :=
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  obtain ⟨A, B, hAB⟩ := exists_sides hc.isEmbedding.injective hcs hv (mem_chart_source ℂ x) hf
  obtain ⟨-, hpath⟩ := hAB.self_of_nhds
  have h0 : sidePoint c θ 0 = x := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hside := hpath (sidePoint c θ) h0
    (by rw [ContinuousAt, h0]; exact tendsto_sidePoint c θ) _
    (hasDerivAt_chartAt_sidePoint (mem_chart_source ℂ x))
    (by
      have hv' := hv (Circle.exp θ)
      rw [hcv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      have := Complex.normSq_pos.2 hv'
      rw [Complex.normSq_apply] at this
      linarith)
  have hray := hpath (fun ε => D ((s : ℝ) * ε, t₀)) (by rw [mul_zero]; exact hθ.symm)
    (hD.contMDiff.continuous.comp (by fun_prop)).continuousAt _ (hline s)
    (by rw [harea]; exact hspos)
  filter_upwards [hside, hray, hn] with ε ⟨_, _, h1, h2⟩ ⟨_, _, h3, h4⟩ h5
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul] at h3 h4 ⊢
    omega
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at h3 h4 ⊢
    omega

end FloerTheory.TorsionNonvanishing

end
