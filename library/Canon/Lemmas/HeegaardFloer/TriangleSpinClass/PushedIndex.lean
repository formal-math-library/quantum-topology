/-
The index of a field at a point of a curve from the turns along the pushed curves.
-/
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.MovingDiscs

/-!
# The index from the turns along pushed curves

Let a field `V` point to the left of a closed curve, and let `Y` be a field without zeros near the
curve less one of its points.  The turns of `V` against `Y` along the curve pushed to the left, less
those along the curve pushed to the right, are the index of `Y` at that point.

## Main results

* `FloerAnalysis.TriangleSpinClass.eventually_winds_of_pushed`: the index.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
open FloerAnalysis.TransverseField FloerAnalysis.SpinClass FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The pushed curves are differentiable in the time of the push and the angle at the time `0`. -/
theorem hasFDerivAt_push {V : S → ℂ} {Φ : ℝ → S → S} (hΦ : IsPush Φ V) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (θ₀ : ℝ) :
    HasFDerivAt (fun ζ : ℂ => chartAt ℂ (c (Circle.exp θ₀))
        (Φ ζ.re (c (Circle.exp (θ₀ + ζ.im)))))
      (Complex.imCLM.smulRight (velocity c (Circle.exp θ₀)) +
        Complex.reCLM.smulRight (V (c (Circle.exp θ₀)))) 0 := by
  set q := c (Circle.exp θ₀)
  set ψ := chartAt ℂ q
  obtain ⟨W, H, hW, h0, -, hH, he, hv⟩ := hΦ.exists_quotient ψ (IsManifold.chart_mem_maximalAtlas q)
  have hqW := h0 q (mem_chart_source ℂ q)
  have hk : Continuous fun ζ : ℂ => (ζ.re, c (Circle.exp (θ₀ + ζ.im))) :=
    Complex.continuous_re.prodMk (hc.continuous.comp (by fun_prop))
  have hk0 : ((0 : ℂ).re, c (Circle.exp (θ₀ + (0 : ℂ).im))) = ((0 : ℝ), q) := by simp [q]
  have hHk : ContinuousAt (fun ζ : ℂ => H (ζ.re, c (Circle.exp (θ₀ + ζ.im)))) 0 :=
    ContinuousAt.comp_of_eq (hH.continuousAt (hW.mem_nhds hqW)) hk.continuousAt hk0
  have h1 : HasFDerivAt (fun ζ : ℂ => ψ (c (Circle.exp (θ₀ + ζ.im))))
      (Complex.imCLM.smulRight (velocity c (Circle.exp θ₀))) 0 := by
    have h2 : HasDerivAt (fun y : ℝ => ψ (c (Circle.exp (θ₀ + y)))) (velocity c (Circle.exp θ₀))
        (Complex.imCLM 0) := by
      rw [map_zero]
      exact HasDerivAt.comp_const_add θ₀ 0 (f := fun θ : ℝ => ψ (c (Circle.exp θ)))
        (by rw [add_zero]; exact hasDerivAt_velocity hc θ₀)
    refine (HasFDerivAt.comp (g := fun y : ℝ => ψ (c (Circle.exp (θ₀ + y)))) (0 : ℂ)
      h2.hasFDerivAt Complex.imCLM.hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => by simp
  have h2 : HasFDerivAt (fun ζ : ℂ => ζ.re • H (ζ.re, c (Circle.exp (θ₀ + ζ.im))))
      (Complex.reCLM.smulRight (V q)) 0 := by
    refine .of_isLittleO ?_
    have hV : V q = H ((0 : ℂ).re, c (Circle.exp (θ₀ + (0 : ℂ).im))) := by
      rw [hk0, hv q (mem_chart_source ℂ q), component_chartAt]
    have hb : (fun ζ : ℂ => ζ.re) =O[𝓝 0] fun ζ => ‖ζ‖ :=
      .of_bound 1 (Eventually.of_forall fun ζ => by simpa using Complex.abs_re_le_norm ζ)
    have hl := hb.smul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2
      (tendsto_sub_nhds_zero_iff.2 hHk.tendsto))
    refine (hl.congr_left fun ζ => ?_).trans_isBigO ?_
    · rw [hV, smul_sub]
      simp
    · exact .of_bound 1 (Eventually.of_forall fun ζ => by simp)
  refine (h1.add h2).congr_of_eventuallyEq ?_
  filter_upwards [(hW.preimage hk).mem_nhds (mem_preimage.2 (hk0 ▸ hqW))] with ζ hζ
  exact (sub_eq_iff_eq_add'.1 (he _ hζ))

/-- **The index from the turns along pushed curves.**  Let the field `V` point to the left of the
curve `c` at one of its points, and let the field `Y` have no zeros near the curve off that point.
If `V` turns `m₁` times against `Y` along the curve pushed to the left and `m₂` times along the
curve pushed to the right, then `Y` has the index `m₁ - m₂` at the point. -/
theorem eventually_winds_of_pushed {V : S → ℂ} (hV : IsContinuousField V) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {θ₀ : ℝ}
    (hleft : 0 < (conj (velocity c (Circle.exp θ₀)) * V (c (Circle.exp θ₀))).im) {Y : S → ℂ}
    {O : Set S} (hO : O ∪ {c (Circle.exp θ₀)} ∈ 𝓝 (c (Circle.exp θ₀)))
    (hY : ContinuousVectorOn id Y O) (hY0 : ∀ p ∈ O, Y p ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hεO : ∀ r θ : ℝ, |r| ≤ ε → (r = 0 → Circle.exp θ ≠ Circle.exp θ₀) →
      Φ r (c (Circle.exp θ)) ∈ O ∧ V (Φ r (c (Circle.exp θ))) ≠ 0) {m₁ m₂ : ℤ}
    (h₁ : Winds (fun θ => V (Φ ε (c (Circle.exp θ))) / Y (Φ ε (c (Circle.exp θ)))) m₁)
    (h₂ : Winds (fun θ => V (Φ (-ε) (c (Circle.exp θ))) / Y (Φ (-ε) (c (Circle.exp θ)))) m₂) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ (c (Circle.exp θ₀)))
      ((chartAt ℂ (c (Circle.exp θ₀))).symm
        (chartAt ℂ (c (Circle.exp θ₀)) (c (Circle.exp θ₀)) + t * rim θ))) (m₁ - m₂) := by
  set q := c (Circle.exp θ₀)
  set ψ := chartAt ℂ q
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have hqψ : q ∈ ψ.source := mem_chart_source ℂ q
  let P : ℂ → S := fun ζ => Φ ζ.re (c (Circle.exp (θ₀ + ζ.im)))
  have hP : Continuous P := hΦ.continuous.comp
    (Complex.continuous_re.prodMk (hc.continuous.comp (by fun_prop)))
  have hP0 : P 0 = q := by simp [P, q, hΦ.apply_zero]
  -- a disc about the point
  have hVq : V q ≠ 0 := fun e => by simp [q, e] at hleft
  have hVψ := (hV ψ hψ).continuousAt (ψ.open_source.mem_nhds hqψ)
  have hnear : ∀ᶠ p in 𝓝 q, p ∈ O ∪ {q} ∧ component V ψ p ≠ 0 :=
    (eventually_mem_set.2 hO).and (hVψ.eventually_ne (by rwa [component_chartAt]))
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ ξ ∈ closedBall (0 : ℂ) ρ, ψ q + ξ ∈ ψ.target ∧
      ψ.symm (ψ q + ξ) ∈ O ∪ {q} ∧ component V ψ (ψ.symm (ψ q + ξ)) ≠ 0 := by
    have ha : Tendsto (fun ξ : ℂ => ψ q + ξ) (𝓝 0) (𝓝 (ψ q)) :=
      (continuous_const_add _).tendsto' _ _ (add_zero _)
    have h := (ψ.tendsto_symm hqψ).comp ha
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.eventually_iff.1
      ((ha.eventually (ψ.open_target.mem_nhds (ψ.map_source hqψ))).and (h.eventually hnear))
    exact ⟨ρ, hρ, fun ξ hξ => h hξ⟩
  set g : ℂ → ℂ := fun ξ => component Y ψ (ψ.symm (ψ q + ξ))
  have hgO : ∀ ξ ∈ closedBall (0 : ℂ) ρ \ {0}, ψ.symm (ψ q + ξ) ∈ O := fun ξ hξ =>
    (hball ξ hξ.1).2.1.resolve_right fun e => hξ.2 <| by
      have := congrArg ψ e
      rwa [ψ.right_inv (hball ξ hξ.1).1, add_eq_left] at this
  have hsymm : ContinuousOn (fun ξ => ψ.symm (ψ q + ξ)) (closedBall 0 ρ) :=
    ψ.continuousOn_symm.comp (by fun_prop) fun ξ hξ => (hball ξ hξ).1
  have hgc : ContinuousOn g (closedBall 0 ρ \ {0}) := (hY ψ hψ).comp (hsymm.mono sdiff_subset)
    fun ξ hξ => ⟨hgO ξ hξ, ψ.map_target (hball ξ hξ.1).1⟩
  have hd : ∀ p ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hp
  have hg0 : ∀ ξ ∈ closedBall (0 : ℂ) ρ \ {0}, g ξ ≠ 0 := fun ξ hξ =>
    mul_ne_zero (hd _ (ψ.map_target (hball ξ hξ.1).1)) (hY0 _ (hgO ξ hξ))
  -- a small loop about the point
  have hF : HasFDerivAt (fun ζ => ψ (P ζ)) (Complex.imCLM.smulRight (velocity c (Circle.exp θ₀)) +
      Complex.reCLM.smulRight (V q)) 0 := hasFDerivAt_push hΦ hc θ₀
  have hU : P ⁻¹' ψ.source ∈ 𝓝 0 := (ψ.open_source.preimage hP).mem_nhds (by
    rw [mem_preimage, hP0]
    exact hqψ)
  have hFρ : ∀ᶠ ζ in 𝓝 (0 : ℂ), P ζ ∈ ψ.source ∧ ‖ψ (P ζ) - ψ q‖ ≤ ρ := by
    refine (eventually_mem_set.2 hU).and ?_
    have h : ContinuousAt (fun ζ => ‖ψ (P ζ) - ψ q‖) 0 :=
      (hF.continuousAt.sub continuousAt_const).norm
    rw [ContinuousAt, hP0, sub_self, norm_zero] at h
    exact h.eventually (eventually_le_nhds hρ)
  obtain ⟨δ, hδ, hFδ⟩ := nhds_basis_closedBall.eventually_iff.1 hFρ
  obtain ⟨s, ⟨-, hs⟩, hs0, hsm⟩ := ((eventually_winds_fderiv hU
    (ψ.continuousOn.comp hP.continuousOn fun _ h => h) hF (σ := -1) (.inr rfl) (by
      have : (conj (V q) * velocity c (Circle.exp θ₀)).im =
          -(conj (velocity c (Circle.exp θ₀)) * V q).im := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply]
      simpa [this] using hleft)).and
    (Ioo_mem_nhdsGT (lt_min hδ (lt_min hε Real.pi_pos)))).exists
  obtain ⟨hsδ, hsε, hsπ⟩ : s < δ ∧ s < ε ∧ s < π := ⟨hsm.trans_le (min_le_left _ _),
    hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  simp only [zero_add, hP0, comp_apply] at hs
  set η : ℝ → ℂ := fun θ => ψ (P (s * rim θ)) - ψ q
  have hsm' : ∀ θ, (s : ℂ) * rim θ ∈ closedBall (0 : ℂ) δ := fun θ => by
    rw [mem_closedBall_zero_iff, norm_mul_rim hs0.le]
    exact hsδ.le
  have hηρ : ∀ θ, ‖η θ‖ ≤ ρ := fun θ => (hFδ (hsm' θ)).2
  have hηp : Periodic η (2 * π) := fun θ => by simp only [η, periodic_rim θ]
  have hηP : ∀ θ, ψ.symm (ψ q + η θ) = P (s * rim θ) := fun θ => by
    rw [add_sub_cancel, ψ.left_inv (hFδ (hsm' θ)).1]
  have hVη : Winds (fun θ => component V ψ (ψ.symm (ψ q + η θ))) 0 :=
    winds_zero_of_convex (convex_closedBall (0 : ℂ) ρ)
      ((hV ψ hψ).comp hsymm fun ξ hξ => ψ.map_target (hball ξ hξ).1)
      (fun ξ hξ => (hball ξ hξ).2.2)
      ((ψ.continuousOn.comp_continuous (hP.comp (continuous_const.mul continuous_rim))
        fun θ => (hFδ (hsm' θ)).1).sub continuous_const)
      (fun θ => mem_closedBall_zero_iff.2 (hηρ θ)) hηp
  -- the strip less a disc about the point
  set R : Set ℂ := (Icc (-ε) ε ×ℂ Icc (-π) π) \ ball 0 s
  have hR : ∀ ζ ∈ R, P ζ ∈ O ∧ V (P ζ) ≠ 0 := fun ζ hζ => by
    refine hεO ζ.re (θ₀ + ζ.im) (abs_le.2 hζ.1.1) fun h0 he => hζ.2 ?_
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    replace hk := add_left_cancel hk
    have h1 := abs_le.2 hζ.1.2
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
      have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
      exact_mod_cast this)
    rw [show ζ = 0 from Complex.ext h0 (by simp [hk, hk0])]
    exact mem_ball_self hs0
  have hG : ContinuousOn (fun ζ => V (P ζ) / Y (P ζ)) R :=
    ContinuousVectorOn.div hP.continuousOn
      (fun φ hφ => (hV φ hφ).comp hP.continuousOn fun ζ hζ => hζ.2)
      (hY.comp hP.continuousOn fun ζ hζ => (hR ζ hζ).1) fun ζ hζ => hY0 _ (hR ζ hζ).1
  have hPp : ∀ ζ, P (ζ + 2 * π * Complex.I) = P ζ := fun ζ => by
    have h1 : (ζ + 2 * π * Complex.I).re = ζ.re := by simp
    have h2 : θ₀ + (ζ + 2 * π * Complex.I).im = θ₀ + ζ.im + 2 * π := by simp [add_assoc]
    simp only [P, h1, h2, Circle.periodic_exp _]
  have hedge : ∀ {r : ℝ} {m : ℤ},
      Winds (fun θ => V (Φ r (c (Circle.exp θ))) / Y (Φ r (c (Circle.exp θ)))) m →
      Winds (fun θ : ℝ => V (P (r + θ * Complex.I)) / Y (P (r + θ * Complex.I))) m := fun h => by
    simpa [P] using winds_comp_angle h (fun θ => by simp only [Circle.periodic_exp θ])
      (Φ := fun θ => θ₀ + θ) (by fun_prop) (ρ := 1) (.inl rfl) (by simp)
  filter_upwards [Ioc_mem_nhdsGT hρ] with t ht
  have htρ : ∀ θ, (t : ℂ) * rim θ ∈ closedBall (0 : ℂ) ρ \ {0} := fun θ => by
    have h := norm_mul_rim ht.1.le θ
    refine ⟨mem_closedBall_zero_iff.2 (h.trans_le ht.2), fun e => ht.1.ne' ?_⟩
    rw [← h, e, norm_zero]
  obtain ⟨j, hj⟩ := exists_winds (g := fun θ => g (t * rim θ))
    (hgc.comp_continuous (continuous_const.mul continuous_rim) htρ) (fun θ => hg0 _ (htρ θ))
    fun θ => by simp only [periodic_rim θ]
  have hj' : Winds (fun θ => V (P (s * rim θ)) / Y (P (s * rim θ))) j := by
    convert hVη.mul (winds_zpow (winds_comp_punctured hgc hg0 ht.1 ht.2 hj hηp hηρ hs) (-1)) using 1
    · funext θ
      simp only [g]
      rw [hηP θ, component, component, zpow_neg_one, ← div_eq_mul_inv,
        mul_div_mul_left _ _ (hd _ (hFδ (hsm' θ)).1)]
    · ring
  have h := edges_sub_eq hs0 hsε.le hsπ hG
    (fun ζ hζ => div_ne_zero (hR ζ hζ).2 (hY0 _ (hR ζ hζ).1)) (fun ζ => by rw [hPp]) (hedge h₁)
    (by simpa using hedge h₂) hj'
  exact h ▸ hj

end FloerAnalysis.TriangleSpinClass

end
