/-
The turn of a map to the circle about a point, from the derivative of a coordinate.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.CLS.CirclePosition
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Topology.LocalTurning

/-!
# Turns about a point

Near a point `z` let a map to the circle of an open part of a surface be a function `G` of the
angle of a coordinate `p` that vanishes at `z` and has a derivative of positive determinant there.
Then on the small circles round `z` it turns as often as `G` does on one turn of the angle.

## Main results

* `FloerAnalysis.eventually_displacement_coordCircle`: the turn.
-/

open Set Filter Topology
open scoped Manifold Real unitInterval

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The turn about a point.** A map that is `G` of the angle of a positive coordinate at `z`
turns `d` times on the small circles round `z` when `G` grows by `d` turns in one. -/
theorem eventually_displacement_coordCircle {z : S} {T : TopologicalSpace.Opens S}
    (u : C(T, Circle)) {p : S → ℂ} (hp0 : p z = 0) {A : ℂ →L[ℝ] ℂ}
    (hp : HasFDerivAt (fun ζ => p ((chartAt ℂ z).symm ζ)) A (chartAt ℂ z z))
    (hA : 0 < LinearMap.det A.toLinearMap) (hpc : ∀ᶠ q in 𝓝 z, ContinuousAt p q)
    {G : ℝ → ℝ} (hG : Continuous G) {d : ℤ} (hGd : ∀ a, G (a + 2 * π) = G a + d * (2 * π))
    (hu : ∀ᶠ q in 𝓝 z, ∀ (h : q ∈ T) (a : ℝ),
      p q = (‖p q‖ : ℂ) * Complex.exp (a * Complex.I) → u ⟨q, h⟩ = Circle.exp (G a)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle z ε ζ ∈ T)
      (hc : Continuous fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)),
      Circle.displacement u
        (curvePath (fun ζ => (⟨coordCircle z ε ζ, h ζ⟩ : T)) hc 0 (2 * π)) = d := by
  set φ := chartAt ℂ z
  set b := φ z
  obtain ⟨α, β, δ, hα, hδ, hAv, hαv, hseg⟩ := Complex.exists_linearisation hp hA
  have hb : b ∈ φ.target := mem_chart_target ℂ z
  obtain ⟨R, hR, hball⟩ : ∃ R > 0, Metric.closedBall b R ⊆ φ.target ∩ φ.symm ⁻¹'
      {q | ContinuousAt p q ∧ ∀ (h : q ∈ T) (a : ℝ),
        p q = (‖p q‖ : ℂ) * Complex.exp (a * Complex.I) → u ⟨q, h⟩ = Circle.exp (G a)} :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (φ.open_target.mem_nhds hb)
      ((φ.continuousAt_symm hb).preimage_mem_nhds (by
        rw [φ.left_inv (mem_chart_source ℂ z)]; exact hpc.and hu)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδ)] with ε ⟨hε, hεR⟩
  intro h hc
  set w : I → ℂ := fun t => ε * Complex.exp (2 * π * Complex.I * (t : ℝ))
  have hwn : ∀ t, ‖w t‖ = ε := fun t => by simp [w, Complex.norm_exp, abs_of_pos hε]
  have hw0 : ∀ t, w t ≠ 0 := fun t => norm_ne_zero_iff.1 (by rw [hwn]; exact hε.ne')
  have hwc : Continuous w := by fun_prop
  have hw1 : w 0 = w 1 := by simp [w, Complex.exp_two_pi_mul_I]
  have hin : ∀ t, b + w t ∈ Metric.closedBall b R := fun t => by
    simpa [dist_eq_norm, hwn] using (hεR.trans_le (min_le_left _ _)).le
  set v : I → ℂ := fun t => p (φ.symm (b + w t))
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t =>
    ((hball (hin t)).2.1.comp (φ.continuousAt_symm (hball (hin t)).1)).comp
      (f := fun t : I => b + w t) (continuous_const.add hwc).continuousAt
  have hseg' : ∀ q : I × I, (1 - (q.1 : ℝ)) • v q.2 + (q.1 : ℝ) • A (w q.2) ≠ 0 := fun q => by
    have h1 := hseg q.1 (w q.2) (hw0 _) (by rw [hwn]; exact hεR.trans_le (min_le_right _ _))
    simpa [v, show p (φ.symm b) = 0 by rw [φ.left_inv (mem_chart_source ℂ z)]; exact hp0] using h1
  have e1 := Complex.logChange_eq_of_loops
    (G := fun q : I × I => (1 - (q.1 : ℝ)) • v q.2 + (q.1 : ℝ) • A (w q.2))
    (((by fun_prop : Continuous fun q : I × I => 1 - (q.1 : ℝ)).smul
      (hvc.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (A.continuous.comp (hwc.comp continuous_snd))))
    hseg' fun t => by simp only [v, hw1]
  have e2 := Complex.logChange_eq_of_loops (G := fun q : I × I =>
      α * w q.2 + ((σ q.1 : I) : ℝ) * β * starRingEnd ℂ (w q.2))
    (by fun_prop) (fun q => hαv _ _ (hw0 _)) fun t => by simp only [hw1]
  simp only [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, Icc.coe_one, sub_self,
    zero_add, unitInterval.symm_zero, unitInterval.symm_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, ← hAv] at e1 e2
  have hv0 : ∀ t, v t ≠ 0 := fun t => by simpa using hseg' (0, t)
  have hlog : Complex.logChange v = 2 * π * Complex.I := by
    rw [e1, e2, Complex.logChange_const_mul hα hwc hw0,
      Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hε.ne') (by fun_prop)
        fun _ => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  obtain ⟨l, hl, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hvc hv0
  rw [Complex.logChange_eq hl hexp] at hlog
  have ha : (l 1).im = (l 0).im + 2 * π := by
    have := congrArg Complex.im hlog
    simp at this
    linarith
  rw [Circle.displacement_eq u _ ⟨fun t => G (l t).im, by fun_prop⟩ fun t => ?_]
  · simp [ha, hGd]
  · show Circle.exp (G (l t).im) =
      u ⟨coordCircle z ε (Circle.exp ((1 - (t : ℝ)) * 0 + t * (2 * π))), h _⟩
    have hpt : coordCircle z ε (Circle.exp ((1 - (t : ℝ)) * 0 + t * (2 * π))) =
        φ.symm (b + w t) := by
      simp [coordCircle, φ, b, w, Circle.coe_exp]
      congr 3
      ring
    simp only [hpt]
    refine ((hball (hin t)).2.2 (hpt ▸ h _) (l t).im ?_).symm
    show v t = (‖v t‖ : ℂ) * _
    conv_lhs => rw [← hexp t, ← Complex.re_add_im (l t), Complex.exp_add]
    rw [← hexp t, Complex.norm_exp, Complex.ofReal_exp]

end FloerAnalysis

end
