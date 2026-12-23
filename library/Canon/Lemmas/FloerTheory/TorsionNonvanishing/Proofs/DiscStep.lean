/-
A function with two zeros in a coordinate disc and one outside it.
-/
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn

/-!
# Steps in coordinate discs

For two nearby points of a coordinate disc the quotient of their coordinate differences has a
logarithm near the rim of the disc, so it continues by one to the surface: a function which winds
once round the first point and has no other singular point but the second.  With it the values of
an integer function at the two points differ by what the angle of the function turns along the
jumps.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_discStep`: the function.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer Complex

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.SpinClass PoleDegree

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The quotient of the differences to two points, made one outside the disc of radius `R` about
`c` by cutting off its logarithm. -/
private def stepModel (c a b : ℂ) (R : ℝ) (u : ℂ) : ℂ :=
  if ‖u - c‖ ≤ R / 2 then (u - a) / (u - b)
  else exp ((max 0 (2 - 2 * ‖u - c‖ / R) : ℝ) * log ((u - a) / (u - b)))

private theorem slitPlane_ratio {c a b u : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a - c‖ < R / 8)
    (hb : ‖b - c‖ < R / 8) (hu : R / 2 ≤ ‖u - c‖) :
    u - b ≠ 0 ∧ (u - a) / (u - b) ∈ slitPlane := by
  have h1 : R / 2 - R / 8 < ‖u - b‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub u b c
    linarith
  have hne : u - b ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hne, ball_one_subset_slitPlane ?_⟩
  rw [mem_ball, dist_eq_norm, div_sub_one hne, norm_div, sub_sub_sub_cancel_left,
    div_lt_one (norm_pos_iff.2 hne)]
  have h2 := norm_sub_le_norm_sub_add_norm_sub b c a
  rw [norm_sub_rev c a] at h2
  linarith

private theorem stepModel_of_le {c a b u : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a - c‖ < R / 8)
    (hb : ‖b - c‖ < R / 8) (hu : R / 2 ≤ ‖u - c‖) :
    stepModel c a b R u = exp ((max 0 (2 - 2 * ‖u - c‖ / R) : ℝ) * log ((u - a) / (u - b))) := by
  rw [stepModel]
  split_ifs with h
  · rw [le_antisymm h hu, show 2 - 2 * (R / 2) / R = 1 by field_simp; ring,
      max_eq_right zero_le_one, ofReal_one, one_mul,
      exp_log (slitPlane_ne_zero (slitPlane_ratio hR ha hb hu).2)]
  · rfl

private theorem continuousAt_stepModel {c a b u : ℂ} {R : ℝ} (hR : 0 < R) (ha : ‖a - c‖ < R / 8)
    (hb : ‖b - c‖ < R / 8) (hua : u ≠ a) (hub : u ≠ b) :
    ContinuousAt (stepModel c a b R) u ∧ stepModel c a b R u ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hn : Continuous fun w : ℂ => ‖w - c‖ := by fun_prop
    have hin : ContinuousWithinAt (stepModel c a b R) {w | ‖w - c‖ ≤ R / 2} u := by
      by_cases hu : u ∈ {w : ℂ | ‖w - c‖ ≤ R / 2}
      · exact ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.2 hub)).continuousWithinAt.congr (fun w hw => if_pos hw) (if_pos hu)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hu ((isClosed_le hn continuous_const).closure_eq ▸ h)
    have hout : ContinuousWithinAt (stepModel c a b R) {w | R / 2 ≤ ‖w - c‖} u := by
      by_cases hu : u ∈ {w : ℂ | R / 2 ≤ ‖w - c‖}
      · have hcont : ContinuousAt (fun w : ℂ => exp ((max 0 (2 - 2 * ‖w - c‖ / R) : ℝ) *
            log ((w - a) / (w - b)))) u :=
          ((continuous_ofReal.comp (by fun_prop : Continuous fun w : ℂ =>
            max 0 (2 - 2 * ‖w - c‖ / R))).continuousAt.mul
              (((continuousAt_id.sub continuousAt_const).div
                (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hub)).clog
              (slitPlane_ratio hR ha hb hu).2)).cexp
        exact hcont.continuousWithinAt.congr (fun w hw => stepModel_of_le hR ha hb hw)
          (stepModel_of_le hR ha hb hu)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hu ((isClosed_le continuous_const hn).closure_eq ▸ h)
    have h := hin.union hout
    rwa [show {w : ℂ | ‖w - c‖ ≤ R / 2} ∪ {w | R / 2 ≤ ‖w - c‖} = univ from
      eq_univ_of_forall fun w => (le_total ‖w - c‖ (R / 2)).imp id id, continuousWithinAt_univ] at h
  · rw [stepModel]
    split_ifs
    · exact div_ne_zero (sub_ne_zero.2 hua) (sub_ne_zero.2 hub)
    · exact exp_ne_zero _

/-- **A step in a coordinate disc.**  Two different points near the middle of a coordinate disc
are the singular points of a function that is one outside the disc, continuous and without zeros
elsewhere, zero at the two, and that winds once round the first. -/
theorem exists_discStep {x : S} {R : ℝ} (hR : 0 < R)
    (hball : closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target) {q p : S}
    (hq : q ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (R / 8))
    (hp : p ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (R / 8)) (hqp : q ≠ p) :
    ∃ f : S → ℂ, f q = 0 ∧ f p = 0 ∧ (∀ y, y ≠ q → y ≠ p → ContinuousAt f y ∧ f y ≠ 0) ∧
      (∀ y ∉ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) R, f y = 1) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        Winds (fun θ => f ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) 1 := by
  classical
  set φ := chartAt ℂ x
  set c := φ x
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hsrc : ∀ {y}, y ∈ φ.symm '' ball c (R / 8) → y ∈ φ.source ∧ ‖φ y - c‖ < R / 8 := by
    rintro _ ⟨u, hu, rfl⟩
    have ht := hball (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hu)
    exact ⟨φ.map_target ht, by rw [φ.right_inv ht, ← dist_eq_norm]; exact hu⟩
  obtain ⟨hqs, hqc⟩ := hsrc hq
  obtain ⟨hps, hpc⟩ := hsrc hp
  have hne : φ q ≠ φ p := fun e => hqp (φ.injOn hqs hps e)
  set f : S → ℂ := fun y => if y ∈ φ.source then stepModel c (φ q) (φ p) R (φ y) else 1
  have hK : IsClosed (φ.symm '' closedBall c R) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
  have hout : ∀ y ∉ φ.symm '' closedBall c R, f y = 1 := fun y hy => by
    simp only [f]
    split_ifs with hys
    · have hfar : R < ‖φ y - c‖ := not_le.1 fun h =>
        hy ⟨φ y, by rwa [mem_closedBall, dist_eq_norm], φ.left_inv hys⟩
      rw [stepModel_of_le hR hqc hpc (by linarith), max_eq_left, ofReal_zero, zero_mul, exp_zero]
      rw [sub_nonpos, le_div_iff₀ hR]
      linarith
    · rfl
  refine ⟨f, ?_, ?_, fun y hyq hyp => ?_, hout, ?_⟩
  · simp only [f, if_pos hqs, stepModel, if_pos (hqc.le.trans (by linarith : R / 8 ≤ R / 2))]
    simp
  · simp only [f, if_pos hps, stepModel, if_pos (hpc.le.trans (by linarith : R / 8 ≤ R / 2))]
    simp
  · by_cases hys : y ∈ φ.source
    · obtain ⟨h1, h2⟩ := continuousAt_stepModel hR hqc hpc (u := φ y)
        (fun e => hyq (φ.injOn hys hqs e)) fun e => hyp (φ.injOn hys hps e)
      refine ⟨(h1.comp (φ.continuousAt hys)).congr ?_, by simpa [f, hys] using h2⟩
      filter_upwards [φ.open_source.mem_nhds hys] with z hz
      simp [f, hz]
    · have hyK : y ∉ φ.symm '' closedBall c R := fun ⟨u, hu, e⟩ =>
        hys (e ▸ φ.map_target (hball hu))
      refine ⟨continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_, by simp [f, hys]⟩
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
      exact (hout z hz).symm
  · set ψ := chartAt ℂ q
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
    have hqψ := mem_chart_source ℂ q
    set T : ℂ → ℂ := fun w => φ (ψ.symm w)
    set G : ℂ → ℂ := fun w => (T w - φ q) / (T w - φ p)
    have hT0 : T (ψ q) = φ q := congrArg φ (ψ.left_inv hqψ)
    have hd := (ChartChange.hasStrictDerivAt hψ hat hqψ hqs).hasDerivAt
    have ha0 := ChartChange.deriv_ne_zero hψ hat hqψ hqs
    have hne' : T (ψ q) - φ p ≠ 0 := by rw [hT0]; exact sub_ne_zero.2 hne
    have hG : HasDerivAt G (deriv (φ ∘ ψ.symm) (ψ q) / (φ q - φ p)) (ψ q) := by
      refine ((hd.sub_const (φ q)).fun_div (hd.sub_const (φ p)) hne').congr_deriv ?_
      have e : (φ ∘ ψ.symm) (ψ q) = φ q := hT0
      rw [e, sub_self, zero_mul, sub_zero]
      field_simp [sub_ne_zero.2 hne]
      rfl
    set U : Set ℂ := {w | w ∈ ψ.target ∧ ψ.symm w ∈ φ.source ∧ ψ.symm w ≠ p ∧
      ‖T w - c‖ < R / 2}
    have hev : ∀ᶠ w in 𝓝 (ψ q), w ∈ U := by
      have hc : ContinuousAt ψ.symm (ψ q) := ψ.continuousAt_symm (ψ.map_source hqψ)
      have hcT : ContinuousAt T (ψ q) :=
        (φ.continuousAt hqs).comp_of_eq hc (ψ.left_inv hqψ)
      filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hqψ),
        hc.preimage_mem_nhds (φ.open_source.mem_nhds (by rwa [ψ.left_inv hqψ])),
        hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds
          (show ψ.symm (ψ q) ∈ ({p} : Set S)ᶜ by rw [ψ.left_inv hqψ]; exact hqp)),
        (hcT.sub continuousAt_const).norm.eventually (gt_mem_nhds
          (show ‖T (ψ q) - c‖ < R / 2 by rw [hT0]; linarith))] with w h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hGc : ContinuousOn G U := fun w hw => by
      have hcT : ContinuousAt T w :=
        (φ.continuousAt hw.2.1).comp_of_eq (ψ.continuousAt_symm hw.1) rfl
      exact ((hcT.sub continuousAt_const).div (hcT.sub continuousAt_const)
        (sub_ne_zero.2 fun e => hw.2.2.1 (φ.injOn hw.2.1 hps e))).continuousWithinAt
    have hw := eventually_winds_fderiv hev hGc
      (hG.hasFDerivAt.restrictScalars ℝ) (Or.inl rfl) (by
        set a := deriv (φ ∘ ψ.symm) (ψ q) / (φ q - φ p)
        have ha : a ≠ 0 := div_ne_zero ha0 (sub_ne_zero.2 hne)
        have := Complex.normSq_pos.2 ha
        simp [Complex.normSq_apply] at this ⊢
        nlinarith)
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [hw, Ioo_mem_nhdsGT hε] with r hr hrε
    convert hr.2 using 1
    funext θ
    have hU : ψ q + r * rim θ ∈ U := hεU (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul_rim hrε.1.le]
      exact hrε.2)
    simp only [f, G, hT0, sub_self, zero_div, sub_zero, if_pos hU.2.1, stepModel]
    rw [if_pos hU.2.2.2.le]

end FloerTheory.TorsionNonvanishing

end
