/-
Almost invariant differentials and parabolic limits.
-/
import Canon.Lemmas.Analysis.Complex.BoundedSequenceLimit
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.Kleinian.Gluing.ParabolicRigidity
import Canon.Lemmas.Kleinian.Gluing.Short.LimitInvariance
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Mathlib.Analysis.Complex.OpenMapping

/-!
# No parabolic limit fixes a point where the differentials survive

Holomorphic `φ n`, bounded on a univalent image `O` of the disc and equal to one at the image of
the centre, are nearly aligned there
with invariant coefficients `μ n`: the loss `‖φ n‖ - Re (μ n φ n)` has integral tending to zero.
Then transformations leaving `μ n` invariant cannot tend to a parabolic one with its fixed point
in `O`: in the limit it would pull the limit differential back to a positive multiple of itself.

## Main results

* `Kleinian.Gluing.isOpen_image_ball`: univalent images of discs are open.
* `Kleinian.Gluing.false_of_tendsto_parabolic`: the impossibility.
-/

open Filter Topology MeasureTheory Set Metric Complex Kleinian.Deformation
open scoped ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A holomorphic injection of a disc has open image. -/
theorem isOpen_image_ball {θ : ℂ → ℂ} {r : ℝ} (hθ : DifferentiableOn ℂ θ (ball 0 r))
    (hinj : InjOn θ (ball 0 r)) : IsOpen (θ '' ball 0 r) := by
  refine ((hθ.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball 0 r).isPreconnected).elim (fun ⟨w, hw⟩ => ?_) fun h => h _ subset_rfl isOpen_ball
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have h1 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by simp [abs_of_pos hr, hr]
  exact absurd (hinj h1 h0 (by rw [hw _ h1, hw _ h0])) (by simp [hr.ne'])

variable {C : ℝ} {φ μ : ℕ → ℂ → ℂ} {θ : ℂ → ℂ} {g : ℕ → SL(2, ℂ)} {M : SL(2, ℂ)}

/-- **No parabolic limit fixes a point where the differentials survive.**  Transformations which
leave the coefficients invariant do not tend to a map of trace two with a finite fixed point in
the image of the disc. -/
theorem false_of_tendsto_parabolic (hθ : DifferentiableOn ℂ θ (ball 0 1))
    (hθi : InjOn θ (ball 0 1)) (hθ0 : θ 0 = 0)
    (hφ : ∀ n, DifferentiableOn ℂ (φ n) (θ '' ball 0 1))
    (hC : ∀ n, ∀ z ∈ θ '' ball 0 1, ‖φ n z‖ ≤ C) (hφ0 : ∀ n, φ n 0 = 1)
    (hμm : ∀ n, Measurable (μ n)) (hμ : ∀ n z, ‖μ n z‖ ≤ 1)
    (hloss : Tendsto (fun n => ∫⁻ z in θ '' ball 0 1,
      ENNReal.ofReal (‖φ n z‖ - (μ n z * φ n z).re)) atTop (𝓝 0))
    (hinv : ∀ n, μ n =ᵐ[volume] beltramiPullback (g n) (μ n)) (hg : Tendsto g atTop (𝓝 M))
    (htr : M 0 0 + M 1 1 = 2) (hc : M 1 0 ≠ 0) (hx : (M 0 0 - 1) / M 1 0 ∈ θ '' ball 0 1) :
    False := by
  set x := (M 0 0 - 1) / M 1 0 with hxdef
  obtain ⟨ξ, hξ, hξx⟩ := hx
  obtain ⟨r', hxr', hr'r⟩ := exists_between (mem_ball_zero_iff.1 hξ)
  have hr'0 : 0 < r' := (norm_nonneg ξ).trans_lt hxr'
  have hsub : ball (0 : ℂ) r' ⊆ ball 0 1 := ball_subset_ball hr'r.le
  set O' := θ '' ball 0 r' with hO'
  have hOopen : IsOpen O' := isOpen_image_ball (hθ.mono hsub) (hθi.mono hsub)
  have hxO : x ∈ O' := ⟨ξ, mem_ball_zero_iff.2 hxr', hξx⟩
  have h0O : (0 : ℂ) ∈ O' := ⟨0, mem_ball_self hr'0, hθ0⟩
  have hOc : IsPreconnected O' :=
    (convex_ball 0 r').isPreconnected.image θ (hθ.mono hsub).continuousOn
  have hOO : O' ⊆ θ '' ball 0 1 := image_mono hsub
  have hOmeas : MeasurableSet (θ '' ball 0 1) := (isOpen_image_ball hθ hθi).measurableSet
  have hux : M 1 0 * x + M 1 1 = 1 := by
    rw [hxdef, mul_div_cancel₀ _ hc]
    linear_combination htr
  have hMx : moebiusMap M x = x := by
    rw [moebiusMap, ← parabolicMap_eq_div M htr hc (by rw [hux]; exact one_ne_zero)]
    simp [parabolicMap, ← hxdef]
  -- a subsequence along which the differentials converge and the losses are summable
  obtain ⟨ns, G, hns, hG, hlimG⟩ :=
    Complex.exists_subseq_tendstoUniformlyOn_closedBall (f := fun n => φ n ∘ θ) hr'r
      (fun n => (hφ n).comp hθ (mapsTo_image θ _))
      fun n z hz => hC n _ (mem_image_of_mem θ hz)
  set F : ℂ → ℂ := G ∘ Function.invFunOn θ (ball 0 r') with hFdef
  have hback : MapsTo (Function.invFunOn θ (ball 0 r')) O' (ball 0 r') := fun z hz =>
    Function.invFunOn_mem hz
  have hF : DifferentiableOn ℂ F O' := hG.comp
    (Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball (hθ.mono hsub) (hθi.mono hsub))
    hback
  have hlimF : TendstoUniformlyOn (fun k => φ (ns k)) F atTop O' := fun u hu => by
    filter_upwards [hlimG u hu] with k hk z hz
    have := hk _ (ball_subset_closedBall (hback hz))
    rwa [Function.comp_apply, Function.invFunOn_eq hz] at this
  obtain ⟨t, ht⟩ := exists_pullback_eventually_eq_mul (φ := fun k => φ (ns k))
    (μ := fun k => μ (ns k)) (g := fun k => g (ns k)) hOopen hOc hF
    (fun z hz w hw => hlimF.tendstoLocallyUniformlyOn.tendsto_comp
      (hF.continuousOn.continuousWithinAt hz) hz (tendsto_nhdsWithin_iff.2
        ⟨hw, hw.eventually_mem (hOopen.mem_nhds hz)⟩))
    (fun z hz => by
      obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 (hOopen.mem_nhds hz)
      refine ⟨ρ, hρ, .of_forall fun k => (hφ _).mono (hρO.trans hOO), ?_⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hloss.comp hns.tendsto_atTop) (fun _ => zero_le) fun k =>
          lintegral_mono_set (hρO.trans hOO))
    (fun k => hμm _) (fun k => hμ _) (fun k => hinv _) (hg.comp hns.tendsto_atTop)
    hxO (by rw [hux]; exact one_ne_zero) (by rwa [hMx])
  have hzero := eventually_eq_zero_of_pullback_parabolic (c := M 1 0) (t := t)
    ((hF.analyticOnNhd hOopen) x hxO) hc (by
      filter_upwards [ht, (((continuous_const.mul continuous_id).add continuous_const).continuousAt
        (x := x)).eventually_ne (show M 1 0 * x + M 1 1 ≠ 0 by rw [hux]; exact one_ne_zero)]
        with z hz hden
      simp only [Pi.add_apply, Pi.mul_apply, id] at hden
      have hu : M 1 0 * (z - x) + 1 = M 1 0 * z + M 1 1 := by linear_combination -hux
      rw [hu, parabolicMap_eq_div M htr hc hden, ← hz]
      simp only [moebiusDeriv, moebiusMap]
      rw [inv_pow, ← pow_mul, div_eq_mul_inv _ (_ ^ 4)])
  have h0 : F 0 = 0 := (hF.analyticOnNhd hOopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hOc hxO hzero h0O
  have h1 : Tendsto (fun k => φ (ns k) 0) atTop (𝓝 (F 0)) :=
    hlimF.tendsto_at h0O
  rw [h0] at h1
  simp only [hφ0, tendsto_const_nhds_iff] at h1
  exact one_ne_zero h1

end Kleinian.Gluing
