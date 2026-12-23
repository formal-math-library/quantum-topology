/-
The symmetry of the forms with a double pole on a compact Riemann surface.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.GreenFormula
import Canon.Lemmas.FurtherTheory.RiemannRelations.Relations
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarForm

/-!
# The symmetry of the forms with a double pole

The form `∂v` of a harmonic function `v` with a simple pole depends only on the pole, and its value
at another point is symmetric in the two points, by Green's formula.

## Main results

* `IsPolarFunction.del_congr`: the form depends only on the pole.
* `IsPolarFunction.del_comm`: it is symmetric.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface Complex
open scoped Topology Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {e e' : atlas ℂ X} {c c' : ℂ} {r r' : ℝ} {k k' z₀ z₁ : ℂ} {u u' F F' : X → ℂ}
  {τ τ' ψ ψ' : atlas ℂ X → ℂ → ℂ}

/-- The holomorphic form depends only on the pole. -/
theorem IsPolarFunction.form_eq (h : IsPolarFunction e c r k z₀ u F τ ψ)
    (h' : IsPolarFunction e c' r' k z₀ u' F' τ' ψ') : ψ = ψ' := by
  have h1 : hermitianProduct X ⟨ψ, h.mem_holomorphicOneForms⟩ =
      hermitianProduct X ⟨ψ', h'.mem_holomorphicOneForms⟩ := LinearMap.ext fun θ => by
    rw [hermitianProduct_apply, hermitianProduct_apply, h.formPairing_conj_eq θ.2,
      h'.formPairing_conj_eq θ.2]
  have h2 := congrArg (· (⟨ψ, h.mem_holomorphicOneForms⟩ - ⟨ψ', h'.mem_holomorphicOneForms⟩))
    (sub_eq_zero.2 h1)
  rw [← map_sub] at h2
  exact sub_eq_zero.1 (eq_zero_of_formPairing_conj_eq_zero
    (sub_mem h.mem_holomorphicOneForms h'.mem_holomorphicOneForms) h2)

/-- **Uniqueness.** The form with a double pole depends only on the pole. -/
theorem IsPolarFunction.del_congr (h : IsPolarFunction e c r k z₀ u F τ ψ)
    (h' : IsPolarFunction e c' r' k z₀ u' F' τ' ψ') (e' : atlas ℂ X) {z : ℂ} (hz : z ∈ e'.1.target)
    (hne : e'.1.symm z ≠ e.1.symm z₀) : del (u + F) e' z = del (u' + F') e' z := by
  set G : X → ℂ := fun x => (u + F) x + -1 * (u' + F') x
  have hG : ∀ (e' : atlas ℂ X) {z : ℂ}, z ∈ e'.1.target → e'.1.symm z ≠ e.1.symm z₀ →
      DifferentiableAt ℂ (G ∘ e'.1.symm) z ∧
        wirtinger (G ∘ e'.1.symm) z = del (u + F) e' z - del (u' + F') e' z :=
    fun e' {z} hz hne => by
      obtain ⟨h1, h2⟩ := h.wirtingerBar_add e' hz hne
      obtain ⟨h3, h4⟩ := h'.wirtingerBar_add e' hz hne
      have h5 := wirtinger_const_mul (-1) h3
      have h6 := wirtinger_add h1 (h3.const_mul (-1))
      rw [h5.1, h5.2, h2, h4, h.form_eq h'] at h6
      refine ⟨differentiableAt_of_wirtingerBar_eq_zero (h1.add (h3.const_mul (-1)))
        (h6.2.trans (by ring)), h6.1.trans ?_⟩
      rw [del, del, indicator_of_mem hz, indicator_of_mem hz]
      ring
  have hsymm : ∀ x : X, (chartMem x).1.symm (chartAt ℂ x x) = x := fun x =>
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hconst : IsLocallyConstant G := MDifferentiable.isLocallyConstant (I := 𝓘(ℂ)) fun x =>
    mdifferentiableAt_of_comp_symm (by
      by_cases hx : x = e.1.symm z₀
      · have h1 : ContinuousAt G ((chartAt ℂ x).symm (chartAt ℂ x x)) := by
          have hz₀ : z₀ ∈ e.1.target :=
            h.ball_subset (ball_subset_ball (by linarith [pos_of_mem_ball h.mem_ball]) h.mem_ball)
          have h2 : ∀ᶠ w in 𝓝 z₀, w ∈ ball c (2 * r) ∩ ball c' (2 * r') :=
            (isOpen_ball.inter isOpen_ball).mem_nhds
              ⟨ball_subset_ball (by linarith [pos_of_mem_ball h.mem_ball]) h.mem_ball,
                ball_subset_ball (by linarith [pos_of_mem_ball h'.mem_ball]) h'.mem_ball⟩
          rw [show (chartAt ℂ x).symm (chartAt ℂ x x) = x from hsymm x, hx]
          refine (h.smooth.continuous.add
            (h'.smooth.continuous.const_mul (-1))).continuousAt.congr ?_
          rw [← e.1.right_inv hz₀] at h2
          filter_upwards [(e.1.continuousAt (e.1.map_target hz₀)).eventually h2,
            e.1.open_source.mem_nhds (e.1.map_target hz₀)] with y h3 h4
          have h5 := h.eq_pole _ h3.1
          have h6 := h'.eq_pole _ h3.2
          rw [e.1.left_inv h4] at h5 h6
          simp only [G, Pi.add_apply, h5, h6]
          ring
        refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
          (h1.comp ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)))).differentiableAt
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with w hw hwt
        refine (hG (chartMem x) hwt fun h3 => hw ?_).1
        exact (chartAt ℂ x).symm.injOn hwt (mem_chart_target ℂ x)
          (h3.trans (hx.symm.trans (hsymm x).symm))
      · exact (hG (chartMem x) (mem_chart_target ℂ x) (by rwa [hsymm])).1)
  have h1 : G ∘ e'.1.symm =ᶠ[𝓝 z] fun _ => G (e'.1.symm z) :=
    (e'.1.continuousAt_symm hz).eventually ((IsLocallyConstant.iff_eventually_eq G).1 hconst _)
  have h2 := (hG e' hz hne).2
  rw [(wirtinger_congr h1).1, (wirtinger_of_differentiableAt (differentiableAt_const _)).1,
    deriv_const] at h2
  exact (sub_eq_zero.1 h2.symm)

/-- The smooth part of a harmonic function with a pole, at the pole of another such function. -/
theorem IsPolarFunction.mul_del_eq (h : IsPolarFunction e c r k z₀ u F τ ψ)
    (h' : IsPolarFunction e' c' r' k' z₁ u' F' τ' ψ') (hτ : ∀ z ∈ ball c' (5 * r'), τ e' z = 0) :
    π * k' * del F e' z₁ = -formPairing (dbar F') (del F) := by
  rw [h'.dbar_eq, ← neg_one_smul ℂ (τ' + _), (formPairing_smul _ _ _).1, formPairing_add_del
    h'.mem_zeroOneForms (conjForm_mem h'.mem_holomorphicOneForms) h.smooth,
    formPairing_conj_del_eq_zero h'.mem_holomorphicOneForms h.smooth, h'.formPairing_eq (del F)
      (del_regular h.smooth).1 (del_regular h.smooth).2 fun z hz =>
        (h.analyticAt_del_smooth e' (h'.ball_subset hz) (by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact hτ w hw)).differentiableAt.differentiableWithinAt]
  ring

/-- **Symmetry.** The form with a double pole, at the pole of another. -/
theorem IsPolarFunction.del_comm (h : IsPolarFunction e c r k z₀ u F τ ψ)
    (h' : IsPolarFunction e' c' r' k' z₁ u' F' τ' ψ') (hne : e.1.symm z₀ ≠ e'.1.symm z₁) :
    k' * del (u + F) e' z₁ = k * del (u' + F') e z₀ := by
  have hz : z₀ ∈ e.1.target :=
    h.ball_subset (ball_subset_ball (by linarith [pos_of_mem_ball h.mem_ball]) h.mem_ball)
  have hz' : z₁ ∈ e'.1.target :=
    h'.ball_subset (ball_subset_ball (by linarith [pos_of_mem_ball h'.mem_ball]) h'.mem_ball)
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := t2_separation hne
  obtain ⟨s, v, G, σ, φ, h1, hsub⟩ := exists_isPolarFunction_of_mem_nhds e hz k (hU.mem_nhds hPU)
  obtain ⟨s', v', G', σ', φ', h1', hsub'⟩ :=
    exists_isPolarFunction_of_mem_nhds e' hz' k' (hV.mem_nhds hQV)
  have hoff : ∀ {e₀ e₁ : atlas ℂ X} {a b z : ℂ} {s s' : ℝ} {U V : Set X}, Disjoint U V → 0 < s →
      e₀.1.symm '' ball a (5 * s) ⊆ U → e₁.1.symm '' ball b (5 * s') ⊆ V → z ∈ ball b (5 * s') →
      e₁.1.symm z ∉ e₀.1.symm '' closedBall a (3 * s) := fun hUV hs hU hV hz h =>
    disjoint_left.1 hUV (hU (image_mono (closedBall_subset_ball (by linarith)) h))
      (hV (mem_image_of_mem _ hz))
  have hs := pos_of_mem_ball h1.mem_ball
  have hs' := pos_of_mem_ball h1'.mem_ball
  have h2 := h1.mul_del_eq h1' fun z hz =>
    h1.form_eq_zero e' z (h1'.ball_subset hz) (hoff hUV hs hsub hsub' hz)
  have h3 := h1'.mul_del_eq h1 fun z hz =>
    h1'.form_eq_zero e z (h1.ball_subset hz) (hoff hUV.symm hs' hsub' hsub hz)
  rw [formPairing_dbar_del_comm h1'.smooth h1.smooth, ← h3, mul_assoc, mul_assoc] at h2
  rw [h.del_congr h1 e' hz' hne.symm, h'.del_congr h1' e hz hne, (h1.del_eq_of_notMem e' hz'
    (hoff hUV hs hsub hsub' (mem_ball_self (by positivity)))).self_of_nhds,
    (h1'.del_eq_of_notMem e hz (hoff hUV.symm hs' hsub' hsub
      (mem_ball_self (by positivity)))).self_of_nhds]
  exact mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) h2

end FurtherTheory.RiemannRelations
