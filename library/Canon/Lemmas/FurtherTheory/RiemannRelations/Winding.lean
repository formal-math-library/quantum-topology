/-
Primitives of holomorphic forms along curves, and functions whose logarithm has them.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Periods
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Integrals along curves and logarithms

A holomorphic form has a primitive along a curve, unique up to a constant.  On a compact connected
surface let `η` be a holomorphic form and `v` a smooth function without zero whose logarithmic `∂̄`
is the conjugate of `η`.  Next to each point `v · exp (2 i Im G)`, for a primitive `G` of `η`, is
holomorphic with the norm of `v`, so by the maximum principle it is constant.  Hence the change of
the logarithm of `v` along a curve is `-2 i` times the imaginary part of the integral of `η`.

## Main definitions

* `FurtherTheory.RiemannRelations.IsPrimitiveAlong`.

## Main results

* `IsPrimitiveAlong.sub_eq_sub`: uniqueness.
* `log_sub_log_eq`: the change of a logarithm of a weak solution of the zero divisor.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface CurveField.Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `Φ` is a primitive of the form `θ` along the curve `γ`: next to each parameter it is a
primitive of the coefficient of `θ` in a chart, read along the curve. -/
def IsPrimitiveAlong (θ : atlas ℂ X → ℂ → ℂ) (γ : ℝ → X) (Φ : ℝ → ℂ) : Prop :=
  ∀ t, ∃ e : atlas ℂ X, γ t ∈ e.1.source ∧ ∃ G : ℂ → ℂ,
    (∀ᶠ z in 𝓝 (e.1 (γ t)), HasDerivAt G (θ e z) z) ∧ ∀ᶠ s in 𝓝 t, Φ s = G (e.1 (γ s))

/-- A function with derivative zero near a point is constant near it. -/
theorem eventually_eq_of_hasDerivAt_zero {D : ℂ → ℂ} {z₀ : ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, HasDerivAt D 0 z) : ∀ᶠ z in 𝓝 z₀, D z = D z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
    (fun w hw => (hball w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hball w hw).deriv) hz (Metric.mem_ball_self hr)

/-- The `∂̄` of an exponential. -/
theorem wirtingerBar_exp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    wirtingerBar (fun w => Complex.exp (g w)) z = wirtingerBar g z * Complex.exp (g z) := by
  have h := (wirtinger_comp (f := Complex.exp) (g := g) (z := z)
    ((Complex.differentiableAt_exp (𝕜 := ℂ)).restrictScalars ℝ) hg).2
  rw [(wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).2,
    (wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).1, Complex.deriv_exp,
    zero_mul, add_zero] at h
  rw [mul_comm]
  exact h

/-- A primitive along a curve is continuous. -/
theorem IsPrimitiveAlong.continuous {θ : atlas ℂ X → ℂ → ℂ} {γ : ℝ → X} {Φ : ℝ → ℂ}
    (hΦ : IsPrimitiveAlong θ γ Φ) (hγ : Continuous γ) : Continuous Φ :=
  continuous_iff_continuousAt.2 fun t => by
    obtain ⟨e, he, G, hG, hΦG⟩ := hΦ t
    exact (ContinuousAt.comp (f := fun s => e.1 (γ s)) hG.self_of_nhds.continuousAt
      ((e.1.continuousAt he).comp hγ.continuousAt)).congr (hΦG.mono fun _ h => h.symm)

section Primitives

variable [RiemannSurface X] {θ : atlas ℂ X → ℂ → ℂ}

/-- Primitives of one form in two charts differ by a constant near each point. -/
theorem eventually_sub_eq_sub (hθ : θ ∈ holomorphicOneForms X) {p : X} {e e' : atlas ℂ X}
    (hp : p ∈ e.1.source) (hp' : p ∈ e'.1.source) {G H : ℂ → ℂ}
    (hG : ∀ᶠ z in 𝓝 (e.1 p), HasDerivAt G (θ e z) z)
    (hH : ∀ᶠ z in 𝓝 (e'.1 p), HasDerivAt H (θ e' z) z) :
    ∀ᶠ y in 𝓝 p, G (e.1 y) - H (e'.1 y) = G (e.1 p) - H (e'.1 p) := by
  set T := e.1.symm.trans e'.1
  have hT : ∀ y ∈ e.1.source, T (e.1 y) = e'.1 y := fun y hy => by
    simp [T, e.1.left_inv hy]
  have hs : e.1 p ∈ T.source := by simp [T, e.1.left_inv hp, hp', e.1.map_source hp]
  have hTc : Tendsto T (𝓝 (e.1 p)) (𝓝 (e'.1 p)) := by
    have := T.continuousAt hs
    rwa [ContinuousAt, hT p hp] at this
  have h0 : ∀ᶠ z in 𝓝 (e.1 p), HasDerivAt (fun w => G w - H (T w)) 0 z := by
    filter_upwards [hG, hTc.eventually hH, T.open_source.mem_nhds hs] with z h1 h2 h3
    have h4 := h1.sub (h2.comp z (differentiableAt_transition e' e h3).hasDerivAt)
    rwa [(hθ e' e).2.2 z h3, sub_self] at h4
  filter_upwards [(e.1.continuousAt hp).eventually (eventually_eq_of_hasDerivAt_zero h0),
    e.1.open_source.mem_nhds hp] with y hy hys
  simpa only [hT y hys, hT p hp] using hy

variable {γ : ℝ → X} {Φ : ℝ → ℂ}

/-- A primitive along a curve is, next to each parameter, a primitive in any chart. -/
theorem IsPrimitiveAlong.eventually_sub_eq (hΦ : IsPrimitiveAlong θ γ Φ)
    (hθ : θ ∈ holomorphicOneForms X) (hγ : Continuous γ) (t : ℝ) {e : atlas ℂ X}
    (he : γ t ∈ e.1.source) {G : ℂ → ℂ} (hG : ∀ᶠ z in 𝓝 (e.1 (γ t)), HasDerivAt G (θ e z) z) :
    ∀ᶠ s in 𝓝 t, Φ s - G (e.1 (γ s)) = Φ t - G (e.1 (γ t)) := by
  obtain ⟨e', he', H, hH, hΦH⟩ := hΦ t
  filter_upwards [hΦH, hγ.continuousAt.eventually (eventually_sub_eq_sub hθ he' he hH hG)]
    with s h1 h2
  rw [h1, h2, hΦH.self_of_nhds]

/-- Two primitives along a curve differ by a constant. -/
theorem IsPrimitiveAlong.sub_eq_sub (hΦ : IsPrimitiveAlong θ γ Φ) {Ψ : ℝ → ℂ}
    (hΨ : IsPrimitiveAlong θ γ Ψ) (hθ : θ ∈ holomorphicOneForms X) (hγ : Continuous γ) (s t : ℝ) :
    Φ t - Φ s = Ψ t - Ψ s := by
  have h : IsLocallyConstant fun x => Φ x - Ψ x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨e, he, G, hG, hΨG⟩ := hΨ x
      filter_upwards [hΦ.eventually_sub_eq hθ hγ x he hG, hΨG] with y h1 h2
      rw [h2, h1, hΨG.self_of_nhds]
  linear_combination h.apply_eq_of_preconnectedSpace t s

omit [RiemannSurface X] in
/-- A primitive may be read along a curve with another parameter. -/
theorem IsPrimitiveAlong.comp (hΦ : IsPrimitiveAlong θ γ Φ) {p : ℝ → ℝ} (hp : Continuous p) :
    IsPrimitiveAlong θ (γ ∘ p) (Φ ∘ p) := fun t => by
  obtain ⟨e, he, G, hG, hΦG⟩ := hΦ (p t)
  exact ⟨e, he, G, hG, hp.continuousAt.eventually hΦG⟩

end Primitives

section Unit

variable [CompactSpace X] [ConnectedSpace X] {η : atlas ℂ X → ℂ → ℂ} {v : X → ℂ}

/-- Next to each point a function without zero whose logarithmic `∂̄` is the conjugate of a
holomorphic form is a constant times `exp (conj G - G)` for a primitive `G`. -/
theorem eventually_mul_exp_eq (hv : IsSmoothFunction v)
    (hvd : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      dbar v e z = conj (η e z) * v (e.1.symm z))
    {p : X} {e : atlas ℂ X} (hp : p ∈ e.1.source) {G : ℂ → ℂ}
    (hG : ∀ᶠ z in 𝓝 (e.1 p), HasDerivAt G (η e z) z)
    (hη : η ∈ holomorphicOneForms X) :
    ∀ᶠ y in 𝓝 p, v y * Complex.exp (G (e.1 y) - conj (G (e.1 y))) =
      v p * Complex.exp (G (e.1 p) - conj (G (e.1 p))) := by
  -- the local holomorphic function with the norm of `v`
  have hloc : ∀ {p : X} {e : atlas ℂ X}, p ∈ e.1.source → ∀ {G : ℂ → ℂ},
      (∀ᶠ z in 𝓝 (e.1 p), HasDerivAt G (η e z) z) → IsLocalMax (fun y => ‖v y‖) p →
      ∀ᶠ y in 𝓝 p, v y * Complex.exp (G (e.1 y) - conj (G (e.1 y))) =
        v p * Complex.exp (G (e.1 p) - conj (G (e.1 p))) := by
    intro p e hp G hG hmax
    set K : ℂ → ℂ := fun z => v (e.1.symm z) * Complex.exp (G z - conj (G z)) with hK
    have hd : ∀ᶠ z in 𝓝 (e.1 p), DifferentiableAt ℂ K z := by
      filter_upwards [hG, e.1.open_target.mem_nhds (e.1.map_source hp)] with z h1 h2
      have hGr : DifferentiableAt ℝ G z := h1.differentiableAt.restrictScalars ℝ
      have hGc : DifferentiableAt ℝ (fun w => conj (G w)) z :=
        Complex.conjCLE.differentiableAt.comp z hGr
      have hq : DifferentiableAt ℝ (fun w => G w + (-1 : ℂ) * conj (G w)) z :=
        hGr.add (hGc.const_mul _)
      have hE : DifferentiableAt ℝ
          (fun w => Complex.exp (G w + (-1 : ℂ) * conj (G w))) z := hq.cexp
      have hKE : K = fun w => (v ∘ e.1.symm) w * Complex.exp (G w + (-1 : ℂ) * conj (G w)) := by
        funext w
        simp [K, sub_eq_add_neg]
      have hvz := hvd e z h2
      rw [dbar, indicator_of_mem h2] at hvz
      refine differentiableAt_of_wirtingerBar_eq_zero ?_ ?_
      · rw [hKE]
        exact (hv.differentiableAt e h2).mul hE
      · rw [hKE, (wirtinger_mul (hv.differentiableAt e h2) hE).2, hvz, wirtingerBar_exp hq,
          (wirtinger_add hGr (hGc.const_mul _)).2, (wirtinger_const_mul _ hGc).2,
          (wirtinger_conj hGr).2, (wirtinger_of_differentiableAt h1.differentiableAt).1,
          (wirtinger_of_differentiableAt h1.differentiableAt).2, h1.deriv]
        simp only [Function.comp_apply]
        ring
    have hnorm : ∀ z, ‖K z‖ = ‖v (e.1.symm z)‖ := fun z => by
      have h0 : (G z - conj (G z)).re = 0 := by simp
      rw [hK, norm_mul, Complex.norm_exp, h0, Real.exp_zero, mul_one]
    have hKmax : IsLocalMax (norm ∘ K) (e.1 p) := by
      filter_upwards [(e.1.continuousAt_symm (e.1.map_source hp)).eventually
        (show ∀ᶠ y in 𝓝 (e.1.symm (e.1 p)), ‖v y‖ ≤ ‖v p‖ by rw [e.1.left_inv hp]; exact hmax)]
        with z hz
      simpa only [Function.comp_apply, hnorm, e.1.left_inv hp] using hz
    filter_upwards [(e.1.continuousAt hp).eventually
      (Complex.eventually_eq_of_isLocalMax_norm hd hKmax), e.1.open_source.mem_nhds hp]
      with y hy hys
    simpa only [hK, e.1.left_inv hys, e.1.left_inv hp] using hy
  -- the norm of `v` is constant
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.continuous.norm.continuousOn
  have hmax : ∀ y, ‖v y‖ ≤ ‖v x₀‖ := fun y => hx₀ (mem_univ y)
  have hconst : {y | ‖v y‖ = ‖v x₀‖} = univ := by
    refine IsClopen.eq_univ ⟨isClosed_eq hv.continuous.norm continuous_const,
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩ ⟨x₀, rfl⟩
    let e : atlas ℂ X := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
    have hye : y ∈ e.1.source := mem_chart_source ℂ y
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.1.open_target _ (e.1.map_source hye)
    obtain ⟨H, hH⟩ := ((hη e e).1.mono hball).isExactOn_ball
    have hH' : ∀ᶠ z in 𝓝 (e.1 y), HasDerivAt H (η e z) z :=
      (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)).mono hH
    have hym : IsLocalMax (fun y => ‖v y‖) y :=
      Eventually.of_forall fun x => (hmax x).trans (show ‖v y‖ = ‖v x₀‖ from hy).ge
    filter_upwards [hloc hye hH' hym] with x hx
    have h1 := congrArg norm hx
    have h0 : ∀ w : ℂ, ‖Complex.exp (w - conj w)‖ = 1 := fun w => by
      simp [Complex.norm_exp]
    rw [norm_mul, norm_mul, h0, h0, mul_one, mul_one] at h1
    exact h1.trans hy
  have hall : ∀ y, ‖v y‖ = ‖v x₀‖ := fun y => (hconst.symm ▸ mem_univ y : y ∈ {y | ‖v y‖ = ‖v x₀‖})
  exact hloc hp hG (Eventually.of_forall fun y => ((hall y).trans (hall p).symm).le)

/-- Along a curve a function without zero whose logarithmic `∂̄` is the conjugate of a holomorphic
form is a constant times `exp (conj Φ - Φ)` for a primitive `Φ`. -/
theorem mul_exp_eq_mul_exp (hv : IsSmoothFunction v)
    (hvd : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      dbar v e z = conj (η e z) * v (e.1.symm z))
    (hη : η ∈ holomorphicOneForms X) {γ : ℝ → X} (hγ : Continuous γ) {Φ : ℝ → ℂ}
    (hΦ : IsPrimitiveAlong η γ Φ) (s t : ℝ) :
    v (γ s) * Complex.exp (Φ s - conj (Φ s)) = v (γ t) * Complex.exp (Φ t - conj (Φ t)) := by
  have h : IsLocallyConstant fun x => v (γ x) * Complex.exp (Φ x - conj (Φ x)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨e, he, G, hG, hΦG⟩ := hΦ x
      filter_upwards [hΦG, hγ.continuousAt.eventually (eventually_mul_exp_eq hv hvd he hG hη)]
        with y h1 h2
      rw [h1, h2, hΦG.self_of_nhds]
  exact h.apply_eq_of_preconnectedSpace s t

variable [RiemannSurface X]

/-- **The change of a logarithm.** Let the form of a weak solution `f` of the zero divisor be the
conjugate of a holomorphic form `η` plus `∂̄u`.  Then a logarithm of `f` along a curve changes by
the change of `u` less twice the imaginary part, times `i`, of the integral of `η`. -/
theorem log_sub_log_eq {f u : X → ℂ} {σ : atlas ℂ X → ℂ → ℂ}
    (hf : IsWeakSolution (0 : X →₀ ℤ) f σ) (hη : η ∈ holomorphicOneForms X)
    (hu : IsSmoothFunction u) (hσ : σ = (fun e z => conj (η e z)) + dbar u) {γ : ℝ → X}
    (hγ : Continuous γ) {Φ : ℝ → ℂ} (hΦ : IsPrimitiveAlong η γ Φ) {J : ℝ → ℂ} {s t : ℝ}
    (hst : s ≤ t) (hJ : ContinuousOn J (Icc s t)) (hfc : ∀ x ∈ Icc s t, ContinuousAt f (γ x))
    (hfJ : ∀ x ∈ Icc s t, f (γ x) = Complex.exp (J x)) :
    J t - J s = u (γ t) - u (γ s) - 2 * Complex.I * ((Φ t - Φ s).im : ℂ) := by
  obtain ⟨w, hw, -, hwd, hwf⟩ := hf.exists_unit_eq
  have hfw : ∀ x ∈ Icc s t, f (γ x) = w (γ x) := fun x hx => by
    set c := chartAt ℂ (γ x)
    have hs : c.symm (c (γ x)) = γ x := c.left_inv (mem_chart_source ℂ _)
    have hcs : Tendsto c.symm (𝓝[≠] (c (γ x))) (𝓝 (γ x)) := by
      have := c.continuousAt_symm (mem_chart_target ℂ (γ x))
      rw [ContinuousAt, hs] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (((hfc x hx).tendsto.comp hcs).congr' (hwf (γ x)))
      (hw.continuous.continuousAt.tendsto.comp hcs)
  set v : X → ℂ := fun x => w x * Complex.exp (-u x)
  have hexp : IsSmoothFunction fun x => Complex.exp (-u x) := fun e => (hu e).neg.cexp (𝕜 := ℝ)
  have hv : IsSmoothFunction v := hw.mul hexp
  have hvd : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      dbar v e z = conj (η e z) * v (e.1.symm z) := fun e z hz => by
    have h1 := (dbar_mul hw hexp e hz).2
    have h2 : dbar (fun x => Complex.exp (-u x)) e z =
        -dbar u e z * Complex.exp (-u (e.1.symm z)) := by
      have h3 := wirtingerBar_exp (g := fun w => -1 * (u ∘ e.1.symm) w) (z := z)
        ((hu.differentiableAt e hz).const_mul _)
      rw [(wirtinger_const_mul _ (hu.differentiableAt e hz)).2] at h3
      simpa [dbar, indicator_of_mem hz, Function.comp_def] using h3
    have h4 := hwd e z hz
    rw [hσ] at h4
    simp only [Pi.add_apply] at h4
    rw [show v = w * fun x => Complex.exp (-u x) from rfl, h1, h2, h4]
    simp only [Pi.mul_apply]
    ring
  have hmain := mul_exp_eq_mul_exp hv hvd hη hγ hΦ
  have hq : ∀ x ∈ Icc s t, Complex.exp (J x - u (γ x) + (Φ x - conj (Φ x))) =
      v (γ x) * Complex.exp (Φ x - conj (Φ x)) := fun x hx => by
    rw [Complex.exp_add, sub_eq_add_neg, Complex.exp_add, ← hfJ x hx, hfw x hx]
  have hΦc := hΦ.continuous hγ
  have hc := Complex.isCoveringMap_exp.constOn_of_comp
    (g := fun x => J x - u (γ x) + (Φ x - conj (Φ x))) isPreconnected_Icc
    ((hJ.sub (hu.continuous.comp hγ).continuousOn).add
      (hΦc.sub (Complex.continuous_conj.comp hΦc)).continuousOn)
    (fun x hx y hy => Subtype.ext ((hq x hx).trans ((hmain x y).trans (hq y hy).symm)))
    (right_mem_Icc.2 hst) (left_mem_Icc.2 hst)
  have h3 : ∀ w : ℂ, w - conj w = 2 * Complex.I * (w.im : ℂ) := fun w => by
    apply Complex.ext <;> simp
    ring
  simp only [h3] at hc
  rw [Complex.sub_im]
  push_cast
  linear_combination hc

end Unit

end FurtherTheory.RiemannRelations
