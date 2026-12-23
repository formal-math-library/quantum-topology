/-
The pull-back of connections on the three-sphere along maps of the sphere.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Developing
import Canon.Lemmas.InstantonFloer.Gauge

/-!
# Pull-backs of connections on the 3-sphere

A map of the quaternions which preserves the unit sphere pulls one-forms on parts of the sphere back
to one-forms.

## Main definition

* `FurtherProofs.InstantonKnot.pullForm`: the pull-back of a one-form.

## Main results

* `FurtherProofs.InstantonKnot.alongCurve_pullForm`: values on velocities of curves.
* `FurtherProofs.InstantonKnot.curvatureForm_pullForm`: pull-backs of flat connections are flat.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The pull-back of the one-form `A` on a part of the unit sphere along a map `Ψ` of the
quaternions which preserves the sphere. -/
def pullForm (Ψ : ℍ[ℝ] → ℍ[ℝ]) (A : Form) : Form := fun a x =>
  radialForm A (Ψ x) (fderiv ℝ Ψ x (x * imUnit a))

variable {Ψ : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {V V' : Set ℍ[ℝ]} {x : ℍ[ℝ]}

/-- A tangent vector of the sphere in the left-invariant frame. -/
theorem sum_coframe_smul (hx : ‖x‖ = 1) {v : ℍ[ℝ]} (hv : ⟪x, v⟫ = 0) :
    ∑ a, coframe a x v • (x * imUnit a) = v := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  obtain ⟨P, rfl⟩ : ∃ P, v = x * P := ⟨x⁻¹ * v, (mul_inv_cancel_left₀ hx0 v).symm⟩
  have h2 : P.re = 0 := by
    have h := inner_mul_mul_left x 1 P
    rw [mul_one, hv, hx, one_pow, one_mul] at h
    simpa [inner_eq_components] using h.symm
  conv_rhs => rw [eq_smul_imUnit_of_re_eq_zero h2]
  simp only [coframe_mul _ hx0, Fin.sum_univ_three, mul_add, mul_smul_comm]
  simp [inner_eq_components, re_imUnit, imUnit_coords]

/-- The value of the pull-back on a tangent vector. -/
theorem radialForm_pullForm (hx : ‖x‖ = 1) {v : ℍ[ℝ]} (hv : ⟪x, v⟫ = 0) :
    radialForm (pullForm Ψ A) x v = radialForm A (Ψ x) (fderiv ℝ Ψ x v) := by
  conv_rhs => rw [← sum_coframe_smul hx hv]
  rw [radialForm_apply, hx, inv_one, one_smul, map_sum, map_sum]
  simp only [map_smul]
  rfl

/-- **Velocities of curves**: the pull-back takes the value of the form on the image curve. -/
theorem alongCurve_pullForm {c : ℝ → ℍ[ℝ]} {τ : ℝ} (hΨ : DifferentiableAt ℝ Ψ (c τ))
    (hc : DifferentiableAt ℝ c τ) (hn : ∀ᶠ t in 𝓝 τ, ‖c t‖ = 1) (h1 : ‖Ψ (c τ)‖ = 1) :
    alongCurve (pullForm Ψ A) c τ = alongCurve A (fun t => Ψ (c t)) τ := by
  have h2 : HasDerivAt (fun t => Ψ (c t)) (fderiv ℝ Ψ (c τ) (deriv c τ)) τ :=
    hΨ.hasFDerivAt.comp_hasDerivAt τ hc.hasDerivAt
  have h3 : ⟪c τ, deriv c τ⟫ = 0 := by
    have h := hc.hasDerivAt.norm_sq.unique ((hasDerivAt_const τ ((1 : ℝ) ^ 2)).congr_of_eventuallyEq
      (hn.mono fun t ht => congrArg (fun r : ℝ => r ^ 2) ht))
    simpa using h
  rw [alongCurve_eq_radialForm _ _ hn.self_of_nhds, alongCurve_eq_radialForm A _ h1, h2.deriv,
    radialForm_pullForm hn.self_of_nhds h3]

theorem isOpen_cone (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V}) :
    IsOpen {y : ℍ[ℝ] | y ≠ 0 ∧ ‖y‖⁻¹ • y ∈ V} := isOpen_ne.inter hV

/-- The pull-back of a smooth form is smooth. -/
theorem contDiffAt_pullForm (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V}) (hA : ∀ a, SmoothOn (A a) V)
    (hΨ : ContDiff ℝ ∞ Ψ) (h1 : ‖Ψ x‖ = 1) (hx : Ψ x ∈ V) (a : Fin 3) :
    ContDiffAt ℝ ∞ (pullForm Ψ A a) x := by
  have h2 : ContDiffAt ℝ ∞ (radialForm A) (Ψ x) := contDiffAt_radialForm hA (isOpen_cone hV)
    (fun z hz => hz) ⟨fun h => by simp [h] at h1, by rwa [h1, inv_one, one_smul]⟩
  exact (h2.comp x hΨ.contDiffAt).clm_apply ((hΨ.fderiv_right (m := ∞) le_rfl).contDiffAt.clm_apply
    (contDiffAt_id.mul contDiffAt_const))

/-- The pull-back of a smooth form is smooth. -/
theorem smoothOn_pullForm (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V}) (hA : ∀ a, SmoothOn (A a) V)
    (hΨ : ContDiff ℝ ∞ Ψ) (h : ∀ x ∈ V', ‖x‖ = 1 ∧ ‖Ψ x‖ = 1 ∧ Ψ x ∈ V) (a : Fin 3) :
    SmoothOn (pullForm Ψ A a) V' := fun y hy => by
  obtain ⟨h1, h2, h3⟩ := h _ hy
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at h1
  exact (ContDiffAt.comp (g := pullForm Ψ A a) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
    (contDiffAt_pullForm hV hA hΨ h2 h3 a) (contDiffAt_inv_norm_smul hy0)).contDiffWithinAt

/-- The values of the pull-back are imaginary. -/
theorem re_pullForm (hre : ∀ a, ∀ y ∈ V, (A a y).re = 0) (h1 : ‖Ψ x‖ = 1) (hx : Ψ x ∈ V)
    (a : Fin 3) : (pullForm Ψ A a x).re = 0 :=
  re_radialForm hre (by rwa [h1, inv_one, one_smul]) _

/-- **Pull-backs of flat connections are flat.** -/
theorem curvatureForm_pullForm (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V})
    (hA : ∀ a, SmoothOn (A a) V) (hre : ∀ a, ∀ y ∈ V, (A a y).re = 0)
    (hflat : ∀ a, ∀ y ∈ V, curvatureForm A a y = 0) (hΨ : ContDiff ℝ ∞ Ψ) (h1 : ‖Ψ x‖ = 1)
    (hx : Ψ x ∈ V) (a : Fin 3) : curvatureForm (pullForm Ψ A) a x = 0 := by
  have h2 : Ψ x ∈ {y : ℍ[ℝ] | y ≠ 0 ∧ ‖y‖⁻¹ • y ∈ V} :=
    ⟨fun h => by simp [h] at h1, by rwa [h1, inv_one, one_smul]⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_cone hV) _ h2
  obtain ⟨W, hW⟩ := exists_isDeveloping hA hre hflat Metric.isOpen_ball (fun z hz => hb hz)
    ((convex_ball (Ψ x) ε).starConvex (Metric.mem_ball_self hε))
  set g : ℍ[ℝ] → ℍ[ℝ] := fun y => (W (Ψ y))⁻¹
  have hO : ∀ᶠ y in 𝓝 x, Ψ y ∈ Metric.ball (Ψ x) ε :=
    hΨ.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have h0 {y : ℍ[ℝ]} (hy : Ψ y ∈ Metric.ball (Ψ x) ε) : W (Ψ y) ≠ 0 := fun h => by
    simpa [h] using hW.norm_eq _ hy
  have hw {y : ℍ[ℝ]} (hy : Ψ y ∈ Metric.ball (Ψ x) ε) : ContDiffAt ℝ ∞ (fun y => W (Ψ y)) y :=
    (hW.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).comp y hΨ.contDiffAt
  have h3 (b : Fin 3) : pullForm Ψ A b =ᶠ[𝓝 x] gaugeTransform g 0 b := by
    filter_upwards [hO] with y hy
    have h4 : HasFDerivAt (fun y => W (Ψ y)) ((fderiv ℝ W (Ψ y)).comp (fderiv ℝ Ψ y)) y :=
      ((hW.smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.comp y (hΨ.differentiable (by simp) y).hasFDerivAt
    rw [gaugeTransform, frameDeriv_inv b h4.differentiableAt (h0 hy),
      frameDeriv_eq_of_hasFDerivAt b h4, ContinuousLinearMap.comp_apply, hW.fderiv_apply _ hy]
    simp [g, h0 hy, pullForm, mul_assoc]
  have h4 : curvatureForm (pullForm Ψ A) a x = curvatureForm (gaugeTransform g 0) a x := by
    simp only [curvatureForm, frameDeriv_congr_of_eventuallyEq _ (h3 _), (h3 _).self_of_nhds]
  have h5 : Ψ x ∈ Metric.ball (Ψ x) ε := Metric.mem_ball_self hε
  have h6 : ContDiffAt ℝ ∞ g x := by
    have h := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ (h0 h5))
    rw [Ring.inverse_eq_inv'] at h
    exact h.comp x (hw h5)
  rw [h4, curvatureForm_gaugeTransform (A := 0) (fun c => differentiableAt_const 0)
    (h6.of_le ENat.LEInfty.out) (inv_ne_zero (h0 h5)), curvatureForm_zero, mul_zero, zero_mul]

end FurtherProofs.InstantonKnot
