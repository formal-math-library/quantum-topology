/-
Unit normal vectors of curves, and families of functions near a given one.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Copies of a curve moved in a normal direction

A vector field along a curve that is nowhere tangent has unit normal vectors, which depend smoothly
on the point.  A curve does not meet its copies that are moved by a small distance in a normal
direction, and the critical points of a height are nondegenerate after a small change of the height
if they were so before.

## Main results

* `GenericPushoff.contDiffAt_unitNormal`: the unit normal vectors depend smoothly on the point.
* `GenericPushoff.eventually_ne_of_normal`: the moved copies do not meet the curve.
* `GenericPushoff.eventually_nondegenerate`, `GenericPushoff.eventually_unique`: the critical points
  of a function close to a given one.
-/

open Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace GenericPushoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit vector along the part of the vector field `ν` that is normal to the curve `γ`. -/
noncomputable def unitNormal (γ ν : ℝ → E) (s : ℝ) : E :=
  ‖(ℝ ∙ deriv γ s)ᗮ.starProjection (ν s)‖⁻¹ • (ℝ ∙ deriv γ s)ᗮ.starProjection (ν s)

/-- A vector off a line has a part normal to it. -/
theorem starProjection_ne_zero {v w : E} (h : ∀ a : ℝ, w ≠ a • v) :
    (ℝ ∙ v)ᗮ.starProjection w ≠ 0 := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, sub_ne_zero]
  exact h _

/-- Its length is one. -/
theorem norm_unitNormal {γ ν : ℝ → E} {s : ℝ} (h : ∀ a : ℝ, ν s ≠ a • deriv γ s) :
    ‖unitNormal γ ν s‖ = 1 := by
  rw [unitNormal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (starProjection_ne_zero h))]

/-- It is normal to the curve. -/
theorem inner_unitNormal (γ ν : ℝ → E) (s : ℝ) : ⟪deriv γ s, unitNormal γ ν s⟫ = 0 := by
  rw [unitNormal, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (Submodule.starProjection_apply_mem _ _), mul_zero]

/-- A vector field normal to the curve only has to be normalised. -/
theorem unitNormal_of_inner_eq_zero {γ ν : ℝ → E} {s : ℝ} (h : ⟪deriv γ s, ν s⟫ = 0) :
    unitNormal γ ν s = ‖ν s‖⁻¹ • ν s := by
  rw [unitNormal, Submodule.starProjection_eq_self_iff.2
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)]

/-- It depends smoothly on the point. -/
theorem contDiffAt_unitNormal {γ ν : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) {s : ℝ}
    (h : ∀ a : ℝ, ν s ≠ a • deriv γ s) (h0 : deriv γ s ≠ 0) :
    ContDiffAt ℝ ∞ (unitNormal γ ν) s := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hm : ContDiffAt ℝ ∞ (fun s => (ℝ ∙ deriv γ s)ᗮ.starProjection (ν s)) s := by
    simp only [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    refine hν.contDiffAt.sub (ContDiffAt.smul (ContDiffAt.div (hd.contDiffAt.inner ℝ hν.contDiffAt)
      (hd.contDiffAt.norm_sq ℝ) ?_) hd.contDiffAt)
    simpa using h0
  exact ((hm.norm ℝ (starProjection_ne_zero h)).inv
    (norm_ne_zero_iff.2 (starProjection_ne_zero h))).smul hm

/-- A curve does not meet its nearby copies that are moved in a normal direction. -/
theorem eventually_ne_of_normal {γ n : ℝ → E} {s₀ : ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h0 : deriv γ s₀ ≠ 0) (hn : ∀ᶠ s in 𝓝 s₀, ⟪deriv γ s, n s⟫ = 0 ∧ n s ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, s₀, s₀), γ z.2.2 = γ z.2.1 + z.1 • n z.2.1 → z.1 = 0 := by
  have hd : Continuous (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2.continuous
  have hv : 0 < ‖deriv γ s₀‖ := norm_pos_iff.2 h0
  have h1 := (hγ.contDiffAt (x := s₀)).hasStrictDerivAt (by simp)
  have h2 := h1.isLittleO.bound (show 0 < ‖deriv γ s₀‖ / 4 by positivity)
  have t1 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.2.2, z.2.1)) (𝓝 (0, s₀, s₀)) (𝓝 (s₀, s₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have t2 : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.1) (𝓝 (0, s₀, s₀)) (𝓝 s₀) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h3 : ∀ᶠ s in 𝓝 s₀, ‖deriv γ s‖ < 2 * ‖deriv γ s₀‖ :=
    hd.norm.continuousAt.eventually_lt_const (by linarith)
  have h4 : ∀ᶠ s in 𝓝 s₀, ‖deriv γ s₀‖ ^ 2 / 2 < ⟪deriv γ s, deriv γ s₀⟫ :=
    (hd.inner continuous_const).continuousAt.eventually_const_lt (by
      change _ < ⟪deriv γ s₀, deriv γ s₀⟫
      rw [real_inner_self_eq_norm_sq]
      linarith [pow_pos hv 2])
  filter_upwards [t1.eventually h2, t2.eventually (hn.and (h3.and h4))] with z hz hz' e
  obtain ⟨⟨hin, hne⟩, h3, h4⟩ := hz'
  have e1 : ⟪deriv γ z.2.1, γ z.2.2 - γ z.2.1⟫ = 0 := by
    rw [e, add_sub_cancel_left, inner_smul_right, hin, mul_zero]
  have e2 : z.2.2 - z.2.1 = 0 := by
    by_contra ha
    have e3 := abs_real_inner_le_norm (deriv γ z.2.1)
      (γ z.2.2 - γ z.2.1 - (z.2.2 - z.2.1) • deriv γ s₀)
    rw [inner_sub_right, e1, inner_smul_right, zero_sub, abs_neg, abs_mul,
      abs_of_pos ((by positivity : (0 : ℝ) ≤ ‖deriv γ s₀‖ ^ 2 / 2).trans_lt h4)] at e3
    have e4 := mul_le_mul h3.le hz (norm_nonneg _) (by positivity)
    rw [ContinuousLinearMap.toSpanSingleton_apply, Real.norm_eq_abs (z.2.2 - z.2.1)] at e4
    have e5 := mul_lt_mul_of_pos_left h4 (abs_pos.2 ha)
    linarith
  rw [sub_eq_zero.1 e2, left_eq_add] at e
  exact (smul_eq_zero.1 e).resolve_right hne

section Height

variable {f g : ℝ → ℝ} {s₀ : ℝ}

/-- The derivative of a function of class `Cⁿ⁺¹` is of class `Cⁿ`. -/
theorem contDiffAt_deriv {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f s₀) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv f) s₀ :=
  (hf.fderiv_right h).clm_apply contDiffAt_const

/-- The derivatives of the functions `f + ε g`. -/
theorem eventually_deriv (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀) :
    ∀ᶠ s in 𝓝 s₀, ∀ ε : ℝ, deriv (fun s => f s + ε * g s) s = deriv f s + ε * deriv g s := by
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with s h1 h2 ε
  exact ((h1.differentiableAt (by simp)).hasDerivAt.add
    ((h2.differentiableAt (by simp)).hasDerivAt.const_mul ε)).deriv

/-- The second derivatives of the functions `f + ε g`. -/
theorem eventually_deriv_deriv (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀) :
    ∀ᶠ s in 𝓝 s₀, ∀ ε : ℝ, deriv (deriv fun s => f s + ε * g s) s =
      deriv (deriv f) s + ε * deriv (deriv g) s := by
  filter_upwards [(contDiffAt_deriv (m := 1) hf le_rfl).eventually (by simp),
    (contDiffAt_deriv (m := 1) hg le_rfl).eventually (by simp),
    (eventually_deriv hf hg).eventually_nhds] with s h1 h2 h ε
  have he : deriv (fun s => f s + ε * g s) =ᶠ[𝓝 s] fun s => deriv f s + ε * deriv g s :=
    h.mono fun r hr => hr ε
  rw [he.deriv_eq]
  exact ((h1.differentiableAt (by simp)).hasDerivAt.add
    ((h2.differentiableAt (by simp)).hasDerivAt.const_mul ε)).deriv

/-- A nearby function has no critical point where the given one has none. -/
theorem eventually_deriv_ne_zero (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀)
    (h : deriv f s₀ ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s₀), deriv (fun s => f s + z.1 * g s) z.2 ≠ 0 := by
  have hc : ContinuousAt (fun z : ℝ × ℝ => deriv f z.2 + z.1 * deriv g z.2) (0, s₀) := by
    have h1 := (contDiffAt_deriv (m := 1) hf le_rfl).continuousAt
    have h2 := (contDiffAt_deriv (m := 1) hg le_rfl).continuousAt
    exact (h1.comp_of_eq continuousAt_snd rfl).add
      (continuousAt_fst.mul (h2.comp_of_eq continuousAt_snd rfl))
  filter_upwards [hc.eventually_ne (by simpa using h),
    continuousAt_snd.eventually (eventually_deriv hf hg)] with z h1 h2
  rwa [h2]

/-- The critical points of a nearby function are nondegenerate if those of the given one are. -/
theorem eventually_nondegenerate (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀)
    (h : deriv f s₀ = 0 → deriv (deriv f) s₀ ≠ 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s₀), deriv (fun s => f s + z.1 * g s) z.2 = 0 →
      deriv (deriv fun s => f s + z.1 * g s) z.2 ≠ 0 := by
  by_cases h0 : deriv f s₀ = 0
  · have hcd {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f s₀) : ContinuousAt (deriv (deriv f)) s₀ :=
      (contDiffAt_deriv (m := 0) (contDiffAt_deriv (m := 1) hf le_rfl) (by simp)).continuousAt
    have hc : ContinuousAt (fun z : ℝ × ℝ => deriv (deriv f) z.2 + z.1 * deriv (deriv g) z.2)
        (0, s₀) := ((hcd hf).comp_of_eq continuousAt_snd rfl).add
          (continuousAt_fst.mul ((hcd hg).comp_of_eq continuousAt_snd rfl))
    filter_upwards [hc.eventually_ne (by simpa using h h0),
      continuousAt_snd.eventually (eventually_deriv_deriv hf hg)] with z h1 h2 _
    rwa [h2]
  · exact (eventually_deriv_ne_zero hf hg h0).mono fun z h1 h2 => (h1 h2).elim

/-- Near a nondegenerate critical point a nearby function has at most one critical point. -/
theorem eventually_unique (hf : ContDiffAt ℝ 2 f s₀) (hg : ContDiffAt ℝ 2 g s₀)
    (h : deriv (deriv f) s₀ ≠ 0) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, s₀, s₀), deriv (fun s => f s + z.1 * g s) z.2.1 = 0 →
      deriv (fun s => f s + z.1 * g s) z.2.2 = 0 → z.2.1 = z.2.2 := by
  have d1 := contDiffAt_deriv (m := 1) hf le_rfl
  have d2 := contDiffAt_deriv (m := 1) hg le_rfl
  have h1 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => deriv f z.2 + z.1 * deriv g z.2) (0, s₀) :=
    (d1.comp (0, s₀) contDiffAt_snd).add (contDiffAt_fst.mul (d2.comp (0, s₀) contDiffAt_snd))
  have h2 := h1.hasStrictFDerivAt (by simp)
  set F' := fderiv ℝ (fun z : ℝ × ℝ => deriv f z.2 + z.1 * deriv g z.2) (0, s₀)
  have h3 : F' (0, 1) = deriv (deriv f) s₀ := by
    have e0 : HasDerivAt (fun s => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) s₀ :=
      (hasDerivAt_const s₀ (0 : ℝ)).prodMk (hasDerivAt_id' s₀)
    have e1 := h2.hasFDerivAt.comp_hasDerivAt s₀ e0
    have e2 : HasDerivAt (deriv f) (F' (0, 1)) s₀ := by simpa [Function.comp_def] using e1
    exact e2.deriv.symm
  have h4 := h2.isLittleO.bound (half_pos (abs_pos.2 h))
  have h5 : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2))) (𝓝 (0, s₀, s₀))
      (𝓝 ((0, s₀), (0, s₀))) := by
    refine Continuous.tendsto' (by fun_prop) _ _ rfl
  have h6 : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.1) (𝓝 (0, s₀, s₀)) (𝓝 s₀) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h7 : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.2) (𝓝 (0, s₀, s₀)) (𝓝 s₀) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h5.eventually h4, h6.eventually (eventually_deriv hf hg),
    h7.eventually (eventually_deriv hf hg)] with z hz e1 e2 c1 c2
  rw [e1] at c1
  rw [e2] at c2
  by_contra hne
  have e3 : F' ((z.1, z.2.1) - (z.1, z.2.2)) = (z.2.1 - z.2.2) * deriv (deriv f) s₀ := by
    rw [← h3, ← smul_eq_mul, ← map_smul]
    simp
  rw [c1, c2, e3] at hz
  simp [Prod.norm_def] at hz
  nlinarith [mul_pos (abs_pos.2 h) (abs_pos.2 (sub_ne_zero.2 hne))]

end Height

end GenericPushoff
