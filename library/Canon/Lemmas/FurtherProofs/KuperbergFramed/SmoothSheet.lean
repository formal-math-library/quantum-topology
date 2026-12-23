/-
Smooth equations for the zero sets of functions which are smooth at single points.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Smooth equations of sheets

Let a subset of a half space be near each of its points the zero set of a function with nonzero
derivative which is smooth at this point, though perhaps in no neighbourhood of it. Then near each
of its points the subset has an equation which is smooth in a neighbourhood.

## Main results

* `FurtherProofs.KuperbergFramed.fderiv_mul_fderiv_comm`: equations of one set have proportional
  derivatives.
* `FurtherProofs.KuperbergFramed.exists_smooth_equation`: the smooth equation.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.KuperbergFramed

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f f' : E → ℝ}
  {x : E}

/-- Two functions with one zero set near a point have proportional derivatives there. -/
theorem fderiv_mul_fderiv_comm (hf : ContDiffAt ℝ 1 f x) (hf' : ContDiffAt ℝ 1 f' x)
    (h0 : f x = 0) (h : ∀ᶠ y in 𝓝 x, f y = 0 → f' y = 0) (u v : E) :
    fderiv ℝ f x u * fderiv ℝ f' x v = fderiv ℝ f x v * fderiv ℝ f' x u := by
  have hx : f' x = 0 := h.self_of_nhds h0
  have hext : IsLocalExtrOn f' {y | f y = f x} x := .inl <| by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with y hy h1
    rw [hx, h1 (hy.trans h0)]
  obtain ⟨a, b, hab, h1⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt one_ne_zero) (hf'.hasStrictFDerivAt one_ne_zero)
  have h2 : ∀ w, a * fderiv ℝ f x w + b * fderiv ℝ f' x w = 0 := fun w => by
    simpa using DFunLike.congr_fun h1 w
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hab (by simp [ha, hb])
    have h3 : ∀ w, fderiv ℝ f' x w = 0 := fun w => by simpa [ha, hb] using h2 w
    rw [h3, h3]
    ring
  · refine mul_left_cancel₀ ha ?_
    linear_combination fderiv ℝ f' x v * h2 u - fderiv ℝ f' x u * h2 v

/-- The derivatives are also proportional at limits of such points. -/
theorem fderiv_mul_fderiv_comm_of_frequently (hf : ContDiffAt ℝ 1 f x) (hf' : ContDiffAt ℝ 1 f' x)
    (h : ∃ᶠ y in 𝓝 x, f y = 0 ∧ ∀ᶠ w in 𝓝 y, f w = 0 → f' w = 0) (u v : E) :
    fderiv ℝ f x u * fderiv ℝ f' x v = fderiv ℝ f x v * fderiv ℝ f' x u := by
  have hc : ∀ {k : E → ℝ}, ContDiffAt ℝ 1 k x → ∀ w, ContinuousAt (fun y => fderiv ℝ k y w) x :=
    fun hk w => (hk.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have h1 : ContinuousAt (fun y => fderiv ℝ f y u * fderiv ℝ f' y v -
      fderiv ℝ f y v * fderiv ℝ f' y u) x :=
    ((hc hf u).mul (hc hf' v)).sub ((hc hf v).mul (hc hf' u))
  refine sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto ?_ h1)
  refine (h.and_eventually ((hf.eventually (by simp)).and (hf'.eventually (by simp)))).mono ?_
  rintro y ⟨⟨h2, h3⟩, h4, h5⟩
  exact sub_eq_zero.2 (fderiv_mul_fderiv_comm h4 h5 h2 h3 u v)

end Derivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The distance to the zero set of a function in a direction in which it has a derivative. -/
theorem exists_implicit_line {f : E → ℝ} {n : ℕ∞ω} (hn : n ≠ 0) {x v : E} {s : ℝ}
    (hf : ContDiffAt ℝ n f (x + s • v)) (hfv : fderiv ℝ f (x + s • v) v ≠ 0)
    (h0 : f (x + s • v) = 0) :
    ∃ τ : E → ℝ, ContDiffAt ℝ n τ x ∧ τ x = s ∧
      ∀ᶠ p : E × ℝ in 𝓝 (x, s), f (p.1 + p.2 • v) = 0 ↔ τ p.1 = p.2 := by
  set Φ : E × ℝ → ℝ := fun p => f (p.1 + p.2 • v) with hΦ
  have hlin : ContDiffAt ℝ n (fun p : E × ℝ => p.1 + p.2 • v) (x, s) :=
    contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)
  have hΦn : ContDiffAt ℝ n Φ (x, s) := ContDiffAt.comp (x, s) hf hlin
  have hd : HasFDerivAt Φ ((fderiv ℝ f (x + s • v)).comp
      (ContinuousLinearMap.fst ℝ E ℝ + (ContinuousLinearMap.snd ℝ E ℝ).smulRight v)) (x, s) :=
    HasFDerivAt.comp (x, s) (hf.differentiableAt hn).hasFDerivAt
      (hasFDerivAt_fst.add (hasFDerivAt_snd.smul_const v))
  have hinv : (fderiv ℝ Φ (x, s) ∘L .inr ℝ E ℝ).IsInvertible :=
    ParametricMorse.isInvertible_of_apply_one_ne_zero (by simpa [hd.fderiv] using hfv)
  refine ⟨hΦn.implicitFunction hn hinv, hΦn.contDiffAt_implicitFunction hn hinv,
    hΦn.implicitFunction_apply_self hn hinv, ?_⟩
  simpa only [hΦ, h0] using hΦn.eventually_apply_eq_iff_implicitFunction hn hinv

/-- **A smooth equation** of a subset of a half space which has near each of its points an equation
that is smooth at this point. -/
theorem exists_smooth_equation (ℓ : E →L[ℝ] ℝ) {e : E} (he : ℓ e = 1) {a : ℝ} {Z : Set E}
    {x v : E} (hv : ℓ v = 0) (hx : a ≤ ℓ x) (hxZ : x ∈ Z) {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hfv : fderiv ℝ f x v ≠ 0) (hfZ : ∀ᶠ y in 𝓝 x, a ≤ ℓ y → (y ∈ Z ↔ f y = 0))
    (hloc : ∀ᶠ q in 𝓝 x, q ∈ Z → a ≤ ℓ q → ∃ f' : E → ℝ, ContDiffAt ℝ ∞ f' q ∧
      fderiv ℝ f' q v ≠ 0 ∧ ∀ᶠ y in 𝓝 q, a ≤ ℓ y → (y ∈ Z ↔ f' y = 0)) :
    ∃ (g : E → ℝ) (O : Set E), IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ g O ∧ fderiv ℝ g x v ≠ 0 ∧
      ∀ y ∈ O, a ≤ ℓ y → (y ∈ Z ↔ g y = 0) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hfx : f x = 0 := (hfZ.self_of_nhds hx).1 hxZ
  have hx0 : x + (0 : ℝ) • v = x := by simp
  obtain ⟨τ, hτ, hτx, hiff⟩ := exists_implicit_line (s := 0) hn (hx0.symm ▸ hf)
    (by rwa [hx0]) (by rwa [hx0])
  have hℓ : ∀ (y : E) (t : ℝ), ℓ (y + t • v) = ℓ y := fun y t => by simp [hv]
  -- near the point the function is smooth within the half space
  have hgraph : Tendsto (fun y => (y, τ y)) (𝓝 x) (𝓝 (x, 0)) := by
    have := (continuousAt_id (x := x)).prodMk hτ.continuousAt
    simpa [ContinuousAt, hτx] using this
  have hline : Tendsto (fun y => y + τ y • v) (𝓝 x) (𝓝 x) := by
    have h1 : ContinuousAt (fun y => y + τ y • v) x :=
      continuousAt_id.add (hτ.continuousAt.smul continuousAt_const)
    simpa [hτx] using h1.tendsto
  have hsmooth : ∀ᶠ y in 𝓝 x, a ≤ ℓ y → ContDiffWithinAt ℝ ∞ τ {y | a ≤ ℓ y} y := by
    filter_upwards [hgraph.eventually hiff.eventually_nhds, hline.eventually hfZ.eventually_nhds,
      hline.eventually hloc] with y h1 h2 h3 hy
    have hq : a ≤ ℓ (y + τ y • v) := by rwa [hℓ]
    have hqZ : y + τ y • v ∈ Z := (h2.self_of_nhds hq).2 (h1.self_of_nhds.2 rfl)
    obtain ⟨f', hf', hf'v, hf'Z⟩ := h3 hqZ hq
    obtain ⟨τ', hτ', hτ'y, hiff'⟩ := exists_implicit_line hn hf' hf'v
      ((hf'Z.self_of_nhds hq).1 hqZ)
    have hgraph' : Tendsto (fun y => (y, τ' y)) (𝓝 y) (𝓝 (y, τ y)) := by
      have := (continuousAt_id (x := y)).prodMk hτ'.continuousAt
      simpa [ContinuousAt, hτ'y] using this
    have hline' : Tendsto (fun y => y + τ' y • v) (𝓝 y) (𝓝 (y + τ y • v)) := by
      have h4 : ContinuousAt (fun y => y + τ' y • v) y :=
        continuousAt_id.add (hτ'.continuousAt.smul continuousAt_const)
      simpa [hτ'y] using h4.tendsto
    refine hτ'.contDiffWithinAt.congr_of_eventuallyEq ?_ hτ'y.symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hgraph'.eventually h1),
      nhdsWithin_le_nhds (hgraph'.eventually hiff'), nhdsWithin_le_nhds (hline'.eventually h2),
      nhdsWithin_le_nhds (hline'.eventually hf'Z)] with z hz h4 h5 h6 h7
    have hz' : a ≤ ℓ (z + τ' z • v) := by rwa [hℓ]
    exact h4.1 ((h6 hz').1 ((h7 hz').2 (h5.2 rfl)))
  -- so it is the restriction of a smooth function
  obtain ⟨g, O, hO, hxO, hg, hgτ⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ he
    (f := τ) (U := {y | a ≤ ℓ y → ContDiffWithinAt ℝ ∞ τ {y | a ≤ ℓ y} y})
    (fun y hy => (hy.1 hy.2).mono inter_subset_right) hsmooth
  have hzero : ∀ᶠ y in 𝓝 x, a ≤ ℓ y → (y ∈ Z ↔ τ y = 0) := by
    have h1 : Tendsto (fun y : E => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h1.eventually hiff, hfZ] with y h2 h3 hy
    rw [h3 hy, ← h2]
    simp
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hzero
  refine ⟨g, O ∩ U, hO.inter hUo, ⟨hxO, hxU⟩, hg.mono inter_subset_left, ?_, fun y hy hya => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g x v) 0 := by
      have h2 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        rw [hx0]
        exact ((hg.contDiffAt (hO.mem_nhds hxO)).differentiableAt hn).hasFDerivAt
      have h3 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h2.comp_hasDerivAt (0 : ℝ) h3
    have h2 : (fun s : ℝ => g (x + s • v)) =ᶠ[𝓝 0] fun s => -s := by
      have h3 : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
        have : Continuous fun s : ℝ => x + s • v := by fun_prop
        simpa using this.tendsto 0
      have h4 : Tendsto (fun s : ℝ => (x + s • v, -s)) (𝓝 0) (𝓝 (x, 0)) := by
        have : Continuous fun s : ℝ => (x + s • v, -s) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h3.eventually (hO.mem_nhds hxO), h4.eventually hiff] with s h5 h6
      rw [hgτ _ h5 (by rwa [hℓ])]
      exact h6.1 (by simpa using hfx)
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_neg (0 : ℝ))
    rw [h3]
    norm_num
  · rw [hU y hy.2 hya, hgτ y hy.1 hya]

end FurtherProofs.KuperbergFramed
