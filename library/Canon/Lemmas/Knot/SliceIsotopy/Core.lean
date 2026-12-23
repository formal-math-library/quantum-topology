/-
The slice genus is an isotopy invariant.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radial extensions of families of maps of the sphere

* `Knot.radialTime`: a smooth function of the radius that vanishes for radii at most `1/4` and
  equals one for radii at least `1/2`.
* `Knot.radialExtension`: the radial extension of a family `ψ s` of self-maps of the unit sphere: a
  point `x` of norm `r` goes to `r • ψ (radialTime r) (x / r)`.
* `Knot.contDiff_radialExtension`: the radial extension of a smooth family of self-maps of the
  sphere that starts at the identity is smooth.
* `Knot.injective_fderiv_radialExtension`: the derivative of the radial extension of a smooth family
  of diffeomorphisms of the sphere is injective at every point other than the origin.
* `Knot.exists_equiv_hasFDerivAt_radialExtension`: the radial extension of a smooth family of
  diffeomorphisms of the sphere that starts at the identity has an invertible derivative at every
  point.
* `Knot.contDiff_radialExtension_symm`: the radial extension of the inverses of a smooth family of
  diffeomorphisms of the sphere that starts at the identity is smooth.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Metric Module Manifold.SphereCone

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The radial extension of a family of maps of the sphere -/

/-- A smooth function of the radius that vanishes for radii at most `1/4` and equals one for radii
at least `1/2`. -/
def radialTime (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 1)

/-- The time function vanishes for radii at most `1/4`. -/
theorem radialTime_of_le {r : ℝ} (h : r ≤ 1 / 4) : radialTime r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The time function equals one for radii at least `1/2`. -/
theorem radialTime_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : radialTime r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The time function is smooth. -/
theorem contDiff_radialTime : ContDiff ℝ ∞ radialTime :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

/-- The radial extension of a family `ψ s` of self-maps of the unit sphere: a point `x` of norm
`r` goes to `r • ψ (radialTime r) (x / r)`. -/
def radialExtension (v : sphere (0 : E) 1) (ψ : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : E) : E :=
  ‖x‖ • (ψ (radialTime ‖x‖) (radial v x) : E)

variable (v : sphere (0 : E) 1) (ψ ψ' : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1)

/-- A radial extension preserves the norm. -/
theorem norm_radialExtension (x : E) : ‖radialExtension v ψ x‖ = ‖x‖ := by
  rw [radialExtension, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- A radial extension sends nonzero points to nonzero points. -/
theorem radialExtension_ne_zero {x : E} (hx : x ≠ 0) : radialExtension v ψ x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_radialExtension]
  exact norm_ne_zero_iff.2 hx

/-- The direction of the image of a nonzero point `x` under a radial extension is the image of
the direction of `x` under the stage of the family that belongs to the norm of `x`. -/
theorem radial_radialExtension {x : E} (hx : x ≠ 0) :
    radial v (radialExtension v ψ x) = ψ (radialTime ‖x‖) (radial v x) :=
  radial_smul v (norm_pos_iff.2 hx) _

/-- The radial extension of a family that starts at the identity fixes the points of norm at
most `1/4`. -/
theorem radialExtension_of_norm_le (h0 : ∀ y, ψ 0 y = y) {x : E} (hx : ‖x‖ ≤ 1 / 4) :
    radialExtension v ψ x = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [radialExtension]
  · rw [radialExtension, radialTime_of_le hx, h0, norm_smul_radial v hx0]

/-- The radial extension of a family of left inverses is a left inverse of the radial
extension. -/
theorem radialExtension_leftInverse (hinv : ∀ s y, ψ' s (ψ s y) = y) (x : E) :
    radialExtension v ψ' (radialExtension v ψ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [radialExtension]
  · rw [radialExtension, norm_radialExtension, radial_radialExtension v ψ hx0, hinv,
      norm_smul_radial v hx0]

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- The radial extension of a smooth family of self-maps of the sphere is smooth off the
origin. -/
theorem contDiffOn_radialExtension
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × sphere (0 : E) 1 => ψ p.1 p.2) :
    ContDiffOn ℝ ∞ (radialExtension v ψ) {x | x ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : E => ‖x‖) {x | x ≠ 0} :=
    fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : E => radialTime ‖x‖) {x | x ≠ 0} :=
    (contDiff_radialTime.comp_contDiffOn h1).contMDiffOn
  have h3 : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun x : E => (radialTime ‖x‖, radial v x)) {x | x ≠ 0} :=
    h2.prodMk (contMDiffOn_radial v)
  have h4 : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞ (fun x : E => ψ (radialTime ‖x‖) (radial v x))
      {x | x ≠ 0} := hψ.comp_contMDiffOn h3
  have h5 : ContDiffOn ℝ ∞ (fun x : E => (ψ (radialTime ‖x‖) (radial v x) : E)) {x | x ≠ 0} :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn h4)
  exact h1.smul h5

/-- The radial extension of a smooth family of self-maps of the sphere that starts at the
identity is smooth. -/
theorem contDiff_radialExtension
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × sphere (0 : E) 1 => ψ p.1 p.2)
    (h0 : ∀ y, ψ 0 y = y) : ContDiff ℝ ∞ (radialExtension v ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ (1 / 4) with hx | hx
  · have hev : radialExtension v ψ =ᶠ[𝓝 x] id := by
      have hopen : IsOpen {y : E | ‖y‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact radialExtension_of_norm_le v ψ h0 (le_of_lt hy)
    exact contDiffAt_id.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    exact (contDiffOn_radialExtension v ψ hψ x hx0).contDiffAt (isOpen_ne.mem_nhds hx0)

/-- The derivative of the radial extension of a smooth family of diffeomorphisms of the sphere is
injective at every point other than the origin. -/
theorem injective_fderiv_radialExtension
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × sphere (0 : E) 1 => ψ p.1 p.2)
    (hψ' : ∀ s, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ' s)) (hinv : ∀ s y, ψ' s (ψ s y) = y)
    {x₀ : E} (hx₀ : x₀ ≠ 0) : Function.Injective (fderiv ℝ (radialExtension v ψ) x₀) := by
  set Φ := radialExtension v ψ with hΦ
  set s₀ := radialTime ‖x₀‖ with hs₀
  -- the radial extension `P` of the inverse of the stage `s₀`
  set P := radialExtension v (fun _ => ψ' s₀) with hP
  have hPsmooth : ContDiffOn ℝ ∞ P {x | x ≠ 0} :=
    contDiffOn_radialExtension v _ ((hψ' s₀).comp contMDiff_snd)
  have hΦd : DifferentiableAt ℝ Φ x₀ :=
    ((contDiffOn_radialExtension v ψ hψ x₀ hx₀).contDiffAt
      (isOpen_ne.mem_nhds hx₀)).differentiableAt (by simp)
  have hΦx₀ : Φ x₀ ≠ 0 := radialExtension_ne_zero v ψ hx₀
  have hPd : DifferentiableAt ℝ P (Φ x₀) :=
    ((hPsmooth _ hΦx₀).contDiffAt (isOpen_ne.mem_nhds hΦx₀)).differentiableAt (by simp)
  set A := fderiv ℝ Φ x₀ with hA
  set B := fderiv ℝ P (Φ x₀) with hB
  have hQ : HasFDerivAt (P ∘ Φ) (B.comp A) x₀ := hPd.hasFDerivAt.comp x₀ hΦd.hasFDerivAt
  -- the composition `P ∘ Φ` preserves the norm
  have hQnorm : ∀ x, ‖(P ∘ Φ) x‖ = ‖x‖ := fun x => by
    simp only [Function.comp_apply, hP, hΦ, norm_radialExtension]
  -- and fixes the points of the sphere through `x₀`
  have hQfix : ∀ x, ‖x‖ = ‖x₀‖ → (P ∘ Φ) x = x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rw [← norm_ne_zero_iff, hx]
      exact norm_ne_zero_iff.2 hx₀
    show radialExtension v (fun _ => ψ' s₀) (radialExtension v ψ x) = x
    rw [radialExtension, norm_radialExtension, radial_radialExtension v ψ hx0, hx, ← hs₀, hinv,
      ← hx, norm_smul_radial v hx0]
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hBA : (B.comp A) w = 0 := by
    rw [ContinuousLinearMap.comp_apply, hw, map_zero]
  -- `w` is orthogonal to `x₀`
  have horth : ⟪x₀, w⟫_ℝ = 0 := by
    have h1 : HasFDerivAt (fun x => ‖(P ∘ Φ) x‖ ^ 2)
        (2 • (innerSL ℝ ((P ∘ Φ) x₀)).comp (B.comp A)) x₀ := hQ.norm_sq
    have h2 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x₀) x₀ :=
      (hasStrictFDerivAt_norm_sq x₀).hasFDerivAt
    have h3 : (fun x => ‖(P ∘ Φ) x‖ ^ 2) = fun x : E => ‖x‖ ^ 2 :=
      funext fun x => by rw [hQnorm]
    rw [h3] at h1
    have h4 := congrArg (fun L : E →L[ℝ] ℝ => L w) (h1.unique h2)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hBA, map_zero,
      smul_zero, innerSL_apply_apply] at h4
    rw [two_nsmul] at h4
    exact self_eq_neg.1 (add_eq_zero_iff_eq_neg.1 h4.symm)
  by_contra hw0
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hxn : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx₀
  -- the great circle through `x₀` in the direction of `w`
  set u : E := (‖x₀‖ / ‖w‖) • w with hu
  have hun : ‖u‖ = ‖x₀‖ := by
    rw [hu, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hwn]
  have hxu : ⟪x₀, u⟫_ℝ = 0 := by rw [hu, inner_smul_right, horth, mul_zero]
  set c : ℝ → E := fun t => Real.cos t • x₀ + Real.sin t • u with hc
  have hcd : HasDerivAt c u 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.cos t • x₀) (-Real.sin 0 • x₀) 0 :=
      (Real.hasDerivAt_cos 0).smul_const x₀
    have h2 : HasDerivAt (fun t : ℝ => Real.sin t • u) (Real.cos 0 • u) 0 :=
      (Real.hasDerivAt_sin 0).smul_const u
    simpa using h1.fun_add h2
  have hcn : ∀ t, ‖c t‖ = ‖x₀‖ := by
    intro t
    have h1 : ‖c t‖ ^ 2 = ‖x₀‖ ^ 2 := by
      rw [hc, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hxu, hun,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      have := Real.sin_sq_add_cos_sq t
      simp only [mul_zero, RCLike.conj_to_real]
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hQc : HasDerivAt ((P ∘ Φ) ∘ c) ((B.comp A) u) 0 := by
    have h1 : HasFDerivAt (P ∘ Φ) (B.comp A) (c 0) := by
      have h2 : c 0 = x₀ := by simp [hc]
      rw [h2]
      exact hQ
    exact h1.comp_hasDerivAt 0 hcd
  have hQc' : (P ∘ Φ) ∘ c = c := funext fun t => hQfix _ (hcn t)
  rw [hQc'] at hQc
  have h6 : (B.comp A) u = u := hQc.unique hcd
  have hu0 : u = 0 := by rw [← h6, hu, map_smul, hBA, smul_zero]
  rw [hu0, norm_zero] at hun
  exact hxn hun.symm

/-- The radial extension of a smooth family of diffeomorphisms of the sphere that starts at the
identity has an invertible derivative at every point. -/
theorem exists_equiv_hasFDerivAt_radialExtension
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × sphere (0 : E) 1 => ψ p.1 p.2)
    (h0 : ∀ y, ψ 0 y = y) (hψ' : ∀ s, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ' s))
    (hinv : ∀ s y, ψ' s (ψ s y) = y) (x : E) :
    ∃ f' : E ≃L[ℝ] E, HasFDerivAt (radialExtension v ψ) (f' : E →L[ℝ] E) x := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rcases lt_or_ge ‖x‖ (1 / 4) with hx | hx
  · refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    have hev : radialExtension v ψ =ᶠ[𝓝 x] id := by
      have hopen : IsOpen {y : E | ‖y‖ < 1 / 4} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact radialExtension_of_norm_le v ψ h0 (le_of_lt hy)
    exact (hasFDerivAt_id x).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    have hd : DifferentiableAt ℝ (radialExtension v ψ) x :=
      ((contDiffOn_radialExtension v ψ hψ x hx0).contDiffAt
        (isOpen_ne.mem_nhds hx0)).differentiableAt (by simp)
    have hinj := injective_fderiv_radialExtension v ψ ψ' hψ hψ' hinv hx0
    refine ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (radialExtension v ψ) x : E →ₗ[ℝ] E)
      hinj).toContinuousLinearEquiv, ?_⟩
    have hcoe : (((LinearEquiv.ofInjectiveEndo (fderiv ℝ (radialExtension v ψ) x : E →ₗ[ℝ] E)
        hinj).toContinuousLinearEquiv : E ≃L[ℝ] E) : E →L[ℝ] E) =
        fderiv ℝ (radialExtension v ψ) x := by
      ext w
      rfl
    rw [hcoe]
    exact hd.hasFDerivAt

/-- The radial extension of the inverses of a smooth family of diffeomorphisms of the sphere
that starts at the identity is smooth. -/
theorem contDiff_radialExtension_symm
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × sphere (0 : E) 1 => ψ p.1 p.2)
    (h0 : ∀ y, ψ 0 y = y) (hψ' : ∀ s, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ' s))
    (hinv : ∀ s y, ψ' s (ψ s y) = y) (hinv' : ∀ s y, ψ s (ψ' s y) = y) :
    ContDiff ℝ ∞ (radialExtension v ψ') := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbij : Function.Bijective (radialExtension v ψ) :=
    ⟨Function.LeftInverse.injective (g := radialExtension v ψ')
        (radialExtension_leftInverse v ψ ψ' hinv),
      Function.RightInverse.surjective (g := radialExtension v ψ')
        (radialExtension_leftInverse v ψ' ψ hinv')⟩
  have h := PlaneIsotopy.contDiff_symm_of_bijective (contDiff_radialExtension v ψ hψ h0) hbij
    (exists_equiv_hasFDerivAt_radialExtension v ψ ψ' hψ h0 hψ' hinv)
  have heq : ⇑(Equiv.ofBijective (radialExtension v ψ) hbij).symm = radialExtension v ψ' := by
    funext y
    apply hbij.1
    exact (Equiv.ofBijective_apply_symm_apply _ hbij y).trans
      (radialExtension_leftInverse v ψ' ψ hinv' y).symm
  rwa [heq] at h

end Knot
