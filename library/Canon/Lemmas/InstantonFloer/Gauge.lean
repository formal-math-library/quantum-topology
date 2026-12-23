/-
Gauge transformations of connections over the 3-sphere of unit quaternions: lemmas.
-/
import Canon.InstantonFloer.Frame
import Canon.Lemmas.InstantonFloer.Holonomy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauge transformations: lemmas

The left-invariant frame of the unit quaternions satisfies `[e_{a+1}, e_{a+2}] = 2 e_a` on
functions of class `C²`.  From this, the curvature of the transform
`A^g = g⁻¹ A g + g⁻¹ dg` of a connection is `g⁻¹ F_A g`, and the holonomy of `A^g` around a closed
curve `c` on the sphere is `g(c 0)⁻¹ h g(c 0)`, where `h` is the holonomy of `A`.
-/

open scoped Quaternion Topology

namespace SingularInstanton

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative along `e_a` at `x` depends only on the germ of the function at `x`. -/
theorem frameDeriv_congr_of_eventuallyEq (a : Fin 3) {f f' : ℍ[ℝ] → F} {x : ℍ[ℝ]}
    (h : f =ᶠ[𝓝 x] f') : frameDeriv a f x = frameDeriv a f' x := by
  have hc : Filter.Tendsto (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
      (𝓝 0) (𝓝 x) := by
    have h1 := (hasDerivAt_frameCurve x (imUnit a)).continuousAt
    have h2 : x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit a) = x := frameCurve_zero x _
    rw [ContinuousAt, h2] at h1
    exact h1
  exact Filter.EventuallyEq.deriv_eq (hc.eventually h)

/-- Near a point where `f` is of class `C²`, the derivative of `f` along `e_b` is
`y ↦ Df(y)(y u_b)`. -/
theorem frameDeriv_eventuallyEq (b : Fin 3) {f : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x) :
    frameDeriv b f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (y * imUnit b) := by
  filter_upwards [hf.eventually (by simp)] with y hy
  exact frameDeriv_eq_of_hasFDerivAt b (hy.differentiableAt (by norm_num)).hasFDerivAt

/-- The derivative at `x` of `y ↦ Df(y)(y u)` for a function `f` of class `C²`. -/
theorem hasFDerivAt_fderiv_apply_mul {f : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x)
    (u : ℍ[ℝ]) :
    HasFDerivAt (fun y => fderiv ℝ f y (y * u))
      ((fderiv ℝ f x).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip u) +
        (fderiv ℝ (fderiv ℝ f) x).flip (x * u)) x := by
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℍ[ℝ] => y * u) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip u) x :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip u).hasFDerivAt
  exact h1.clm_apply h2

/-- The second derivatives of a function of class `C²` along the frame. -/
theorem frameDeriv_frameDeriv {f : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x)
    (b c : Fin 3) :
    frameDeriv c (frameDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (x * imUnit c) (x * imUnit b) +
        fderiv ℝ f x (x * imUnit c * imUnit b) := by
  rw [frameDeriv_congr_of_eventuallyEq c (frameDeriv_eventuallyEq b hf),
    frameDeriv_eq_of_hasFDerivAt c (hasFDerivAt_fderiv_apply_mul hf (imUnit b))]
  simp [add_comm]

/-- The frame satisfies `[e_{a+1}, e_{a+2}] = 2 e_a` on functions of class `C²`. -/
theorem frameDeriv_comm {f : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x) (a : Fin 3) :
    frameDeriv (a + 1) (frameDeriv (a + 2) f) x - frameDeriv (a + 2) (frameDeriv (a + 1) f) x =
      (2 : ℝ) • frameDeriv a f x := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  rw [frameDeriv_frameDeriv hf, frameDeriv_frameDeriv hf, hs (x * imUnit (a + 1)),
    frameDeriv_eq_of_hasFDerivAt a (hf.differentiableAt (by norm_num)).hasFDerivAt,
    add_sub_add_left_eq_sub, ← map_sub, ← map_smul, mul_assoc, mul_assoc, ← mul_sub,
    imUnit_mul_succ, imUnit_mul_pred, sub_neg_eq_add, ← two_smul ℝ (imUnit a), mul_smul_comm]

/-- The derivative of the inverse of a function along `e_a`. -/
theorem frameDeriv_inv (a : Fin 3) {g : ℍ[ℝ] → ℍ[ℝ]} {x : ℍ[ℝ]} (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) :
    frameDeriv a (fun y => (g y)⁻¹) x = -((g x)⁻¹ * frameDeriv a g x * (g x)⁻¹) := by
  have h : HasFDerivAt (fun y => (g y)⁻¹)
      ((-((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]) (g x)⁻¹) (g x)⁻¹).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x hg.hasFDerivAt
  rw [frameDeriv_eq_of_hasFDerivAt a h, frameDeriv_eq_of_hasFDerivAt a hg.hasFDerivAt]
  simp

/-- The derivative of a sum along `e_a`. -/
theorem frameDeriv_add (a : Fin 3) {f h : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    frameDeriv a (fun y => f y + h y) x = frameDeriv a f x + frameDeriv a h x := by
  have h1 : HasFDerivAt (fun y => f y + h y) (fderiv ℝ f x + fderiv ℝ h x) x :=
    hf.hasFDerivAt.add hh.hasFDerivAt
  rw [frameDeriv_eq_of_hasFDerivAt a h1, frameDeriv_eq_of_hasFDerivAt a hf.hasFDerivAt,
    frameDeriv_eq_of_hasFDerivAt a hh.hasFDerivAt, add_apply]

/-- The derivative along `e_b` of a component of the transform `A^g = g⁻¹ A g + g⁻¹ dg`. -/
theorem frameDeriv_gaugeTransform {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {x : ℍ[ℝ]}
    (hA : ∀ c, DifferentiableAt ℝ (A c) x) (hg : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0)
    (b c : Fin 3) :
    frameDeriv b (gaugeTransform g A c) x =
      -((g x)⁻¹ * frameDeriv b g x * (g x)⁻¹) * A c x * g x +
        (g x)⁻¹ * frameDeriv b (A c) x * g x + (g x)⁻¹ * A c x * frameDeriv b g x -
        (g x)⁻¹ * frameDeriv b g x * (g x)⁻¹ * frameDeriv c g x +
        (g x)⁻¹ * frameDeriv b (frameDeriv c g) x := by
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hinv : DifferentiableAt ℝ (fun y => (g y)⁻¹) x :=
    (differentiableAt_inv (𝕜 := ℝ) hx).comp x hgd
  have hP : DifferentiableAt ℝ (fun y => fderiv ℝ g y (y * imUnit c)) x :=
    (hasFDerivAt_fderiv_apply_mul hg (imUnit c)).differentiableAt
  have he : gaugeTransform g A c =ᶠ[𝓝 x]
      fun y => (g y)⁻¹ * A c y * g y + (g y)⁻¹ * fderiv ℝ g y (y * imUnit c) := by
    filter_upwards [frameDeriv_eventuallyEq c hg] with y hy
    rw [gaugeTransform, hy]
  have hq : frameDeriv b (fun y => fderiv ℝ g y (y * imUnit c)) x =
      frameDeriv b (frameDeriv c g) x :=
    (frameDeriv_congr_of_eventuallyEq b (frameDeriv_eventuallyEq c hg)).symm
  have hp : fderiv ℝ g x (x * imUnit c) = frameDeriv c g x :=
    (frameDeriv_eq_of_hasFDerivAt c hgd.hasFDerivAt).symm
  have h1 : DifferentiableAt ℝ (fun y => (g y)⁻¹ * A c y) x := hinv.mul (hA c)
  have h2 : DifferentiableAt ℝ (fun y => (g y)⁻¹ * A c y * g y) x := h1.mul hgd
  have h3 : DifferentiableAt ℝ (fun y => (g y)⁻¹ * fderiv ℝ g y (y * imUnit c)) x :=
    hinv.mul hP
  have e1 : frameDeriv b (fun y => (g y)⁻¹ * A c y * g y + (g y)⁻¹ * fderiv ℝ g y (y * imUnit c))
      x = frameDeriv b (fun y => (g y)⁻¹ * A c y * g y) x +
        frameDeriv b (fun y => (g y)⁻¹ * fderiv ℝ g y (y * imUnit c)) x :=
    frameDeriv_add b h2 h3
  have e2 : frameDeriv b (fun y => (g y)⁻¹ * A c y * g y) x =
      frameDeriv b (fun y => (g y)⁻¹ * A c y) x * g x + (g x)⁻¹ * A c x * frameDeriv b g x :=
    frameDeriv_mul b h1 hgd
  have e3 : frameDeriv b (fun y => (g y)⁻¹ * A c y) x =
      frameDeriv b (fun y => (g y)⁻¹) x * A c x + (g x)⁻¹ * frameDeriv b (A c) x :=
    frameDeriv_mul b hinv (hA c)
  have e4 : frameDeriv b (fun y => (g y)⁻¹ * fderiv ℝ g y (y * imUnit c)) x =
      frameDeriv b (fun y => (g y)⁻¹) x * fderiv ℝ g x (x * imUnit c) +
        (g x)⁻¹ * frameDeriv b (fun y => fderiv ℝ g y (y * imUnit c)) x :=
    frameDeriv_mul b hinv hP
  rw [frameDeriv_congr_of_eventuallyEq b he, e1, e2, e3, e4, frameDeriv_inv b hgd hx, hq, hp]
  noncomm_ring

/-- The curvature of the transform `A^g = g⁻¹ A g + g⁻¹ dg` of a connection by a function `g` of
class `C²` without zeros is `g⁻¹ F_A g`. -/
theorem curvatureForm_gaugeTransform {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {x : ℍ[ℝ]}
    (hA : ∀ c, DifferentiableAt ℝ (A c) x) (hg : ContDiffAt ℝ 2 g x) (hx : g x ≠ 0) (a : Fin 3) :
    curvatureForm (gaugeTransform g A) a x = (g x)⁻¹ * curvatureForm A a x * g x := by
  have hG : ∀ X : ℍ[ℝ], g x * ((g x)⁻¹ * X) = X := fun X => by
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hq : frameDeriv (a + 1) (frameDeriv (a + 2) g) x =
      frameDeriv (a + 2) (frameDeriv (a + 1) g) x + (frameDeriv a g x + frameDeriv a g x) := by
    rw [← two_smul ℝ (frameDeriv a g x), ← frameDeriv_comm hg a]
    abel
  rw [curvatureForm, curvatureForm, frameDeriv_gaugeTransform hA hg hx,
    frameDeriv_gaugeTransform hA hg hx, hq, Ring.lie_def, Ring.lie_def, two_smul, two_smul]
  simp only [gaugeTransform, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hG, neg_mul]
  abel

/-- A quaternion with real part zero is the combination of the imaginary units with its three
imaginary components as coefficients. -/
theorem eq_smul_imUnit_of_re_eq_zero {w : ℍ[ℝ]} (h : w.re = 0) :
    w = w.imI • imUnit 0 + w.imJ • imUnit 1 + w.imK • imUnit 2 := by
  ext
  · show w.re = w.imI * 0 + w.imJ * 0 + w.imK * 0
    rw [h]
    ring
  · show w.imI = w.imI * 1 + w.imJ * 0 + w.imK * 0
    ring
  · show w.imJ = w.imI * 0 + w.imJ * 1 + w.imK * 0
    ring
  · show w.imK = w.imI * 0 + w.imJ * 0 + w.imK * 1
    ring

/-! ### Holonomy -/

/-- For a curve on the unit sphere, `c(τ)* c'(τ)` has real part zero: the velocity is tangent to
the sphere. -/
theorem re_star_mul_deriv {c : ℝ → ℍ[ℝ]} (hc : ∀ τ, ‖c τ‖ = 1) {τ : ℝ} {c' : ℍ[ℝ]}
    (h : HasDerivAt c c' τ) : (star (c τ) * c').re = 0 := by
  have h1 : HasDerivAt (fun s => (star (c s) * c s).re) (star c' * c τ + star (c τ) * c').re τ :=
    hasDerivAt_re ((hasDerivAt_star h).mul h)
  have h2 : (fun s => (star (c s) * c s).re) = fun _ => (1 : ℝ) := by
    funext s
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hc s]
    simp
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const τ (1 : ℝ))
  have h4 : (star c' * c τ).re = (star (c τ) * c').re := by
    rw [← Quaternion.re_star, star_mul, star_star]
  rw [Quaternion.re_add, h4] at h3
  linarith

/-- The chain rule along a curve on the unit sphere, in the left-invariant frame: the velocity
is `c(τ) w` for the imaginary quaternion `w = c(τ)* c'(τ)`, and the derivative of `g ∘ c` is
`∑ₐ wₐ e_a(g)`. -/
theorem hasDerivAt_comp_curve {g : ℍ[ℝ] → F} {c : ℝ → ℍ[ℝ]} (hc : ∀ τ, ‖c τ‖ = 1) {τ : ℝ}
    (hg : DifferentiableAt ℝ g (c τ)) (hcd : DifferentiableAt ℝ c τ) :
    HasDerivAt (fun s => g (c s))
      ((star (c τ) * deriv c τ).imI • frameDeriv 0 g (c τ) +
        (star (c τ) * deriv c τ).imJ • frameDeriv 1 g (c τ) +
        (star (c τ) * deriv c τ).imK • frameDeriv 2 g (c τ)) τ := by
  have h1 : HasDerivAt (fun s => g (c s)) (fderiv ℝ g (c τ) (deriv c τ)) τ :=
    hg.hasFDerivAt.comp_hasDerivAt τ hcd.hasDerivAt
  have hre := re_star_mul_deriv hc hcd.hasDerivAt
  have hcc : c τ * star (c τ) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hc τ]
    simp
  have hw := eq_smul_imUnit_of_re_eq_zero hre
  have hd : deriv c τ = c τ * (star (c τ) * deriv c τ) := by
    rw [← mul_assoc, hcc, one_mul]
  have e : fderiv ℝ g (c τ) (deriv c τ) =
      (star (c τ) * deriv c τ).imI • frameDeriv 0 g (c τ) +
        (star (c τ) * deriv c τ).imJ • frameDeriv 1 g (c τ) +
        (star (c τ) * deriv c τ).imK • frameDeriv 2 g (c τ) := by
    conv_lhs => rw [hd, hw]
    simp only [mul_add, mul_smul_comm, map_add, map_smul,
      frameDeriv_eq_of_hasFDerivAt _ hg.hasFDerivAt]
  rw [← e]
  exact h1

/-- A gauge transformation carries parallel transports to parallel transports: if `u` is a
parallel transport of `A` along a curve `c` on the unit sphere, then `g(c τ)⁻¹ u(τ) g(c 0)` is a
parallel transport of `A^g`. -/
theorem IsTransport.gaugeTransform {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c u : ℝ → ℍ[ℝ]} {T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hg : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ g (c τ))
    (hg0 : ∀ τ ∈ Set.Icc 0 T, g (c τ) ≠ 0) (hu : IsTransport A c T u) :
    IsTransport (SingularInstanton.gaugeTransform g A) c T
      fun τ => (g (c τ))⁻¹ * u τ * g (c 0) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, hT⟩
  refine ⟨?_, fun τ hτ => ?_⟩
  · show (g (c 0))⁻¹ * u 0 * g (c 0) = 1
    rw [hu.1, mul_one, inv_mul_cancel₀ (hg0 0 h0)]
  · have hG : ∀ X : ℍ[ℝ], g (c τ) * ((g (c τ))⁻¹ * X) = X := fun X => by
      rw [← mul_assoc, mul_inv_cancel₀ (hg0 τ hτ), one_mul]
    have hinv : DifferentiableAt ℝ (fun y => (g y)⁻¹) (c τ) :=
      (differentiableAt_inv (𝕜 := ℝ) (hg0 τ hτ)).comp (c τ) (hg τ hτ)
    have h1 := (hasDerivAt_comp_curve hc hinv (hcd τ hτ)).hasDerivWithinAt (s := Set.Icc 0 T)
    have h2 := ((h1.mul (hu.2 τ hτ)).mul_const (g (c 0)))
    refine h2.congr_deriv ?_
    simp only [alongCurve, SingularInstanton.gaugeTransform, frameDeriv_inv _ (hg τ hτ) (hg0 τ hτ),
      add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, hG, smul_neg,
      neg_add_rev, smul_add]
    abel

/-- The parallel transport of the transform `A^g = g⁻¹ A g + g⁻¹ dg` along a curve `c` on the
unit sphere is `g(c T)⁻¹ p g(c 0)`, where `p` is the parallel transport of `A`, if both
connection forms are bounded along the curve and `A` has a parallel transport. -/
theorem transport_gaugeTransform {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c u : ℝ → ℍ[ℝ]} {K K' T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hg : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ g (c τ)) (hg0 : ∀ τ ∈ Set.Icc 0 T, g (c τ) ≠ 0)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve A c τ‖ ≤ K)
    (hK' : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve (SingularInstanton.gaugeTransform g A) c τ‖ ≤ K')
    (hu : IsTransport A c T u) :
    transport (SingularInstanton.gaugeTransform g A) c T =
      (g (c T))⁻¹ * transport A c T * g (c 0) := by
  rw [transport_eq_of_isTransport hT hK' (hu.gaugeTransform hT hc hcd hg hg0),
    transport_eq_of_isTransport hT hK hu]

/-- The holonomy of the transform `A^g = g⁻¹ A g + g⁻¹ dg` around a closed curve `c` on the unit
sphere is `g(c 0)⁻¹ h g(c 0)`, where `h` is the holonomy of `A`, if both connection forms are
bounded along the curve and `A` has a parallel transport. -/
theorem holonomyAround_gaugeTransform {A : Form} {g : ℍ[ℝ] → ℍ[ℝ]} {c u : ℝ → ℍ[ℝ]} {K K' : ℝ}
    (hc : ∀ τ, ‖c τ‖ = 1) (hcd : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ c τ)
    (hc0 : c (2 * Real.pi) = c 0)
    (hg : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ g (c τ))
    (hg0 : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), g (c τ) ≠ 0)
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖alongCurve A c τ‖ ≤ K)
    (hK' : ∀ τ ∈ Set.Ico 0 (2 * Real.pi),
      ‖alongCurve (SingularInstanton.gaugeTransform g A) c τ‖ ≤ K')
    (hu : IsTransport A c (2 * Real.pi) u) :
    holonomyAround (SingularInstanton.gaugeTransform g A) c =
      (g (c 0))⁻¹ * holonomyAround A c * g (c 0) := by
  have h := transport_gaugeTransform (by positivity) hc hcd hg hg0 hK hK' hu
  rw [hc0] at h
  exact h

/-- Along a curve on the unit sphere the Maurer-Cartan form `θ = x⁻¹ dx`, with components
`θ(e_a) = u_a`, takes the value `c(τ)* c'(τ)` on the velocity. -/
theorem alongCurve_maurerCartan {c : ℝ → ℍ[ℝ]} (hc : ∀ τ, ‖c τ‖ = 1) {τ : ℝ}
    (hcd : DifferentiableAt ℝ c τ) :
    alongCurve (fun b _ => imUnit b) c τ = star (c τ) * deriv c τ :=
  (eq_smul_imUnit_of_re_eq_zero (re_star_mul_deriv hc hcd.hasDerivAt)).symm

/-- The parallel transport of the Maurer-Cartan form `θ = x⁻¹ dx` along a differentiable curve
`c` on the unit sphere with bounded velocity is `c(T)⁻¹ c(0)`. -/
theorem transport_maurerCartan {c : ℝ → ℍ[ℝ]} {K T : ℝ} (hT : 0 ≤ T) (hc : ∀ τ, ‖c τ‖ = 1)
    (hcd : ∀ τ ∈ Set.Icc 0 T, DifferentiableAt ℝ c τ)
    (hK : ∀ τ ∈ Set.Ico 0 T, ‖deriv c τ‖ ≤ K) :
    transport (fun b _ => imUnit b) c T = (c T)⁻¹ * c 0 := by
  have hcc : ∀ τ, c τ * star (c τ) = 1 := fun τ => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hc τ]
    simp
  have hcc' : ∀ τ, star (c τ) * c τ = 1 := fun τ => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hc τ]
    simp
  have hu : IsTransport (fun b _ => imUnit b) c T fun τ => star (c τ) * c 0 := by
    refine ⟨hcc' 0, fun τ hτ => ?_⟩
    have h1 := ((hasDerivAt_star (hcd τ hτ).hasDerivAt).mul_const (c 0)).hasDerivWithinAt
      (s := Set.Icc 0 T)
    refine h1.congr_deriv ?_
    have hre := re_star_mul_deriv hc (hcd τ hτ).hasDerivAt
    have h2 : star (deriv c τ) * c τ = -(star (c τ) * deriv c τ) := by
      have h3 : star (star (c τ) * deriv c τ) = -(star (c τ) * deriv c τ) := by
        rw [Quaternion.star_eq_neg.2 hre]
      rw [star_mul, star_star] at h3
      exact h3
    rw [alongCurve_maurerCartan hc (hcd τ hτ)]
    calc star (deriv c τ) * c 0 = star (deriv c τ) * (c τ * star (c τ)) * c 0 := by
          rw [hcc, mul_one]
      _ = star (deriv c τ) * c τ * (star (c τ) * c 0) := by noncomm_ring
      _ = -(star (c τ) * deriv c τ) * (star (c τ) * c 0) := by rw [h2]
  have hb : ∀ τ ∈ Set.Ico 0 T, ‖alongCurve (fun b _ => imUnit b) c τ‖ ≤ K := by
    intro τ hτ
    rw [alongCurve_maurerCartan hc (hcd τ (Set.Ico_subset_Icc_self hτ)), norm_mul, norm_star, hc,
      one_mul]
    exact hK τ hτ
  rw [transport_eq_of_isTransport hT hb hu, eq_inv_of_mul_eq_one_right (hcc T)]

/-- The Maurer-Cartan form `θ = x⁻¹ dx`, a flat connection on the simply connected 3-sphere, has
holonomy `1` around every closed differentiable curve on the unit sphere with bounded
velocity. -/
theorem holonomyAround_maurerCartan {c : ℝ → ℍ[ℝ]} {K : ℝ} (hc : ∀ τ, ‖c τ‖ = 1)
    (hcd : ∀ τ ∈ Set.Icc 0 (2 * Real.pi), DifferentiableAt ℝ c τ)
    (hK : ∀ τ ∈ Set.Ico 0 (2 * Real.pi), ‖deriv c τ‖ ≤ K) (hc0 : c (2 * Real.pi) = c 0) :
    holonomyAround (fun b _ => imUnit b) c = 1 := by
  have h := transport_maurerCartan (by positivity) hc hcd hK
  have hne : c 0 ≠ 0 := fun h0 => by
    have := hc 0
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [hc0, inv_mul_cancel₀ hne] at h
  exact h

end SingularInstanton
