/-
Covariant derivatives of sections smooth on an open part of the 3-sphere.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Covariance
import Canon.Lemmas.InstantonFloer.Gauge

/-!
# Covariant derivatives on an open part of the sphere

The covariant derivative of a flat connection squares to zero, its bracket terms are skew for
the inner product of the imaginary quaternions, and on an irreducible connection it has no
kernel.

## Main results

* `GaugeAnalysis.HopfHessian.covDeriv_comm`: the covariant derivatives commute up to the curvature.
* `GaugeAnalysis.HopfHessian.covDiv_covCurl_eq_zero`: `d_A d_A = 0` on 1-forms for a flat connection.
* `GaugeAnalysis.HopfHessian.eq_zero_of_covDeriv_eq_zero`: parallel imaginary sections of an
  irreducible connection vanish.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace GaugeAnalysis.HopfHessian

variable {U V : Set ℍ[ℝ]} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function on `V` has the frame derivative as derivative along the frame curve. -/
theorem hasDerivAt_frame (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    HasDerivAt (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (frameDeriv a f x) 0 := by
  have hx1 := norm_eq_one hV hx
  have h := hasDerivAt_comp_frameCurve a (differentiableAt_radial hU hV hf hx).hasFDerivAt
  simp only [norm_frameCurve, hx1, inv_one, one_smul] at h
  exact h.differentiableAt.hasDerivAt

/-- The frame derivative of a product of smooth real functions. -/
theorem frameDeriv_mul_real (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f h : ℍ[ℝ] → ℝ}
    (hf : SmoothOn f V) (hh : SmoothOn h V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => f y * h y) x = frameDeriv a f x * h x + f x * frameDeriv a h x := by
  have h1 := ((hasDerivAt_frame hU hV hf a hx).mul (hasDerivAt_frame hU hV hh a hx)).deriv
  simp only [frameCurve_zero] at h1
  exact h1

/-- The frame derivative of an inner product of smooth functions. -/
theorem frameDeriv_inner (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f h : ℍ[ℝ] → ℍ[ℝ]}
    (hf : SmoothOn f V) (hh : SmoothOn h V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => ⟪f y, h y⟫) x =
      ⟪frameDeriv a f x, h x⟫ + ⟪f x, frameDeriv a h x⟫ := by
  have h1 := ((hasDerivAt_frame hU hV hf a hx).inner ℝ (hasDerivAt_frame hU hV hh a hx)).deriv
  simp only [frameCurve_zero] at h1
  rw [add_comm] at h1
  exact h1

/-- The bracket with a quaternion is skew for the inner product. -/
theorem inner_lie {A p q : ℍ[ℝ]} (hA : A.re = 0) : ⟪⁅A, p⁆, q⟫ = -⟪p, ⁅A, q⁆⟫ := by
  simp only [Ring.lie_def, inner_eq_components, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, hA]
  ring

/-- The inner product is parallel: its derivative is the sum of the covariant ones. -/
theorem frameDeriv_inner_covDeriv (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {A : Form}
    (hA : ∀ a, ∀ x ∈ V, (A a x).re = 0) {f h : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V)
    (hh : SmoothOn h V) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    frameDeriv a (fun y => ⟪f y, h y⟫) x = ⟪covDeriv A f a x, h x⟫ + ⟪f x, covDeriv A h a x⟫ := by
  rw [frameDeriv_inner hU hV hf hh a hx, covDeriv, covDeriv, inner_add_left, inner_add_right,
    inner_lie (hA a x hx)]
  ring

/-- The frame derivative of a smooth function is smooth. -/
theorem smoothOn_frameDeriv (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {f : ℍ[ℝ] → F}
    (hf : SmoothOn f V) (a : Fin 3) : SmoothOn (frameDeriv a f) V := by
  intro y hy
  have hy0 : y ≠ 0 := fun e => by simpa [e] using norm_eq_one hV hy
  have hN := contDiffAt_inv_norm_smul hy0
  have hW : {z : ℍ[ℝ] | ‖z‖⁻¹ • z ∈ V} ∈ 𝓝 y := by
    filter_upwards [hN.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hV ▸ hy : ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1).1), isOpen_ne.mem_nhds hy0] with z hz hz0
    exact hV ▸ ⟨hz, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hz0)⟩
  have hF := (hf.contDiffAt_radial hU hV hy).fderiv_right (m := ∞) le_rfl
  have h : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun w : ℍ[ℝ] => f (‖w‖⁻¹ • w)) (‖z‖⁻¹ • z)
      (‖z‖⁻¹ • z * imUnit a)) y :=
    (ContDiffAt.comp (g := fderiv ℝ fun w : ℍ[ℝ] => f (‖w‖⁻¹ • w))
      (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y hF hN).clm_apply (hN.mul contDiffAt_const)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hW] with z hz
  rw [← frameDeriv_radial a f (norm_eq_one hV hz),
    frameDeriv_eq_of_hasFDerivAt a (differentiableAt_radial hU hV hf hz).hasFDerivAt]

/-- The covariant derivative of a smooth function is smooth. -/
theorem smoothOn_covDeriv (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {A : Form}
    (hA : ∀ a, SmoothOn (A a) V) {f : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V) (a : Fin 3) :
    SmoothOn (covDeriv A f a) V := by
  show ContDiffOn ℝ ∞ (fun z => frameDeriv a f (‖z‖⁻¹ • z) +
    ⁅A a (‖z‖⁻¹ • z), f (‖z‖⁻¹ • z)⁆) _
  simp only [Ring.lie_def]
  exact (smoothOn_frameDeriv hU hV hf a).add (((hA a).mul hf).sub (hf.mul (hA a)))

/-- The covariant derivatives commute up to `2 e_a` and the curvature. -/
theorem covDeriv_comm (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {A : Form}
    (hA : ∀ a, SmoothOn (A a) V) {f : ℍ[ℝ] → ℍ[ℝ]} (hf : SmoothOn f V) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ V) :
    covDeriv A (covDeriv A f (a + 2)) (a + 1) x - covDeriv A (covDeriv A f (a + 1)) (a + 2) x =
      (2 : ℝ) • covDeriv A f a x + ⁅curvatureForm A a x, f x⁆ := by
  have hx1 := norm_eq_one hV hx
  have he : ∀ b c, frameDeriv c (covDeriv A f b) x = frameDeriv c (frameDeriv b f) x +
      (⁅frameDeriv c (A b) x, f x⁆ + ⁅A b x, frameDeriv c f x⁆) := fun b c => by
    have h1 := ((hasDerivAt_frame hU hV (smoothOn_frameDeriv hU hV hf b) c hx).add
      (((hasDerivAt_frame hU hV (hA b) c hx).mul (hasDerivAt_frame hU hV hf c hx)).sub
        ((hasDerivAt_frame hU hV hf c hx).mul (hasDerivAt_frame hU hV (hA b) c hx)))).deriv
    simp only [frameCurve_zero] at h1
    refine h1.trans ?_
    simp only [Ring.lie_def]
    abel
  have hc : frameDeriv (a + 1) (frameDeriv (a + 2) f) x -
      frameDeriv (a + 2) (frameDeriv (a + 1) f) x = (2 : ℝ) • frameDeriv a f x := by
    have h := frameDeriv_comm
      ((hf.contDiffAt_radial hU hV hx).of_le (WithTop.coe_le_coe.2 le_top)) a
    rw [frameDeriv_radial a f hx1] at h
    rw [← h]
    congr 1 <;> refine frameDeriv_congr_sphere _ (fun z hz => ?_) hx1 <;>
      exact (frameDeriv_radial _ f hz).symm
  unfold covDeriv at he ⊢
  rw [he, he, curvatureForm]
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [Ring.lie_def, smul_sub, smul_add, two_smul, add_mul, mul_add, sub_mul, mul_sub,
    mul_assoc]
  abel

/-- `d_A d_A` vanishes on 1-forms for a flat connection. -/
theorem covDiv_covCurl_eq_zero (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {A b : Form}
    (hA : ∀ a, SmoothOn (A a) V) (hflat : ∀ a, ∀ x ∈ V, curvatureForm A a x = 0)
    (hb : ∀ a, SmoothOn (b a) V) {x : ℍ[ℝ]} (hx : x ∈ V) : covDiv A (covCurl A b) x = 0 := by
  have hD := fun f hf a => smoothOn_covDeriv hU hV hA (f := f) hf a
  have key : ∀ a : Fin 3, covDeriv A (covCurl A b a) a x =
      covDeriv A (covDeriv A (b (a + 2)) (a + 1)) a x +
        (-1 : ℝ) • covDeriv A (covDeriv A (b (a + 1)) (a + 2)) a x +
        (-2 : ℝ) • covDeriv A (b a) a x := fun a => by
    have e : covCurl A b a = fun y => covDeriv A (b (a + 2)) (a + 1) y +
        (-1 : ℝ) • covDeriv A (b (a + 1)) (a + 2) y + (-2 : ℝ) • b a y := funext fun y => by
      rw [covCurl_eq]
      module
    have h1 : SmoothOn (fun y => (-1 : ℝ) • covDeriv A (b (a + 1)) (a + 2) y) V :=
      ContDiffOn.const_smul (-1 : ℝ) (hD _ (hb _) _)
    rw [e, covDeriv_add hU hV A (f := fun y => covDeriv A (b (a + 2)) (a + 1) y +
      (-1 : ℝ) • covDeriv A (b (a + 1)) (a + 2) y) (ContDiffOn.add (hD _ (hb _) _) h1)
      (show SmoothOn (fun y => (-2 : ℝ) • b a y) V from ContDiffOn.const_smul (-2 : ℝ) (hb a)) a hx,
      covDeriv_add hU hV A (hD _ (hb _) _) h1 a hx,
      covDeriv_smul hU hV A _ (hD _ (hb _) _) a hx, covDeriv_smul hU hV A _ (hb a) a hx]
  have hc : ∀ a, covDeriv A (covDeriv A (b a) (a + 2)) (a + 1) x =
      covDeriv A (covDeriv A (b a) (a + 1)) (a + 2) x + (2 : ℝ) • covDeriv A (b a) a x :=
    fun a => by
    have h := covDeriv_comm hU hV hA (hb a) a hx
    simp only [hflat a x hx, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero,
      sub_eq_iff_eq_add'] at h
    exact h
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  rw [covDiv_eq, Fin.sum_univ_three, key, key, key]
  simp only [Fin.reduceAdd, zero_add, show (0 : Fin 3) + 2 = 2 from rfl] at c0 c1 c2 ⊢
  rw [c0, c1, c2]
  module

/-- A parallel imaginary section of an irreducible connection vanishes. -/
theorem eq_zero_of_covDeriv_eq_zero (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {A : Form}
    (hA : ∀ a, ∀ x ∈ V, (A a x).re = 0) (hirr : IsIrreducible V A) {ξ : ℍ[ℝ] → ℍ[ℝ]}
    (hξ : SmoothOn ξ V) (hre : ∀ x ∈ V, (ξ x).re = 0)
    (h : ∀ a, ∀ x ∈ V, covDeriv A ξ a x = 0) {x : ℍ[ℝ]} (hx : x ∈ V) : ξ x = 0 := by
  set c : ℍ[ℝ] → ℝ := fun y => (Real.sqrt (1 + ⟪ξ y, ξ y⟫))⁻¹
  have hpos : ∀ y, 0 < 1 + ⟪ξ y, ξ y⟫ := fun y => by
    have := real_inner_self_nonneg (x := ξ y)
    linarith
  set g : ℍ[ℝ] → ℍ[ℝ] := fun y => c y • (1 + ξ y)
  have hg : g ∈ gaugeGroup V := by
    refine ⟨((((contDiffOn_const (c := (1 : ℝ))).add (hξ.inner ℝ hξ)).sqrt
      fun y _ => (hpos _).ne').inv fun y _ => (Real.sqrt_pos.2 (hpos _)).ne').smul
      (contDiffOn_const.add hξ), fun y hy => ?_⟩
    have e : ‖1 + ξ y‖ = Real.sqrt (1 + ⟪ξ y, ξ y⟫) := by
      rw [← Real.sqrt_sq (norm_nonneg (1 + ξ y)), ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_add_right, real_inner_comm (1 : ℍ[ℝ]) (ξ y)]
      congr 1
      simp [inner_eq_components, hre y hy]
    rw [norm_smul, e, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.2 (hpos y)),
      inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos y)).ne']
  have hfix : ∀ a, ∀ y ∈ V, gaugeTransform g A a y = A a y := fun a y hy => by
    have hne : g y ≠ 0 := fun e => by simpa [e] using hg.2 y hy
    have hn : frameDeriv a (fun z => ⟪ξ z, ξ z⟫) y = 0 := by
      rw [frameDeriv_inner_covDeriv hU hV hA hξ hξ a hy, h a y hy]
      simp
    have h1 := hasDerivAt_frame hU hV hξ a hy
    have h0 : HasDerivAt
        (fun s : ℝ => c (y * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) 0 0 := by
      have h2 : HasDerivAt (fun s : ℝ =>
          1 + ⟪ξ (y * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)),
            ξ (y * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))⟫) 0 0 := by
        have h3 := hasDerivAt_frame hU hV (f := fun z => ⟪ξ z, ξ z⟫) (hξ.inner ℝ hξ) a hy
        rw [hn] at h3
        exact h3.const_add 1
      exact ((h2.sqrt (hpos _).ne').inv (Real.sqrt_pos.2 (hpos _)).ne').congr_deriv (by simp)
    have h4 := (h0.smul (h1.const_add (1 : ℍ[ℝ]))).deriv
    simp only [frameCurve_zero, zero_smul, add_zero] at h4
    have he : frameDeriv a g y = g y * A a y - A a y * g y := by
      refine h4.trans ?_
      have h5 := h a y hy
      rw [covDeriv, Ring.lie_def] at h5
      rw [eq_neg_of_add_eq_zero_left h5]
      simp only [g, smul_mul_assoc, mul_smul_comm, ← smul_sub, add_mul, mul_add, one_mul, mul_one]
      congr 1
      abel
    rw [gaugeTransform, he, mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    abel
  have hc : c x ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (hpos x)).ne'
  rcases hirr g hg hfix with h1 | h1 <;>
  · have ei := congrArg QuaternionAlgebra.imI (h1 x hx)
    have ej := congrArg QuaternionAlgebra.imJ (h1 x hx)
    have ek := congrArg QuaternionAlgebra.imK (h1 x hx)
    simp [g, hc] at ei ej ek
    ext <;> simp [hre x hx, ei, ej, ek]

end GaugeAnalysis.HopfHessian
