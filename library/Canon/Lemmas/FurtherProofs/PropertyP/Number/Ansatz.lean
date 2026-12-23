/-
Connections on framed manifolds from a map to the sphere, a complex function and a real form.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.Quaternion.FreeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Connections from maps to the sphere

On a framed manifold let `n` be a map to the unit sphere of the imaginary quaternions, `h` a complex
function and `a` a real form.  The form `a n + (re h n + im h) dn` has imaginary values.  Its
curvature is the sum of `da n`, the wedge product of the covariant derivative of `1 + 2 h` with
`dn`, and a multiple of `dn ∧ dn` which vanishes where `1 + 2 h` has norm one.

## Main definitions

* `FurtherProofs.PropertyP.turnedBy n c`: the product of a tangent vector of the sphere with the
  complex number `c` is the product with this quaternion from the left, up to a factor.
* `FurtherProofs.PropertyP.sphereForm`: the form.

## Main results

* `FurtherProofs.PropertyP.curvature_sphereForm`: its curvature.
-/

open scoped Quaternion ContDiff Manifold
open Complex (I)
open Manifold Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The quaternion `x n + y` for the complex number `x + i y`. -/
def turnedBy (n : ℍ[ℝ]) (c : ℂ) : ℍ[ℝ] := c.re • n + c.im • 1

theorem turnedBy_zero (n : ℍ[ℝ]) : turnedBy n 0 = 0 := by
  simp [turnedBy]

theorem turnedBy_add (n : ℍ[ℝ]) (c d : ℂ) : turnedBy n (c + d) = turnedBy n c + turnedBy n d := by
  simp [turnedBy]
  module

theorem turnedBy_mul_self {n : ℍ[ℝ]} (hn : n * n = -1) (c : ℂ) :
    turnedBy n c * n = turnedBy n (-I * c) := by
  simp [turnedBy, add_mul, hn]
  module

theorem turnedBy_conj {q : ℍ[ℝ]} (hq : q ≠ 0) (n : ℍ[ℝ]) (c : ℂ) :
    turnedBy (q * n * q⁻¹) c = q * turnedBy n c * q⁻¹ := by
  simp [turnedBy, mul_add, add_mul, hq]

/-- A quaternion which anticommutes with a square root of minus one is imaginary. -/
theorem re_of_anticommute {n p : ℍ[ℝ]} (hn : n * n = -1) (h : p * n = -(n * p)) : p.re = 0 := by
  have h2 : (n * (p * n)).re = p.re := by
    rw [h, mul_neg, ← mul_assoc, hn, neg_one_mul, neg_neg]
  rw [re_mul_comm, mul_assoc, hn, mul_neg_one, Quaternion.re_neg] at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace J x}

/-- The form of a map `n` to the sphere, a complex function `h` and a real form `a`. -/
def sphereForm (e : ι → (x : M) → TangentSpace J x) (a : ι → M → ℝ) (h : M → ℂ) (n : M → ℍ[ℝ])
    (i : ι) (x : M) : ℍ[ℝ] :=
  a i x • n x + turnedBy (n x) (h x) * frameDeriv e i n x

variable {a : ι → M → ℝ} {h : M → ℂ} {n : M → ℍ[ℝ]} (hn : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n)

include hn in
/-- The derivatives of a map to the sphere are perpendicular to it. -/
theorem frameDeriv_mul_eq_neg (hn1 : ∀ x, n x * n x = -1) (i : ι) (x : M) :
    frameDeriv e i n x * n x = -(n x * frameDeriv e i n x) := by
  have h1 := (hn x).mdifferentiableAt (by simp)
  have h2 := frameDeriv_fun_mul e i h1 h1
  simp only [hn1, frameDeriv_fun_const] at h2
  exact (neg_eq_of_add_eq_zero_right h2.symm).symm

include hn in
/-- The form has imaginary values. -/
theorem re_sphereForm (hn1 : ∀ x, n x * n x = -1) (i : ι) (x : M) :
    (sphereForm e a h n i x).re = 0 := by
  have h3 := frameDeriv_mul_eq_neg (e := e) hn hn1 i x
  have h4 := congrArg QuaternionAlgebra.re h3
  rw [re_mul_comm, Quaternion.re_neg] at h4
  simp only [sphereForm, turnedBy, add_mul, smul_mul_assoc, one_mul, Quaternion.re_add,
    Quaternion.re_smul, Quaternion.re_eq_zero_of_mul_self (hn1 _), re_of_anticommute (hn1 _) h3,
    self_eq_neg.1 h4, smul_zero, add_zero]

theorem contMDiff_turnedBy (hn : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h) :
    ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => turnedBy (n x) (h x) :=
  ((Complex.reCLM.contDiff.comp_contMDiff hh).smul hn).add
    ((Complex.imCLM.contDiff.comp_contMDiff hh).smul contMDiff_const)

variable [IsManifold J ∞ M] (he : IsLocalFrameOn J E ∞ e univ)

include hn he in
theorem contMDiff_sphereForm (ha : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (a i)) (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h)
    (i : ι) : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (sphereForm e a h n i) :=
  ((ha i).smul hn).add (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_turnedBy hn hh)
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hn))

variable [FiniteDimensional ℝ E] [BoundarylessManifold J M] [Fintype ι]

include hn he in
/-- **The curvature of the form.** -/
theorem curvature_sphereForm (hn1 : ∀ x, n x * n x = -1) (ha : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (a i))
    (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h) (i j : ι) (x : M) :
    curvature he (sphereForm e a h n) i j x =
      (frameDeriv e i (a j) x - frameDeriv e j (a i) x -
        ∑ k, structureFunction he i j k x * a k x) • n x +
      turnedBy (n x) (frameDeriv e i h x - I * a i x * (1 + 2 * h x)) * frameDeriv e j n x -
      turnedBy (n x) (frameDeriv e j h x - I * a j x * (1 + 2 * h x)) * frameDeriv e i n x +
      ((h x).re + ‖h x‖ ^ 2) • ⁅frameDeriv e i n x, frameDeriv e j n x⁆ := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V},
      ContMDiff J 𝓘(ℝ, V) ∞ f → MDifferentiableAt J 𝓘(ℝ, V) f x := fun hf =>
    (hf x).mdifferentiableAt (by simp)
  have hre : ContMDiff J 𝓘(ℝ) ∞ fun x => (h x).re := Complex.reCLM.contDiff.comp_contMDiff hh
  have him : ContMDiff J 𝓘(ℝ) ∞ fun x => (h x).im := Complex.imCLM.contDiff.comp_contMDiff hh
  have hd : ∀ i j, frameDeriv e i (sphereForm e a h n j) x =
      a j x • frameDeriv e i n x + frameDeriv e i (a j) x • n x +
        (turnedBy (n x) (h x) * frameDeriv e i (frameDeriv e j n) x +
          (turnedBy (n x) (frameDeriv e i h x) + (h x).re • frameDeriv e i n x) *
            frameDeriv e j n x) := fun i j => by
    have h1 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e j n) :=
      contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) hn
    have h2 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (h y).re • n y := hre.smul hn
    have h3 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (h y).im • (1 : ℍ[ℝ]) := him.smul contMDiff_const
    have h4 : frameDeriv e i (fun y => turnedBy (n y) (h y)) x =
        turnedBy (n x) (frameDeriv e i h x) + (h x).re • frameDeriv e i n x := by
      have h5 : frameDeriv e i (fun y => (h y).re) x = (frameDeriv e i h x).re :=
        frameDeriv_clm_apply e i Complex.reCLM (h0 hh)
      have h6 : frameDeriv e i (fun y => (h y).im) x = (frameDeriv e i h x).im :=
        frameDeriv_clm_apply e i Complex.imCLM (h0 hh)
      rw [show (fun y => turnedBy (n y) (h y)) = fun y => (h y).re • n y + (h y).im • 1 from rfl,
        frameDeriv_fun_add e i (h0 h2) (h0 h3), frameDeriv_fun_smul e i (h0 hre) (h0 hn),
        frameDeriv_fun_smul e i (h0 him) (h0 contMDiff_const), frameDeriv_fun_const, h5, h6,
        turnedBy]
      module
    have h7 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => turnedBy (n y) (h y) := h2.add h3
    have h8 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => turnedBy (n y) (h y) * frameDeriv e j n y :=
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h7 h1
    have h9 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => a j y • n y := (ha j).smul hn
    rw [show sphereForm e a h n j = fun y => a j y • n y + turnedBy (n y) (h y) *
        frameDeriv e j n y from rfl, frameDeriv_fun_add e i (h0 h9) (h0 h8),
      frameDeriv_fun_smul e i (h0 (ha j)) (h0 hn), frameDeriv_fun_mul e i (h0 h7) (h0 h1), h4]
  have h1 : ∀ i, frameDeriv e i n x * n x = -(n x * frameDeriv e i n x) := fun i =>
    frameDeriv_mul_eq_neg hn hn1 i x
  have h2 : ∀ p, n x * (n x * p) = -p := fun p => by rw [← mul_assoc, hn1, neg_one_mul]
  have h5 : ∀ i q, frameDeriv e i n x * (n x * q) = -(n x * (frameDeriv e i n x * q)) :=
    fun i q => by rw [← mul_assoc, h1, neg_mul, mul_assoc]
  have h3 : frameDeriv e i (frameDeriv e j n) x = frameDeriv e j (frameDeriv e i n) x +
      ∑ k, structureFunction he i j k x • frameDeriv e k n x :=
    sub_eq_iff_eq_add'.1 (frameDeriv_frameDeriv_sub he i j hn x)
  have h4 : ∑ k, structureFunction he i j k x • sphereForm e a h n k x =
      (∑ k, structureFunction he i j k x * a k x) • n x +
        turnedBy (n x) (h x) * ∑ k, structureFunction he i j k x • frameDeriv e k n x := by
    simp only [sphereForm, smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.mul_sum,
      mul_smul_comm, mul_smul]
  rw [curvature, extDeriv, hd, hd, h4, h3, Ring.lie_def, Ring.lie_def, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sphereForm, sphereForm]
  have h6 := h1 i
  have h7 := h1 j
  have h8 := h5 i
  have h9 := h5 j
  have h10 := hn1 x
  generalize ∑ k, structureFunction he i j k x • frameDeriv e k n x = C at *
  generalize ∑ k, structureFunction he i j k x * a k x = c at *
  generalize frameDeriv e j (frameDeriv e i n) x = D at *
  generalize frameDeriv e i n x = p at *
  generalize frameDeriv e j n x = p' at *
  generalize n x = m at *
  generalize h x = b at *
  simp [turnedBy, add_mul, mul_add, mul_assoc, h2, h6, h7, h8, h9, h10]
  module

end FurtherProofs.PropertyP
