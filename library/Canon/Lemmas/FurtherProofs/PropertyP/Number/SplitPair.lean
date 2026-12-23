/-
Connections from a map of a product to the plane and a map to the sphere.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Ansatz

/-!
# Connections on a product of the plane and a surface

Let the tangent spaces of a framed four-manifold be the sums of two complex lines, let `w` be a
complex function and `n` a map to the unit sphere of the imaginary quaternions, such that `w` is a
holomorphic coordinate along the first lines and constant along the second ones, and `n` is
holomorphic along the second ones and constant along the first ones.  Two complex functions `g` and
`h` of `w` give a connection.  If `h` is holomorphic for the complex gauge field `g`, then the
self-dual part of its curvature is a multiple of the Kähler form.

## Main definitions

* `FurtherProofs.PropertyP.IsSplitPair`: the pairs `w`, `n`.
* `FurtherProofs.PropertyP.pairForm`: the connection.

## Main results

* `FurtherProofs.PropertyP.IsSplitPair.curvature_pairForm`: its curvature.
* `FurtherProofs.PropertyP.IsSplitPair.selfDualCurvature_pairForm`: the self-dual part.
-/

open scoped ComplexConjugate Quaternion ContDiff Manifold
open Complex (I)
open Manifold Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- Three tangent vectors of the sphere at `n` which are turned by the vector `s`. -/
theorem lie_eq_of_mul_eq {n : ℍ[ℝ]} (hn : n * n = -1) {s : Fin 3 → ℝ} (hs : ∑ k, s k * s k = 1)
    {p : Fin 3 → ℍ[ℝ]} (hp : ∀ k, p k * n = -(n * p k))
    (h : ∀ k, n * p k = s (k + 2) • p (k + 1) - s (k + 1) • p (k + 2)) (j : Fin 3) :
    ⁅p (j + 1), p (j + 2)⁆ = (s j * ∑ k, ‖p k‖ ^ 2) • n := by
  have h0 : ∀ k, p k * p k = -(‖p k‖ ^ 2 • 1) := fun k => by
    have h1 : star (p k) = -p k := Quaternion.star_eq_neg.2 (re_of_anticommute hn (hp k))
    have h2 := Quaternion.self_mul_star (p k)
    rw [h1, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h2
    rw [← neg_eq_iff_eq_neg, h2, sq]
    ext <;> simp
  have h1 : ∀ k, ⁅p k, n * p k⁆ = (2 * ‖p k‖ ^ 2) • n := fun k => by
    rw [Ring.lie_def, ← mul_assoc, hp, neg_mul, mul_assoc, h0]
    simp only [mul_neg, mul_smul_comm, mul_one]
    module
  have h2 : ∑ k, s k • p k = 0 := by
    have h3 : n * ∑ k, s k • p k = 0 := by
      simp only [Finset.mul_sum, mul_smul_comm, h]
      simp [Fin.sum_univ_three]
      module
    have h4 : n ≠ 0 := fun h0 => by simp [h0] at hn
    exact (mul_eq_zero.1 h3).resolve_left h4
  -- the products of the vectors, with the coefficients of `s`
  have h3 := h1
  simp only [h, Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at h3
  have h4 := fun k => congrArg (fun q => ⁅p k, q⁆) h2
  simp only [Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_zero, zero_mul, sub_zero] at h4
  rw [Fin.sum_univ_three] at hs ⊢
  have a0 := h3 0
  have a1 := h3 1
  have a2 := h3 2
  have b0 := h4 0
  have b1 := h4 1
  have b2 := h4 2
  simp only [Fin.reduceAdd, zero_add] at a0 a1 a2 b0 b1 b2
  fin_cases j
  · show p 1 * p 2 - p 2 * p 1 =
      (s 0 * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2)) • n
    linear_combination (norm := skip) (s 0 / 2) • (a0 + a1 + a2) + s 2 • b1 - s 1 • b2 -
      hs • (p 1 * p 2 - p 2 * p 1)
    module
  · show p 2 * p 0 - p 0 * p 2 =
      (s 1 * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2)) • n
    linear_combination (norm := skip) (s 1 / 2) • (a0 + a1 + a2) + s 0 • b2 - s 2 • b0 -
      hs • (p 2 * p 0 - p 0 * p 2)
    module
  · show p 0 * p 1 - p 1 * p 0 =
      (s 2 * (‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2)) • n
    linear_combination (norm := skip) (s 2 / 2) • (a0 + a1 + a2) + s 1 • b0 - s 0 • b1 -
      hs • (p 0 * p 1 - p 1 * p 0)
    module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (J) in
/-- The function `w` is a holomorphic coordinate of the first factor and `n` a holomorphic map of
the second factor to the sphere, for the splitting of the tangent spaces and the complex structure
given by the components `s` of the normal in the frame `e`. -/
structure IsSplitPair (e : Fin 4 → (x : M) → TangentSpace J x) (s : Fin 3 → M → ℝ) (w : M → ℂ)
    (n : M → ℍ[ℝ]) : Prop where
  contMDiff_fst : ContMDiff J 𝓘(ℝ, ℂ) ∞ w
  contMDiff_snd : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ n
  sum_mul_self (x : M) : ∑ k, s k x * s k x = 1
  mul_self (x : M) : n x * n x = -1
  fst_zero (x : M) : frameDeriv e 0 w x = 1
  fst_succ (k : Fin 3) (x : M) : frameDeriv e k.succ w x = s k x * I
  snd_zero (x : M) : frameDeriv e 0 n x = 0
  snd_succ (k : Fin 3) (x : M) : n x * frameDeriv e k.succ n x =
    s (k + 2) x • frameDeriv e (k + 1).succ n x - s (k + 1) x • frameDeriv e (k + 2).succ n x

/-- The coefficients of the imaginary part of `g dw̄`. -/
def conjForm (e : Fin 4 → (x : M) → TangentSpace J x) (w : M → ℂ) (g : ℂ → ℂ) (i : Fin 4) (x : M) :
    ℝ :=
  (g (w x) * conj (frameDeriv e i w x)).im

variable [IsManifold J ∞ M] {e : Fin 4 → (x : M) → TangentSpace J x}
  (he : IsLocalFrameOn J E ∞ e univ) {s : Fin 3 → M → ℝ} {w : M → ℂ} {n : M → ℍ[ℝ]} {g h : ℂ → ℂ}

include he in
theorem contMDiff_conjForm (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContMDiff J 𝓘(ℝ) ∞ (conjForm e w g i) :=
  Complex.imCLM.contDiff.comp_contMDiff (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
    (hg.comp_contMDiff hw) (Complex.conjCLE.contDiff.comp_contMDiff
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hw)))

omit [IsManifold J ∞ M] in
theorem frameDeriv_comp_fderiv (hg : ContDiff ℝ ∞ g) (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) (i : Fin 4)
    (x : M) :
    frameDeriv e i (fun x => g (w x)) x = fderiv ℝ g (w x) (frameDeriv e i w x) := by
  have h1 := ((hg.differentiable (by simp) (w x)).hasFDerivAt.hasMFDerivAt.comp x
    ((hw x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun L : E →L[ℝ] ℂ => L (e i x)) h1

variable [FiniteDimensional ℝ E] [BoundarylessManifold J M]

/-- The exterior derivative of the imaginary part of `g dw̄`. -/
theorem extDeriv_conjForm (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) (hg : ContDiff ℝ ∞ g) (i j : Fin 4)
    (x : M) : frameDeriv e i (conjForm e w g j) x - frameDeriv e j (conjForm e w g i) x -
        ∑ k, structureFunction he i j k x * conjForm e w g k x =
      (fderiv ℝ g (w x) (frameDeriv e i w x) * conj (frameDeriv e j w x)).im -
        (fderiv ℝ g (w x) (frameDeriv e j w x) * conj (frameDeriv e i w x)).im := by
  have hd : ∀ {f : M → ℂ}, ContMDiff J 𝓘(ℝ, ℂ) ∞ f → MDifferentiableAt J 𝓘(ℝ, ℂ) f x :=
    fun hf => (hf x).mdifferentiableAt (by simp)
  have h2 : ∀ i j, frameDeriv e i (conjForm e w g j) x =
      (g (w x) * conj (frameDeriv e i (frameDeriv e j w) x) +
        fderiv ℝ g (w x) (frameDeriv e i w x) * conj (frameDeriv e j w x)).im := fun i j => by
    have hj : ContMDiff J 𝓘(ℝ, ℂ) ∞ (frameDeriv e j w) :=
      contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) hw
    have hg' : ContMDiff J 𝓘(ℝ, ℂ) ∞ fun x => g (w x) := hg.comp_contMDiff hw
    have hc : ContMDiff J 𝓘(ℝ, ℂ) ∞ fun x => conj (frameDeriv e j w x) :=
      Complex.conjCLE.contDiff.comp_contMDiff hj
    have h3 := frameDeriv_clm_apply e i Complex.imCLM
      (hd (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hg' hc))
    have h4 := frameDeriv_fun_mul e i (hd hg') (hd hc)
    have h5 := frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hd hj)
    have h6 := frameDeriv_comp_fderiv (e := e) hg hw i x
    refine h3.trans (congrArg Complex.im (h4.trans ?_))
    rw [h6]
    exact congrArg (fun c => g (w x) * c + _) h5
  have h3 : frameDeriv e i (frameDeriv e j w) x = frameDeriv e j (frameDeriv e i w) x +
      ∑ k, structureFunction he i j k x • frameDeriv e k w x :=
    sub_eq_iff_eq_add'.1 (frameDeriv_frameDeriv_sub he i j hw x)
  have h4 : ∑ k, structureFunction he i j k x * conjForm e w g k x =
      (g (w x) * conj (∑ k, structureFunction he i j k x • frameDeriv e k w x)).im := by
    simp only [map_sum, Finset.mul_sum, Complex.im_sum, conjForm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.im_ofReal_mul]
  rw [h2, h2, h3, h4]
  simp only [map_add, mul_add, Complex.add_im]
  ring

variable (hp : IsSplitPair J e s w n)

/-- The connection of a pair. -/
def pairForm (e : Fin 4 → (x : M) → TangentSpace J x) (w : M → ℂ) (n : M → ℍ[ℝ]) (g h : ℂ → ℂ) :
    Fin 4 → M → ℍ[ℝ] :=
  sphereForm e (conjForm e w g) (fun x => h (w x)) n

/-- Half the covariant derivative of the function `1 + 2 h` in the direction `c`. -/
def halfCovDeriv (g h : ℂ → ℂ) (z c : ℂ) : ℂ :=
  fderiv ℝ h z c - I * (g z * conj c).im * (1 + 2 * h z)

theorem halfCovDeriv_smul (z : ℂ) (r : ℝ) (c : ℂ) :
    halfCovDeriv g h z (r * c) = r * halfCovDeriv g h z c := by
  have h1 : fderiv ℝ h z (r * c) = r * fderiv ℝ h z c := by
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  have h2 : (g z * conj (r * c)).im = r * (g z * conj c).im := by
    rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.im_ofReal_mul]
  rw [halfCovDeriv, h1, h2, halfCovDeriv]
  push_cast
  ring

include hp in
/-- The curvature of the connection. -/
theorem IsSplitPair.curvature_pairForm (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (i j : Fin 4)
    (x : M) : curvature he (pairForm e w n g h) i j x =
      ((fderiv ℝ g (w x) (frameDeriv e i w x) * conj (frameDeriv e j w x)).im -
        (fderiv ℝ g (w x) (frameDeriv e j w x) * conj (frameDeriv e i w x)).im) • n x +
      turnedBy (n x) (halfCovDeriv g h (w x) (frameDeriv e i w x)) * frameDeriv e j n x -
      turnedBy (n x) (halfCovDeriv g h (w x) (frameDeriv e j w x)) * frameDeriv e i n x +
      ((h (w x)).re + ‖h (w x)‖ ^ 2) • ⁅frameDeriv e i n x, frameDeriv e j n x⁆ := by
  rw [← extDeriv_conjForm he hp.contMDiff_fst hg]
  refine (curvature_sphereForm hp.contMDiff_snd he hp.mul_self
    (contMDiff_conjForm he hp.contMDiff_fst hg) (hh.comp_contMDiff hp.contMDiff_fst) i j x).trans ?_
  have h1 := frameDeriv_comp_fderiv (e := e) hh hp.contMDiff_fst
  simp only [Function.comp_def, h1, halfCovDeriv, conjForm]

include hp in
/-- **The self-dual part of the curvature** is a multiple of the parallel form. -/
theorem IsSplitPair.selfDualCurvature_pairForm (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgh : ∀ z, fderiv ℝ h z 1 + I * fderiv ℝ h z I = g z * (1 + 2 * h z)) (j : Fin 3) (x : M) :
    selfDualCurvature he (pairForm e w n g h) j x =
      (s j x * (-((fderiv ℝ g (w x) 1).re + (fderiv ℝ g (w x) I).im) +
        ((h (w x)).re + ‖h (w x)‖ ^ 2) * ∑ k : Fin 3, ‖frameDeriv e k.succ n x‖ ^ 2)) • n x := by
  have h0 := lie_eq_of_mul_eq (hp.mul_self x) (hp.sum_mul_self x)
    (fun k => frameDeriv_mul_eq_neg hp.contMDiff_snd hp.mul_self k.succ x)
    (fun k => hp.snd_succ k x) j
  have h1 : halfCovDeriv g h (w x) 1 = -I * halfCovDeriv g h (w x) I := by
    have h2 : (g (w x) * conj I).im = -(g (w x)).re := by simp
    have h3 : (g (w x) * conj 1).im = (g (w x)).im := by simp
    rw [halfCovDeriv, halfCovDeriv, h2, h3]
    push_cast
    linear_combination hgh (w x) - (1 + 2 * h (w x)) * Complex.re_add_im (g (w x)) +
      (g (w x)).re * (1 + 2 * h (w x)) * Complex.I_sq
  have h2 : ∀ r : ℝ, fderiv ℝ g (w x) (r * I) = r * fderiv ℝ g (w x) I := fun r => by
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  have h3 : ∀ (r : ℝ) (c : ℂ), turnedBy (n x) (r * c) = r • turnedBy (n x) c := fun r c => by
    simp [turnedBy, mul_smul]
  show curvature he _ 0 j.succ x + curvature he _ (j + 1).succ (j + 2).succ x = _
  rw [hp.curvature_pairForm he hg hh, hp.curvature_pairForm he hg hh, h0]
  have h4 : turnedBy (n x) (-I * halfCovDeriv g h (w x) I) * frameDeriv e j.succ n x =
      turnedBy (n x) (halfCovDeriv g h (w x) I) * (s (j + 2) x • frameDeriv e (j + 1).succ n x -
        s (j + 1) x • frameDeriv e (j + 2).succ n x) := by
    rw [← turnedBy_mul_self (hp.mul_self x), mul_assoc, hp.snd_succ]
  have h5 : ∀ q : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), q⁆ = 0 := fun q => by
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
  simp only [hp.fst_zero, hp.fst_succ, hp.snd_zero, halfCovDeriv_smul, h2, h3, h1, h4, h5]
  simp [mul_sub]
  module

end FurtherProofs.PropertyP
