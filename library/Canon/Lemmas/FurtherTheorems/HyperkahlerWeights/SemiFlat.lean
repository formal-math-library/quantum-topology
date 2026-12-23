/-
Semi-flat Kähler metrics in complex dimension two: their Christoffel symbols and curvature, the flat
torus, and a metric on a half-space that is not flat; a Kähler metric of another kind.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.RozanskyWitten.TwoTorus

/-!
# Semi-flat metrics in complex dimension two

Let `φ` be a function of the real parts of the coordinates of `ℂ²` with positive definite Hessian
`(p, q; q, r)` of determinant `1`. The metric `p |dz₁|² + 2 q Re (dz₁ dz̄₂) + r |dz₂|²` is a
hyper-Kähler metric with the form `dz₁ ∧ dz₂`. This file has the computations behind the examples of
such metrics.

## Main definitions

* `SemiFlat.form p q r`: the metric at a point; `SemiFlat.turn p q r`: its second complex structure.
* `SemiFlat.IsSemiFlat p q r t s`: the functions `p`, `q`, `r` on a manifold are second derivatives
  of a function with third and fourth derivatives `t` and `s`.
* `SemiFlat.metric`: the metric on a manifold whose changes of coordinates are translations.
* `SemiFlat.halfSpace`: the half-space `Re z₂ > 0`, with the metric of `x² / (2 y) + y³ / 6`.
* `SemiFlat.bumpMetric`: the Kähler metric `exp |z₁|² |dz₁|² + |dz₂|²` of the plane, which is not of
  this kind.

## Main results

* `SemiFlat.IsSemiFlatAt.parallel`: the second complex structure is parallel.
* `SemiFlat.IsSemiFlatAt.curvature_eq`: the curvature of the metric.
-/

open Bundle Manifold Riemannian RozanskyWitten
open Complex (I)
open scoped Manifold ContDiff ComplexConjugate Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights.SemiFlat

/-! ### Forms and endomorphisms of the plane -/

/-- The form `dz₁ ∧ dz₂`. -/
def areaForm : Coord 2 [⋀^Fin 2]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((EuclideanSpace.proj (0 : Fin 2)).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ (Coord 2) ℂ (0 : Fin 1)
      (EuclideanSpace.proj (1 : Fin 2))))

/-- The value of `dz₁ ∧ dz₂`. -/
theorem areaForm_apply (u v : Coord 2) : areaForm ![u, v] = u 0 * v 1 - v 0 * u 1 := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring

/-- The form `dz₁ ∧ dz₂` is nondegenerate. -/
theorem eq_zero_of_areaForm (v : Coord 2) (hv : ∀ w, areaForm ![v, w] = 0) : v = 0 := by
  have h0 := hv (EuclideanSpace.single 1 1)
  have h1 := hv (EuclideanSpace.single 0 1)
  simp [areaForm_apply] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The real part of the `i`-th coordinate. -/
def reCoord (i : Fin 2) : Coord 2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj i : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- The conjugate of the `i`-th coordinate. -/
def conjCoord (i : Fin 2) : Coord 2 →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

/-- The bilinear form `(u, v) ↦ Re (uᵢ v̄ⱼ)`. -/
def entry (i j : Fin 2) : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).bilinearComp ((EuclideanSpace.proj i : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ)
    ((EuclideanSpace.proj j : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- The value of `Re (uᵢ v̄ⱼ)`. -/
theorem entry_apply (i j : Fin 2) (u v : Coord 2) :
    entry i j u v = (u i).re * (v j).re + (u i).im * (v j).im := by
  simp [entry, Complex.inner]
  ring

/-- The form `p |dz₁|² + 2 q Re (dz₁ dz̄₂) + r |dz₂|²`. -/
def form (p q r : ℝ) : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ :=
  p • entry 0 0 + q • (entry 0 1 + entry 1 0) + r • entry 1 1

/-- The form is the real part of a Hermitian form. -/
theorem form_apply (p q r : ℝ) (u v : Coord 2) :
    form p q r u v = ((p * u 0 + q * u 1) * conj (v 0) + (q * u 0 + r * u 1) * conj (v 1)).re := by
  simp [form, entry_apply]
  ring

/-- The form is symmetric. -/
theorem form_symm (p q r : ℝ) (u v : Coord 2) : form p q r u v = form p q r v u := by
  simp [form, entry_apply]
  ring

/-- Multiplication by `i` is an isometry of the form. -/
theorem form_I_smul (p q r : ℝ) (u v : Coord 2) :
    form p q r (I • u) (I • v) = form p q r u v := by
  simp [form, entry_apply]
  ring

/-- The form is positive definite if `p` and the determinant are positive. -/
theorem form_pos {p q r : ℝ} (hp : 0 < p) (hd : 0 < p * r - q ^ 2) {u : Coord 2} (hu : u ≠ 0) :
    0 < form p q r u u := by
  have h : p * form p q r u u = ((p * (u 0).re + q * (u 1).re) ^ 2 +
      (p * (u 0).im + q * (u 1).im) ^ 2) + (p * r - q ^ 2) * ((u 1).re ^ 2 + (u 1).im ^ 2) := by
    simp [form, entry_apply]
    ring
  refine (mul_pos_iff_of_pos_left hp).1 ?_
  rw [h]
  have hn : ∀ i, u i ≠ 0 → 0 < (u i).re ^ 2 + (u i).im ^ 2 := fun i hi => by
    have := Complex.normSq_pos.2 hi
    rw [Complex.normSq_apply] at this
    nlinarith
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := fun h0 => hu (PiLp.ext fun i => by fin_cases i <;> simp [h0, h1])
    simp only [h1, Complex.zero_re, Complex.zero_im]
    nlinarith [mul_pos (pow_pos hp 2) (hn 0 h0)]
  · have h2 := mul_pos hd (hn 1 h1)
    positivity

/-- The endomorphism that puts the conjugate of the `j`-th coordinate in the place `i`. -/
def conjEntry (i j : Fin 2) : Coord 2 →L[ℝ] Coord 2 :=
  (((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))).restrictScalars
    ℝ).comp (conjCoord j)

/-- The coordinates of a value of `conjEntry`. -/
theorem conjEntry_apply (i j k : Fin 2) (u : Coord 2) :
    conjEntry i j u k = if k = i then conj (u j) else 0 := by
  simp [conjEntry, conjCoord]

/-- The second complex structure of the form with coefficients `p`, `q`, `r`. -/
def turn (p q r : ℝ) : Coord 2 →L[ℝ] Coord 2 :=
  p • conjEntry 1 0 + q • (conjEntry 1 1 - conjEntry 0 0) - r • conjEntry 0 1

/-- The first coordinate of a value of `turn`. -/
theorem turn_apply_zero (p q r : ℝ) (u : Coord 2) :
    turn p q r u 0 = -(q * conj (u 0)) - r * conj (u 1) := by
  simp [turn, conjEntry_apply]

/-- The second coordinate of a value of `turn`. -/
theorem turn_apply_one (p q r : ℝ) (u : Coord 2) :
    turn p q r u 1 = p * conj (u 0) + q * conj (u 1) := by
  simp [turn, conjEntry_apply]

/-- The second complex structure anticommutes with `i`. -/
theorem turn_I_smul (p q r : ℝ) (v : Coord 2) : turn p q r (I • v) = -(I • turn p q r v) := by
  ext i
  fin_cases i
  · simp [turn_apply_zero]
    ring
  · simp [turn_apply_one]
    ring

/-- The second complex structure has square `-1` if the determinant is `1`. -/
theorem turn_turn {p q r : ℝ} (hd : p * r - q ^ 2 = 1) (v : Coord 2) :
    turn p q r (turn p q r v) = -v := by
  have hd' : (p * r - q ^ 2 : ℂ) = 1 := by exact_mod_cast congrArg (fun s : ℝ => (s : ℂ)) hd
  ext i
  fin_cases i
  · simp [turn_apply_zero, turn_apply_one]
    linear_combination (-(v 0)) * hd'
  · simp [turn_apply_zero, turn_apply_one]
    linear_combination (-(v 1)) * hd'

/-- The form `dz₁ ∧ dz₂` in terms of the metric and the second complex structure. -/
theorem areaForm_eq_form {p q r : ℝ} (hd : p * r - q ^ 2 = 1) (u v : Coord 2) :
    areaForm ![u, v] = form p q r (turn p q r u) v + I * form p q r (I • turn p q r u) v := by
  have hd' : (p * r - q ^ 2 : ℂ) = 1 := by exact_mod_cast congrArg (fun s : ℝ => (s : ℂ)) hd
  have h0 : p * turn p q r u 0 + q * turn p q r u 1 = -conj (u 1) := by
    rw [turn_apply_zero, turn_apply_one]
    linear_combination (-conj (u 1)) * hd'
  have h1 : q * turn p q r u 0 + r * turn p q r u 1 = conj (u 0) := by
    rw [turn_apply_zero, turn_apply_one]
    linear_combination conj (u 0) * hd'
  have h2 : ∀ c : ℂ, form p q r (c • turn p q r u) v =
      (c * (conj (u 0) * conj (v 1) - conj (u 1) * conj (v 0))).re := fun c => by
    have h4 : p * (c • turn p q r u) 0 + q * (c • turn p q r u) 1 = c * -conj (u 1) := by
      rw [← h0]
      simp
      ring
    have h5 : q * (c • turn p q r u) 0 + r * (c • turn p q r u) 1 = c * conj (u 0) := by
      rw [← h1]
      simp
      ring
    rw [form_apply, h4, h5]
    ring_nf
  have h3 := h2 1
  rw [one_smul] at h3
  rw [h2 I, h3, areaForm_apply]
  apply Complex.ext <;> simp <;> ring

/-- The second complex structure is an isometry. -/
theorem form_turn {p q r : ℝ} (hd : p * r - q ^ 2 = 1) (u v : Coord 2) :
    form p q r (turn p q r u) (turn p q r v) = form p q r u v := by
  have h := congrArg Complex.re (areaForm_eq_form hd u (turn p q r v))
  have h' := congrArg Complex.re (areaForm_eq_form hd (turn p q r v) u)
  rw [turn_turn hd] at h'
  have h1 : areaForm ![u, turn p q r v] = -areaForm ![turn p q r v, u] := by
    rw [areaForm_apply, areaForm_apply]
    ring
  rw [h1, Complex.neg_re, h'] at h
  simp at h
  rw [form_symm p q r u v]
  linarith

/-! ### Christoffel symbols and curvature at a point -/

/-- The bilinear map `(v, w) ↦ v_a w_b e_c`. -/
def basisMap (a b c : Fin 2) : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2 :=
  (EuclideanSpace.proj a).smulRight
    ((EuclideanSpace.proj b).smulRight (EuclideanSpace.single c (1 : ℂ)))

/-- The symmetric bilinear map with given coefficients. -/
def bilinear : (Fin 6 → ℝ) →L[ℝ] Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2 :=
  (2⁻¹ : ℝ) • ((ContinuousLinearMap.proj 0).smulRight (basisMap 0 0 0) +
    (ContinuousLinearMap.proj 1).smulRight (basisMap 0 0 1) +
    (ContinuousLinearMap.proj 2).smulRight (basisMap 0 1 0 + basisMap 1 0 0) +
    (ContinuousLinearMap.proj 3).smulRight (basisMap 0 1 1 + basisMap 1 0 1) +
    (ContinuousLinearMap.proj 4).smulRight (basisMap 1 1 0) +
    (ContinuousLinearMap.proj 5).smulRight (basisMap 1 1 1))

/-- The first coordinate of a value of `bilinear`. -/
theorem bilinear_apply_zero (m : Fin 6 → ℝ) (u v : Coord 2) : bilinear m u v 0 =
    (m 0 * (u 0 * v 0) + m 2 * (u 0 * v 1 + u 1 * v 0) + m 4 * (u 1 * v 1)) / 2 := by
  simp only [bilinear, basisMap, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, PiLp.smul_apply, PiLp.add_apply]
  simp
  ring

/-- The second coordinate of a value of `bilinear`. -/
theorem bilinear_apply_one (m : Fin 6 → ℝ) (u v : Coord 2) : bilinear m u v 1 =
    (m 1 * (u 0 * v 0) + m 3 * (u 0 * v 1 + u 1 * v 0) + m 5 * (u 1 * v 1)) / 2 := by
  simp only [bilinear, basisMap, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, PiLp.smul_apply, PiLp.add_apply]
  simp
  ring

/-- The coefficients of the Christoffel symbols of a metric whose coefficients `p`, `q`, `r` are the
second derivatives of a function with third derivatives `t`. -/
def coeff (p q r : ℝ) (t : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![r * t 0 - q * t 1, p * t 1 - q * t 0, r * t 1 - q * t 2, p * t 2 - q * t 1, r * t 2 - q * t 3,
    p * t 3 - q * t 2]

/-- The Christoffel symbols. -/
def gamma (p q r : ℝ) (t : Fin 4 → ℝ) : Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2 :=
  bilinear (coeff p q r t)

/-- The derivative of the Christoffel symbols along the real part of the first or second
coordinate. -/
def gammaDeriv (p q r : ℝ) (t : Fin 4 → ℝ) (s : Fin 5 → ℝ) :
    Fin 2 → Coord 2 →L[ℂ] Coord 2 →L[ℂ] Coord 2 :=
  ![bilinear (coeff (t 0) (t 1) (t 2) t + coeff p q r fun i => s i.castSucc),
    bilinear (coeff (t 1) (t 2) (t 3) t + coeff p q r fun i => s i.succ)]

/-- The first coordinate of the Christoffel symbols. -/
theorem gamma_apply_zero (p q r : ℝ) (t : Fin 4 → ℝ) (u v : Coord 2) :
    gamma p q r t u v 0 = ((r * t 0 - q * t 1) * (u 0 * v 0) +
      (r * t 1 - q * t 2) * (u 0 * v 1 + u 1 * v 0) + (r * t 2 - q * t 3) * (u 1 * v 1)) / 2 := by
  rw [gamma, bilinear_apply_zero]
  simp [coeff]

/-- The second coordinate of the Christoffel symbols. -/
theorem gamma_apply_one (p q r : ℝ) (t : Fin 4 → ℝ) (u v : Coord 2) :
    gamma p q r t u v 1 = ((p * t 1 - q * t 0) * (u 0 * v 0) +
      (p * t 2 - q * t 1) * (u 0 * v 1 + u 1 * v 0) + (p * t 3 - q * t 2) * (u 1 * v 1)) / 2 := by
  rw [gamma, bilinear_apply_one]
  simp [coeff]

/-- The curvature tensor. -/
def curvatureMap (p q r : ℝ) (t : Fin 4 → ℝ) (s : Fin 5 → ℝ) (u v w : Coord 2) : Coord 2 :=
  ((u 0).re • gammaDeriv p q r t s 0 v w + (u 1).re • gammaDeriv p q r t s 1 v w) -
    ((v 0).re • gammaDeriv p q r t s 0 u w + (v 1).re • gammaDeriv p q r t s 1 u w) +
    gamma p q r t u (gamma p q r t v w) - gamma p q r t v (gamma p q r t u w)

/-- The part of type `(1, 1)` of the curvature tensor. -/
theorem curvatureMap_oneOne (p q r : ℝ) (t : Fin 4 → ℝ) (s : Fin 5 → ℝ) (u v w : Coord 2) :
    let F : Coord 2 → Coord 2 → Coord 2 := fun a b => curvatureMap p q r t s a b w
    (4⁻¹ : ℂ) • (F u v + F (I • u) (I • v) + I • (F (I • u) v - F u (I • v))) =
      (2⁻¹ : ℂ) • (conj (u 0) • gammaDeriv p q r t s 0 v w +
        conj (u 1) • gammaDeriv p q r t s 1 v w) := by
  simp only [curvatureMap]
  ext i
  simp only [map_smul, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  have hc : ∀ j, conj (u j) = (u j).re - I * (u j).im := fun j => by
    apply Complex.ext <;> simp
  rw [hc, hc]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Near `z` the coefficients `p`, `q`, `r` are the second derivatives of a function of the real
parts of the coordinates with third derivatives `t` and, at `z`, fourth derivatives `s`, and the
determinant at `z` is `1`. -/
structure IsSemiFlatAt (p q r : Coord 2 → ℝ) (t : Coord 2 → Fin 4 → ℝ) (s : Fin 5 → ℝ)
    (z : Coord 2) : Prop where
  pos : 0 < p z
  det : p z * r z - q z ^ 2 = 1
  hp : HasFDerivAt p (t z 0 • reCoord 0 + t z 1 • reCoord 1) z
  hq : HasFDerivAt q (t z 1 • reCoord 0 + t z 2 • reCoord 1) z
  hr : HasFDerivAt r (t z 2 • reCoord 0 + t z 3 • reCoord 1) z
  ht : ∀ i : Fin 4, HasFDerivAt (fun z => t z i)
    (s i.castSucc • reCoord 0 + s i.succ • reCoord 1) z
  zero_left : p z * t z 2 + r z * t z 0 - 2 * q z * t z 1 = 0
  zero_right : p z * t z 3 + r z * t z 1 - 2 * q z * t z 2 = 0

namespace IsSemiFlatAt

variable {p q r : Coord 2 → ℝ} {t : Coord 2 → Fin 4 → ℝ} {s : Fin 5 → ℝ} {z : Coord 2}

/-- The determinant as a complex number. -/
theorem det_complex (h : IsSemiFlatAt p q r t s z) : (p z * r z - q z ^ 2 : ℂ) = 1 := by
  exact_mod_cast congrArg (fun a : ℝ => (a : ℂ)) h.det

/-- The condition depends on the functions near the point. -/
theorem congr {p' q' r' : Coord 2 → ℝ} {t' : Coord 2 → Fin 4 → ℝ} (h : IsSemiFlatAt p q r t s z)
    (hp : p' =ᶠ[𝓝 z] p) (hq : q' =ᶠ[𝓝 z] q) (hr : r' =ᶠ[𝓝 z] r) (ht : t' =ᶠ[𝓝 z] t) :
    IsSemiFlatAt p' q' r' t' s z where
  pos := hp.eq_of_nhds ▸ h.pos
  det := by rw [hp.eq_of_nhds, hq.eq_of_nhds, hr.eq_of_nhds, h.det]
  hp := ht.eq_of_nhds ▸ h.hp.congr_of_eventuallyEq hp
  hq := ht.eq_of_nhds ▸ h.hq.congr_of_eventuallyEq hq
  hr := ht.eq_of_nhds ▸ h.hr.congr_of_eventuallyEq hr
  ht i := (h.ht i).congr_of_eventuallyEq (ht.mono fun _ hw => congrFun hw i)
  zero_left := by rw [hp.eq_of_nhds, hq.eq_of_nhds, hr.eq_of_nhds, ht.eq_of_nhds, h.zero_left]
  zero_right := by rw [hp.eq_of_nhds, hq.eq_of_nhds, hr.eq_of_nhds, ht.eq_of_nhds, h.zero_right]

/-- The Christoffel symbols, lowered by the metric. -/
theorem form_gamma (h : IsSemiFlatAt p q r t s z) (u v w : Coord 2) :
    form (p z) (q z) (r z) (gamma (p z) (q z) (r z) (t z) u v) w =
      ((t z 0 * (u 0 * v 0) + t z 1 * (u 0 * v 1 + u 1 * v 0) + t z 2 * (u 1 * v 1)) * conj (w 0) +
        (t z 1 * (u 0 * v 0) + t z 2 * (u 0 * v 1 + u 1 * v 0) + t z 3 * (u 1 * v 1)) *
          conj (w 1)).re / 2 := by
  have h0 : p z * gamma (p z) (q z) (r z) (t z) u v 0 + q z * gamma (p z) (q z) (r z) (t z) u v 1 =
      (t z 0 * (u 0 * v 0) + t z 1 * (u 0 * v 1 + u 1 * v 0) + t z 2 * (u 1 * v 1)) / 2 := by
    rw [gamma_apply_zero, gamma_apply_one]
    linear_combination
      (t z 0 * (u 0 * v 0) + t z 1 * (u 0 * v 1 + u 1 * v 0) + t z 2 * (u 1 * v 1)) / 2 *
        h.det_complex
  have h1 : q z * gamma (p z) (q z) (r z) (t z) u v 0 + r z * gamma (p z) (q z) (r z) (t z) u v 1 =
      (t z 1 * (u 0 * v 0) + t z 2 * (u 0 * v 1 + u 1 * v 0) + t z 3 * (u 1 * v 1)) / 2 := by
    rw [gamma_apply_zero, gamma_apply_one]
    linear_combination
      (t z 1 * (u 0 * v 0) + t z 2 * (u 0 * v 1 + u 1 * v 0) + t z 3 * (u 1 * v 1)) / 2 *
        h.det_complex
  rw [form_apply, h0, h1]
  simp
  ring

/-- The Christoffel symbols of a semi-flat metric. -/
theorem christoffel_eq (h : IsSemiFlatAt p q r t s z) (u v : Coord 2) :
    christoffel (fun z => form (p z) (q z) (r z)) z u v = gamma (p z) (q z) (r z) (t z) u v := by
  refine christoffel_eq_of_compatible (Γ := fun u v => gamma (p z) (q z) (r z) (t z) u v)
    (fun z => form_symm _ _ _)
    (isInvertible_of_pos _ fun _ hu => form_pos h.pos (h.det ▸ one_pos) hu)
    (fun u v => ?_) (fun w u v => ?_) u v
  · ext i
    fin_cases i
    · simp [gamma_apply_zero]
      ring
    · simp [gamma_apply_one]
      ring
  · have hd : HasFDerivAt (fun z => form (p z) (q z) (r z)) _ z :=
      ((h.hp.smul_const (entry 0 0)).add (h.hq.smul_const (entry 0 1 + entry 1 0))).add
        (h.hr.smul_const (entry 1 1))
    rw [hd.fderiv, h.form_gamma, form_symm, h.form_gamma]
    simp [entry_apply, reCoord]
    ring

/-- The second complex structure of a semi-flat metric is parallel. -/
theorem parallel (h : IsSemiFlatAt p q r t s z) (u v : Coord 2) :
    fderiv ℝ (fun z => turn (p z) (q z) (r z)) z u v +
        gamma (p z) (q z) (r z) (t z) u (turn (p z) (q z) (r z) v) -
      turn (p z) (q z) (r z) (gamma (p z) (q z) (r z) (t z) u v) = 0 := by
  have hd := h.det_complex
  have hl : (p z * t z 2 + r z * t z 0 - 2 * q z * t z 1 : ℂ) = 0 := by
    exact_mod_cast congrArg (fun s : ℝ => (s : ℂ)) h.zero_left
  have hr : (p z * t z 3 + r z * t z 1 - 2 * q z * t z 2 : ℂ) = 0 := by
    exact_mod_cast congrArg (fun s : ℝ => (s : ℂ)) h.zero_right
  have hre : ∀ i, ((u i).re : ℂ) = (u i + conj (u i)) / 2 := fun i => Complex.re_eq_add_conj _
  have hf : HasFDerivAt (fun z => turn (p z) (q z) (r z)) _ z :=
    ((h.hp.smul_const _).add (h.hq.smul_const _)).sub (h.hr.smul_const _)
  rw [hf.fderiv]
  ext i
  fin_cases i
  · simp [conjEntry_apply, turn_apply_zero, turn_apply_one, gamma_apply_zero, gamma_apply_one,
      reCoord, hre, map_ofNat]
    linear_combination (-(q z * conj (v 0)) - r z * conj (v 1)) * (u 0 * hl + u 1 * hr) / 2 +
      ((t z 1 * conj (v 0) + t z 2 * conj (v 1)) * (u 0 + conj (u 0)) +
        (t z 2 * conj (v 0) + t z 3 * conj (v 1)) * (u 1 + conj (u 1))) * hd / 2
  · simp [conjEntry_apply, turn_apply_zero, turn_apply_one, gamma_apply_zero, gamma_apply_one,
      reCoord, hre, map_ofNat]
    linear_combination (p z * conj (v 0) + q z * conj (v 1)) * (u 0 * hl + u 1 * hr) / 2 -
      ((t z 0 * conj (v 0) + t z 1 * conj (v 1)) * (u 0 + conj (u 0)) +
        (t z 1 * conj (v 0) + t z 2 * conj (v 1)) * (u 1 + conj (u 1))) * hd / 2

/-- The derivatives of the coefficients of the Christoffel symbols. -/
theorem hasFDerivAt_coeff (h : IsSemiFlatAt p q r t s z) :
    HasFDerivAt (fun z => coeff (p z) (q z) (r z) (t z))
      ((reCoord 0).smulRight (coeff (t z 0) (t z 1) (t z 2) (t z) +
          coeff (p z) (q z) (r z) fun i => s i.castSucc) +
        (reCoord 1).smulRight (coeff (t z 1) (t z 2) (t z 3) (t z) +
          coeff (p z) (q z) (r z) fun i => s i.succ)) z := by
  have hc : ∀ (i j : Fin 4) {a b : Coord 2 → ℝ} {a' b' : Coord 2 →L[ℝ] ℝ}, HasFDerivAt a a' z →
      HasFDerivAt b b' z → HasFDerivAt (fun z => a z * t z i - b z * t z j) _ z :=
    fun i j a b a' b' ha hb => (ha.mul (h.ht i)).sub (hb.mul (h.ht j))
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine (hc 0 1 h.hr h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring
  · refine (hc 1 0 h.hp h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring
  · refine (hc 1 2 h.hr h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring
  · refine (hc 2 1 h.hp h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring
  · refine (hc 2 3 h.hr h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring
  · refine (hc 3 2 h.hp h.hq).congr_fderiv ?_
    ext u
    simp [coeff]
    ring

/-- The curvature tensor of a semi-flat metric. -/
theorem curvature_eq {s : Coord 2 → Fin 5 → ℝ} (h : ∀ᶠ w in 𝓝 z, IsSemiFlatAt p q r t (s w) w)
    (u v w : Coord 2) :
    curvature (fun z => form (p z) (q z) (r z)) z u v w =
      curvatureMap (p z) (q z) (r z) (t z) (s z) u v w := by
  have h0 := h.self_of_nhds
  have key : ∀ a b : Coord 2,
      fderiv ℝ (fun w => christoffel (fun z => form (p z) (q z) (r z)) w a b) z =
      (((reCoord 0).smulRight (gammaDeriv (p z) (q z) (r z) (t z) (s z) 0 a b) +
        (reCoord 1).smulRight (gammaDeriv (p z) (q z) (r z) (t z) (s z) 1 a b)) :
          Coord 2 →L[ℝ] Coord 2) := by
    intro a b
    have h1 : (fun w => christoffel (fun z => form (p z) (q z) (r z)) w a b) =ᶠ[𝓝 z]
        fun w => bilinear (coeff (p w) (q w) (r w) (t w)) a b :=
      h.mono fun w hw => hw.christoffel_eq a b
    let L : (Fin 6 → ℝ) →L[ℝ] Coord 2 := (((ContinuousLinearMap.apply ℂ (Coord 2) b).comp
      (ContinuousLinearMap.apply ℂ (Coord 2 →L[ℂ] Coord 2) a)).restrictScalars ℝ).comp bilinear
    have h2 : HasFDerivAt (fun w => L (coeff (p w) (q w) (r w) (t w))) _ z :=
      L.hasFDerivAt.comp z h0.hasFDerivAt_coeff
    have hL : ∀ m, L m = bilinear m a b := fun _ => rfl
    refine h1.fderiv_eq.trans (h2.fderiv.trans (ContinuousLinearMap.ext fun v => ?_))
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, hL, gammaDeriv]
    simp
  rw [curvature, key, key, h0.christoffel_eq, h0.christoffel_eq, h0.christoffel_eq,
    h0.christoffel_eq]
  simp [reCoord, curvatureMap]

end IsSemiFlatAt

/-- The curvature of a semi-flat metric, lowered with `dz₁ ∧ dz₂`. -/
def curvatureTensor (p q r : ℝ) (t : Fin 4 → ℝ) (s : Fin 5 → ℝ) :
    Coord 2 [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord 2) (CovariantTensor (Coord 2) 3) (0 : Fin 1)
    ((conjCoord 0).smulRight ((2⁻¹ : ℂ) • lowerIndex areaForm (gammaDeriv p q r t s 0)) +
      (conjCoord 1).smulRight ((2⁻¹ : ℂ) • lowerIndex areaForm (gammaDeriv p q r t s 1)))

/-- The values of the lowered curvature. -/
theorem curvatureTensor_apply (p q r : ℝ) (t : Fin 4 → ℝ) (s : Fin 5 → ℝ) (u : Coord 2)
    (a : Fin 3 → Coord 2) :
    curvatureTensor p q r t s (fun _ => u) a = areaForm ![a 0, (2⁻¹ : ℂ) •
      (conj (u 0) • gammaDeriv p q r t s 0 (a 1) (a 2) +
        conj (u 1) • gammaDeriv p q r t s 1 (a 1) (a 2))] := by
  have h : curvatureTensor p q r t s (fun _ => u) =
      conj (u 0) • ((2⁻¹ : ℂ) • lowerIndex areaForm (gammaDeriv p q r t s 0)) +
        conj (u 1) • ((2⁻¹ : ℂ) • lowerIndex areaForm (gammaDeriv p q r t s 1)) := rfl
  rw [h]
  show conj (u 0) * (2⁻¹ * lowerIndex areaForm (gammaDeriv p q r t s 0) a) +
    conj (u 1) * (2⁻¹ * lowerIndex areaForm (gammaDeriv p q r t s 1) a) = _
  rw [lowerIndex_apply, lowerIndex_apply, areaForm_apply, areaForm_apply, areaForm_apply]
  simp
  ring

/-! ### Manifolds whose changes of coordinates are translations -/

/-- The changes of coordinates of the manifold `X` are translations near every point. -/
def HasTranslationAtlas (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord 2) X] : Prop :=
  ∀ e ∈ atlas (Coord 2) X, ∀ e' ∈ atlas (Coord 2) X, ∀ x ∈ e.source, x ∈ e'.source →
    ∃ c, (e' ∘ e.symm) =ᶠ[𝓝 (e x)] fun z => z + c

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord 2) X]

/-- The changes of coordinates have derivative `1`. -/
theorem HasTranslationAtlas.fderiv_eq (hX : HasTranslationAtlas X)
    {e e' : OpenPartialHomeomorph X (Coord 2)} (he : e ∈ atlas (Coord 2) X)
    (he' : e' ∈ atlas (Coord 2) X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    fderiv ℝ (e' ∘ e.symm) (e x) = ContinuousLinearMap.id ℝ (Coord 2) := by
  obtain ⟨c, hc⟩ := hX e he e' he' x hx hx'
  rw [hc.fderiv_eq, fderiv_add_const]
  exact fderiv_fun_id

/-- A field of positive definite forms is a metric in coordinates. -/
theorem HasTranslationAtlas.isLocalMetric (hX : HasTranslationAtlas X)
    {G : X → Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ}
    (hs : ∀ e ∈ atlas (Coord 2) X, ContDiffOn ℝ ∞ (G ∘ e.symm) e.target)
    (hG : ∀ x u v, G x u v = G x v u) (hp : ∀ x u, u ≠ 0 → 0 < G x u u) :
    LocalModels.IsLocalMetric fun (e : OpenPartialHomeomorph X (Coord 2)) z => G (e.symm z) where
  contDiffOn := hs
  symm _ _ _ _ := hG _
  pos _ _ _ _ := hp _
  compat e he e' he' x hx hx' u v := by
    rw [hX.fderiv_eq he he' hx hx', e.left_inv hx, e'.left_inv hx']
    rfl

/-- The functions `p`, `q`, `r` on `X` are the second derivatives of a function of the real parts of
the coordinates with third and fourth derivatives `t` and `s` and Hessian determinant `1`. -/
structure IsSemiFlat (p q r : X → ℝ) (t : X → Fin 4 → ℝ) (s : X → Fin 5 → ℝ) : Prop where
  smooth_p : ∀ e ∈ atlas (Coord 2) X, ContDiffOn ℝ ∞ (p ∘ e.symm) e.target
  smooth_q : ∀ e ∈ atlas (Coord 2) X, ContDiffOn ℝ ∞ (q ∘ e.symm) e.target
  smooth_r : ∀ e ∈ atlas (Coord 2) X, ContDiffOn ℝ ∞ (r ∘ e.symm) e.target
  isSemiFlatAt : ∀ e ∈ atlas (Coord 2) X, ∀ z ∈ e.target,
    IsSemiFlatAt (p ∘ e.symm) (q ∘ e.symm) (r ∘ e.symm) (t ∘ e.symm) (s (e.symm z)) z

variable {p q r : X → ℝ} {t : X → Fin 4 → ℝ} {s : X → Fin 5 → ℝ}

namespace IsSemiFlat

/-- The condition at a point in the preferred chart. -/
theorem at_chartAt (h : IsSemiFlat p q r t s) (x : X) :
    IsSemiFlatAt (p ∘ (chartAt (Coord 2) x).symm) (q ∘ (chartAt (Coord 2) x).symm)
      (r ∘ (chartAt (Coord 2) x).symm) (t ∘ (chartAt (Coord 2) x).symm) (s x)
      (chartAt (Coord 2) x x) := by
  have := h.isSemiFlatAt _ (chart_mem_atlas (Coord 2) x) _ (mem_chart_target (Coord 2) x)
  rwa [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)] at this

/-- The first coefficient is positive. -/
theorem pos (h : IsSemiFlat p q r t s) (x : X) : 0 < p x := by
  simpa [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)] using (h.at_chartAt x).pos

/-- The determinant is `1`. -/
theorem det (h : IsSemiFlat p q r t s) (x : X) : p x * r x - q x ^ 2 = 1 := by
  simpa [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)] using (h.at_chartAt x).det

/-- The metric in coordinates. -/
theorem isLocalMetric (hX : HasTranslationAtlas X) (h : IsSemiFlat p q r t s) :
    LocalModels.IsLocalMetric fun (e : OpenPartialHomeomorph X (Coord 2)) z =>
      form (p (e.symm z)) (q (e.symm z)) (r (e.symm z)) :=
  hX.isLocalMetric (G := fun x => form (p x) (q x) (r x))
    (fun e he => (((h.smooth_p e he).smul contDiffOn_const).add
      ((h.smooth_q e he).smul contDiffOn_const)).add ((h.smooth_r e he).smul contDiffOn_const))
    (fun _ _ _ => form_symm _ _ _ _ _)
    fun x _ hu => form_pos (h.pos x) (h.det x ▸ one_pos) hu

end IsSemiFlat

variable [IsManifold 𝓘(ℂ, Coord 2) ω X]

/-- The changes of coordinates of tangent vectors are trivial. -/
theorem HasTranslationAtlas.tangentCoordChange_eq (hX : HasTranslationAtlas X) {x y z : X}
    (hx : z ∈ (chartAt (Coord 2) x).source) (hy : z ∈ (chartAt (Coord 2) y).source) :
    tangentCoordChange 𝓘(ℝ, Coord 2) x y z = ContinuousLinearMap.id ℝ (Coord 2) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt, mfld_simps, fderivWithin_univ]
  exact hX.fderiv_eq (chart_mem_atlas _ _) (chart_mem_atlas _ _) hx hy

/-- A field of endomorphisms in the coordinates of the chart at `x` is the field itself. -/
theorem HasTranslationAtlas.endomorphism_eventuallyEq (hX : HasTranslationAtlas X)
    (A : X → Coord 2 →L[ℝ] Coord 2) (x : X) :
    (fun z =>
      let y := (chartAt (Coord 2) x).symm z
      (tangentCoordChange 𝓘(ℝ, Coord 2) y x y).comp
        ((A y).comp (tangentCoordChange 𝓘(ℝ, Coord 2) x y y))) =ᶠ[𝓝 (chartAt (Coord 2) x x)]
      fun z => A ((chartAt (Coord 2) x).symm z) := by
  refine Filter.eventually_of_mem
    ((chartAt (Coord 2) x).open_target.mem_nhds (mem_chart_target (Coord 2) x)) fun z hz => ?_
  have h := (chartAt (Coord 2) x).map_target hz
  simp only
  rw [hX.tangentCoordChange_eq (mem_chart_source _ _) h,
    hX.tangentCoordChange_eq h (mem_chart_source _ _)]
  rfl

/-- A field of endomorphisms that is smooth in coordinates is smooth. -/
theorem HasTranslationAtlas.contMDiff_endomorphism (hX : HasTranslationAtlas X)
    {A : X → Coord 2 →L[ℝ] Coord 2}
    (hA : ∀ e ∈ atlas (Coord 2) X, ContDiffOn ℝ ∞ (A ∘ e.symm) e.target) :
    ContMDiff 𝓘(ℝ, Coord 2) (𝓘(ℝ, Coord 2).prod 𝓘(ℝ, Coord 2 →L[ℝ] Coord 2)) ∞ fun x : X =>
      TotalSpace.mk' (E := fun x : X =>
        TangentSpace 𝓘(ℝ, Coord 2) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord 2) x)
        (Coord 2 →L[ℝ] Coord 2) x (A x) := by
  intro x₀
  refine (Bundle.contMDiffAt_section x₀).2 ?_
  have h1 : ContMDiffAt 𝓘(ℝ, Coord 2) 𝓘(ℝ, Coord 2 →L[ℝ] Coord 2) ∞ A x₀ := by
    have hc : ContMDiffAt 𝓘(ℝ, Coord 2) 𝓘(ℝ, Coord 2) ∞ (chartAt (Coord 2) x₀) x₀ :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
        (mem_chart_source (Coord 2) x₀)
    have h2 : ContDiffAt ℝ ∞ (A ∘ (chartAt (Coord 2) x₀).symm) (chartAt (Coord 2) x₀ x₀) :=
      (hA _ (chart_mem_atlas _ _)).contDiffAt
        ((chartAt (Coord 2) x₀).open_target.mem_nhds (mem_chart_target (Coord 2) x₀))
    refine (h2.contMDiffAt.comp x₀ hc).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Coord 2) x₀).open_source.mem_nhds (mem_chart_source (Coord 2) x₀)]
      with y hy
    simp [(chartAt (Coord 2) x₀).left_inv hy]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Coord 2) x₀).open_source.mem_nhds (mem_chart_source (Coord 2) x₀)]
    with y hy
  have h2 : ∀ a b : X, y ∈ (chartAt (Coord 2) a).source → y ∈ (chartAt (Coord 2) b).source →
      (tangentBundleCore 𝓘(ℝ, Coord 2) X).coordChange (achart (Coord 2) a) (achart (Coord 2) b) y =
        ContinuousLinearMap.id ℝ (Coord 2) := fun a b ha hb => hX.tangentCoordChange_eq ha hb
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates]
  rw [TangentBundle.symmL_trivializationAt_eq_core hy,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
    h2 _ _ hy (mem_chart_source _ _), h2 _ _ (mem_chart_source _ _) hy]
  rfl

/-- The metric `p |dz₁|² + 2 q Re (dz₁ dz̄₂) + r |dz₂|²` on `X`. -/
def metric (hX : HasTranslationAtlas X) (h : IsSemiFlat p q r t s) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Coord 2) ∞ (Coord 2)
      fun x : X => TangentSpace 𝓘(ℝ, Coord 2) x :=
  LocalModels.metric (h.isLocalMetric hX)

variable (hX : HasTranslationAtlas X) (h : IsSemiFlat p q r t s)

/-- The metric at a point. -/
theorem metric_apply (x : X) (u v : Coord 2) :
    (metric hX h).inner x u v = form (p x) (q x) (r x) u v := by
  show form (p ((chartAt (Coord 2) x).symm (chartAt (Coord 2) x x)))
    (q ((chartAt (Coord 2) x).symm (chartAt (Coord 2) x x)))
    (r ((chartAt (Coord 2) x).symm (chartAt (Coord 2) x x))) u v = _
  rw [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)]

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The metric in the coordinates of a chart. -/
theorem chartMetric_metric (x : X) :
    chartMetric (metric hX h).inner (chartAt (Coord 2) x) =ᶠ[𝓝 (chartAt (Coord 2) x x)] fun z =>
      form ((p ∘ (chartAt (Coord 2) x).symm) z) ((q ∘ (chartAt (Coord 2) x).symm) z)
        ((r ∘ (chartAt (Coord 2) x).symm) z) :=
  Filter.eventually_of_mem
    ((chartAt (Coord 2) x).open_target.mem_nhds (mem_chart_target (Coord 2) x))
    fun _ hz => (h.isLocalMetric hX).chartMetric_metric (chart_mem_atlas (Coord 2) x) hz

/-- The Christoffel symbols of the metric at the centre of a chart. -/
theorem christoffel_metric (x : X) (u v : Coord 2) :
    christoffel (chartMetric (metric hX h).inner (chartAt (Coord 2) x)) (chartAt (Coord 2) x x)
      u v = gamma (p x) (q x) (r x) (t x) u v := by
  rw [LocalModels.christoffel_congr (chartMetric_metric hX h x), (h.at_chartAt x).christoffel_eq]
  simp [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)]

/-- The curvature tensor of the metric. -/
theorem curvature_metric (x : X) (u v w : Coord 2) :
    curvature (chartMetric (metric hX h).inner (chartAt (Coord 2) x)) (chartAt (Coord 2) x x) u v
      w = curvatureMap (p x) (q x) (r x) (t x) (s x) u v w := by
  have hev : ∀ᶠ w in 𝓝 (chartAt (Coord 2) x x), IsSemiFlatAt (p ∘ (chartAt (Coord 2) x).symm)
      (q ∘ (chartAt (Coord 2) x).symm) (r ∘ (chartAt (Coord 2) x).symm)
      (t ∘ (chartAt (Coord 2) x).symm) ((s ∘ (chartAt (Coord 2) x).symm) w) w :=
    Filter.eventually_of_mem
      ((chartAt (Coord 2) x).open_target.mem_nhds (mem_chart_target (Coord 2) x))
      fun z hz => h.isSemiFlatAt _ (chart_mem_atlas (Coord 2) x) z hz
  rw [LocalModels.curvature_congr (chartMetric_metric hX h x), IsSemiFlatAt.curvature_eq hev]
  simp [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)]

/-- The part of type `(1, 1)` of the curvature of the metric, lowered with `dz₁ ∧ dz₂`. -/
theorem curvature_metric_oneOne (x : X) (u : Coord 2) (a : Fin 3 → Coord 2) :
    let F : Coord 2 → Coord 2 → Coord 2 := fun v w =>
      curvature (chartMetric (metric hX h).inner (chartAt (Coord 2) x)) (chartAt (Coord 2) x x) v w
        (a 2)
    areaForm ![a 0, (4⁻¹ : ℂ) •
        (F u (a 1) + F (I • u) (I • a 1) + I • (F (I • u) (a 1) - F u (I • a 1)))] =
      curvatureTensor (p x) (q x) (r x) (t x) (s x) (fun _ => u) a := by
  simp only [curvature_metric]
  rw [curvatureMap_oneOne, curvatureTensor_apply]

/-! ### The flat torus -/

/-- The changes of coordinates of a complex torus are translations. -/
theorem hasTranslationAtlas_torus : HasTranslationAtlas TwoTorus := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x hx hx'
  have ha : x ∈ (chartAt (Coord 2) a).source := hx
  have hb : x ∈ (chartAt (Coord 2) b).source := hx'
  have hz : chartAt (Coord 2) a x ∈ chartOverlap a b := by
    refine ⟨by simpa using (chartAt (Coord 2) a).map_source ha, ?_⟩
    simpa [(chartAt (Coord 2) a).left_inv ha] using hb
  obtain ⟨c, hc⟩ := TwoTorus.chartChange_eventuallyEq hz
  exact ⟨c, hc⟩

/-- The coefficients of the metric `|dz₁|² + |dz₂|²` on a torus. -/
theorem isSemiFlat_torus :
    IsSemiFlat (X := TwoTorus) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) fun _ => 0 where
  smooth_p _ _ := contDiffOn_const
  smooth_q _ _ := contDiffOn_const
  smooth_r _ _ := contDiffOn_const
  isSemiFlatAt _ _ z _ :=
    { pos := one_pos
      det := by simp
      hp := (hasFDerivAt_const (1 : ℝ) z).congr_fderiv (by simp)
      hq := (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (by simp)
      hr := (hasFDerivAt_const (1 : ℝ) z).congr_fderiv (by simp)
      ht := fun _ => (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (by simp)
      zero_left := by simp
      zero_right := by simp }

/-- The torus is flat. -/
theorem curvatureTensor_torus : curvatureTensor 1 0 1 0 0 = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun a => ?_
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv, curvatureTensor_apply, areaForm_apply]
  simp [gammaDeriv, bilinear_apply_zero, bilinear_apply_one, coeff]

/-! ### A metric on a half-space -/

/-- The charts of an open subset of `ℂ²` are the inclusion. -/
theorem chart_eq_of_opens {U : TopologicalSpace.Opens (Coord 2)}
    {e : OpenPartialHomeomorph U (Coord 2)} (he : e ∈ atlas (Coord 2) U) :
    (∀ x : U, e x = x) ∧ ∀ z ∈ e.target, ((e.symm z : U) : Coord 2) = z ∧ z ∈ U := by
  by_cases hU : Nonempty U
  · obtain ⟨y, rfl⟩ := TopologicalSpace.Opens.chart_eq' hU he
    refine ⟨fun x => rfl, fun z hz => ?_⟩
    have h1 : ((((chartAt (Coord 2) (y : Coord 2)).subtypeRestr hU).symm z : U) : Coord 2) = z :=
      ((chartAt (Coord 2) (y : Coord 2)).subtypeRestr hU).right_inv hz
    exact ⟨h1, h1 ▸ (((chartAt (Coord 2) (y : Coord 2)).subtypeRestr hU).symm z).2⟩
  · exact ⟨fun x => (hU ⟨x⟩).elim, fun z _ => (hU ⟨e.symm z⟩).elim⟩

/-- The changes of coordinates of an open subset of `ℂ²` are trivial. -/
theorem hasTranslationAtlas_opens (U : TopologicalSpace.Opens (Coord 2)) :
    HasTranslationAtlas U := by
  intro e he e' he' x hx _
  refine ⟨0, Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hx)) fun z hz => ?_⟩
  rw [Function.comp_apply, (chart_eq_of_opens he').1, ((chart_eq_of_opens he).2 z hz).1]
  exact (add_zero z).symm

/-- The half-space `Re z₂ > 0`. -/
def halfSpace : TopologicalSpace.Opens (Coord 2) :=
  ⟨{z | 0 < (z 1).re}, isOpen_lt continuous_const (reCoord 1).continuous⟩

/-- The second derivative in `x` of `x² / (2 y) + y³ / 6`, for `x = Re z₁` and `y = Re z₂`. -/
def halfSpaceP (z : Coord 2) : ℝ := (reCoord 1 z)⁻¹

/-- The mixed second derivative of `x² / (2 y) + y³ / 6`. -/
def halfSpaceQ (z : Coord 2) : ℝ := -(reCoord 0 z * (reCoord 1 z)⁻¹ ^ 2)

/-- The second derivative in `y` of `x² / (2 y) + y³ / 6`. -/
def halfSpaceR (z : Coord 2) : ℝ := reCoord 0 z ^ 2 * (reCoord 1 z)⁻¹ ^ 3 + reCoord 1 z

/-- The third derivatives of `x² / (2 y) + y³ / 6`. -/
def third (z : Coord 2) : Fin 4 → ℝ :=
  ![0, -(reCoord 1 z)⁻¹ ^ 2, 2 * reCoord 0 z * (reCoord 1 z)⁻¹ ^ 3,
    1 - 3 * reCoord 0 z ^ 2 * (reCoord 1 z)⁻¹ ^ 4]

/-- The fourth derivatives of `x² / (2 y) + y³ / 6`. -/
def fourth (z : Coord 2) : Fin 5 → ℝ :=
  ![0, 0, 2 * (reCoord 1 z)⁻¹ ^ 3, -(6 * reCoord 0 z * (reCoord 1 z)⁻¹ ^ 4),
    12 * reCoord 0 z ^ 2 * (reCoord 1 z)⁻¹ ^ 5]

/-- The derivatives of `x² / (2 y) + y³ / 6`. -/
theorem isSemiFlatAt_halfSpace {z : Coord 2} (hz : 0 < reCoord 1 z) :
    IsSemiFlatAt halfSpaceP halfSpaceQ halfSpaceR third (fourth z) z := by
  have h1 : HasFDerivAt (fun z => (reCoord 1 z)⁻¹) _ z :=
    (hasDerivAt_inv hz.ne').comp_hasFDerivAt z (reCoord 1).hasFDerivAt
  have h0 : HasFDerivAt (fun z => reCoord 0 z) _ z := (reCoord 0).hasFDerivAt
  constructor
  · exact inv_pos.2 hz
  · simp only [halfSpaceP, halfSpaceQ, halfSpaceR]
    field_simp
    ring
  · refine h1.congr_fderiv ?_
    ext u
    simp [third]
  · refine (h0.mul (h1.pow 2)).neg.congr_fderiv ?_
    ext u
    simp [third]
    field_simp
  · refine (((h0.pow 2).mul (h1.pow 3)).add (reCoord 1).hasFDerivAt).congr_fderiv ?_
    ext u
    simp [third]
    field_simp
    ring
  · intro i
    fin_cases i
    · refine (hasFDerivAt_const (0 : ℝ) z).congr_fderiv ?_
      ext u
      simp [fourth]
    · refine (h1.pow 2).neg.congr_fderiv ?_
      ext u
      simp [fourth]
      field_simp
    · refine ((h0.const_mul 2).mul (h1.pow 3)).congr_fderiv ?_
      ext u
      simp [fourth]
      field_simp
      ring
    · refine (((h0.pow 2).const_mul 3).mul (h1.pow 4)).const_sub 1 |>.congr_fderiv ?_
      ext u
      simp [fourth]
      field_simp
      ring
  · simp [third, halfSpaceP, halfSpaceQ, halfSpaceR]
    field_simp
    ring
  · simp [third, halfSpaceP, halfSpaceQ, halfSpaceR]
    field_simp
    ring

/-- The metric of `x² / (2 y) + y³ / 6` on the half-space. -/
theorem isSemiFlat_halfSpace : IsSemiFlat (X := halfSpace) (fun x => halfSpaceP x)
    (fun x => halfSpaceQ x) (fun x => halfSpaceR x) (fun x => third x) fun x => fourth x := by
  have hi : ContDiffOn ℝ ∞ (fun z => (reCoord 1 z)⁻¹) (halfSpace : Set (Coord 2)) :=
    (reCoord 1).contDiff.contDiffOn.inv fun z hz => ne_of_gt hz
  have h0 : ContDiffOn ℝ ∞ (fun z => reCoord 0 z) (halfSpace : Set (Coord 2)) :=
    (reCoord 0).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z => reCoord 1 z) (halfSpace : Set (Coord 2)) :=
    (reCoord 1).contDiff.contDiffOn
  have key : ∀ {F : Type} (f : Coord 2 → F) {e : OpenPartialHomeomorph halfSpace (Coord 2)},
      e ∈ atlas (Coord 2) halfSpace → ∀ z ∈ e.target,
        ((fun x : halfSpace => f x) ∘ e.symm) z = f z :=
    fun f e he z hz => congrArg f ((chart_eq_of_opens he).2 z hz).1
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he z hz => ?_⟩
  · exact (hi.mono fun z hz => ((chart_eq_of_opens he).2 z hz).2).congr (key halfSpaceP he)
  · exact ((h0.mul (hi.pow 2)).neg.mono fun z hz => ((chart_eq_of_opens he).2 z hz).2).congr
      (key halfSpaceQ he)
  · exact ((((h0.pow 2).mul (hi.pow 3)).add h1).mono
      fun z hz => ((chart_eq_of_opens he).2 z hz).2).congr (key halfSpaceR he)
  · have hev : ∀ {F : Type} (f : Coord 2 → F), ((fun x : halfSpace => f x) ∘ e.symm) =ᶠ[𝓝 z] f :=
      fun f => Filter.eventually_of_mem (e.open_target.mem_nhds hz) (key f he)
    have h2 := isSemiFlatAt_halfSpace (z := z) ((chart_eq_of_opens he).2 z hz).2
    rw [((chart_eq_of_opens he).2 z hz).1]
    exact h2.congr (hev halfSpaceP) (hev halfSpaceQ) (hev halfSpaceR) (hev third)

/-- The point `(0, 1)` of the half-space. -/
def basePoint : halfSpace := ⟨!₂[0, 1], by show 0 < (_ : ℝ); simp⟩

/-- The curvature of the metric of the half-space at the point `(0, 1)`. -/
theorem curvatureTensor_basePoint (u a b c : Coord 2) :
    curvatureTensor (halfSpaceP basePoint) (halfSpaceQ basePoint) (halfSpaceR basePoint)
      (third basePoint) (fourth basePoint) (fun _ => u) ![a, b, c] =
        (conj (u 0) *
            (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0 - 3 * (a 1 * b 1 * c 1)) +
          conj (u 1) * (3 * (a 0 * b 0 * c 0) -
            (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0))) / 4 := by
  rw [curvatureTensor_apply, areaForm_apply]
  simp [gammaDeriv, bilinear_apply_zero, bilinear_apply_one, coeff, halfSpaceP, halfSpaceQ,
    halfSpaceR, third, fourth, basePoint, reCoord]
  ring

/-! ### A Kähler metric that is not Ricci flat -/

/-- The function `exp |z₁|²`. -/
def bump (z : Coord 2) : ℝ := Real.exp ((z 0).re ^ 2 + (z 0).im ^ 2)

/-- The function `exp |z₁|²` is positive. -/
theorem bump_pos (z : Coord 2) : 0 < bump z := Real.exp_pos _

/-- The imaginary part of the `i`-th coordinate. -/
def imCoord (i : Fin 2) : Coord 2 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj i : Coord 2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- The derivative of `exp |z₁|²`. -/
theorem hasFDerivAt_bump (z : Coord 2) : HasFDerivAt bump
    ((2 * bump z) • ((z 0).re • reCoord 0 + (z 0).im • imCoord 0)) z := by
  have h := (((reCoord 0).hasFDerivAt (x := z)).pow 2).add
    (((imCoord 0).hasFDerivAt (x := z)).pow 2)
  refine h.exp.congr_fderiv ?_
  ext u
  simp [bump, reCoord, imCoord]
  ring

/-- The plane `ℂ²` as an open subset of itself. -/
def plane : TopologicalSpace.Opens (Coord 2) := ⊤

/-- The form `exp |z₁|² |dz₁|² + |dz₂|²`. -/
def bumpForm (x : plane) : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ := form (bump x) 0 1

/-- The form `exp |z₁|² |dz₁|² + |dz₂|²` is a metric in coordinates. -/
theorem isLocalMetric_bump : LocalModels.IsLocalMetric
    fun (e : OpenPartialHomeomorph plane (Coord 2)) z => bumpForm (e.symm z) := by
  refine (hasTranslationAtlas_opens plane).isLocalMetric (G := bumpForm) (fun e he => ?_)
    (fun _ => form_symm _ _ _) fun x u hu => form_pos (bump_pos x) (by simpa using bump_pos x) hu
  have h : ContDiff ℝ ∞ fun z => form (bump z) 0 1 := by
    have h1 : ContDiff ℝ ∞ bump :=
      (((reCoord 0).contDiff.pow 2).add ((imCoord 0).contDiff.pow 2)).exp
    exact ((h1.smul contDiff_const).add contDiff_const).add contDiff_const
  exact h.contDiffOn.congr fun z hz => congrArg (fun z => form (bump z) 0 1)
    ((chart_eq_of_opens he).2 z hz).1

/-- The Kähler metric `exp |z₁|² |dz₁|² + |dz₂|²` of the plane. -/
def bumpMetric : ContMDiffRiemannianMetric 𝓘(ℝ, Coord 2) ∞ (Coord 2)
    fun x : plane => TangentSpace 𝓘(ℝ, Coord 2) x :=
  LocalModels.metric isLocalMetric_bump

/-- The metric at a point. -/
theorem bumpMetric_apply (x : plane) (u v : Coord 2) :
    bumpMetric.inner x u v = form (bump x) 0 1 u v := by
  show bumpForm ((chartAt (Coord 2) x).symm (chartAt (Coord 2) x x)) u v = _
  rw [(chartAt (Coord 2) x).left_inv (mem_chart_source (Coord 2) x)]
  rfl

/-- The Christoffel symbols of `exp |z₁|² |dz₁|² + |dz₂|²` in coordinates. -/
theorem christoffel_bumpForm (z u v : Coord 2) :
    christoffel (fun z => form (bump z) 0 1) z u v = conj (z 0) • basisMap 0 0 0 u v := by
  have hi : (form (bump z) 0 1).IsInvertible :=
    isInvertible_of_pos _ fun _ hu => form_pos (bump_pos z) (by simpa using bump_pos z) hu
  refine christoffel_eq_of_compatible (g := fun z => form (bump z) 0 1)
    (Γ := fun u v => conj (z 0) • basisMap 0 0 0 u v) (fun z u v => form_symm (bump z) 0 1 u v) hi
    (fun u v => ?_) (fun w u v => ?_) u v
  · simp [basisMap, smul_comm (u 0)]
  · have hd : HasFDerivAt (fun z => form (bump z) 0 1) _ z :=
      (((hasFDerivAt_bump z).smul_const (entry 0 0)).add_const _).add_const _
    rw [hd.fderiv]
    simp [entry_apply, form, basisMap, reCoord, imCoord]
    ring

/-- The metric `exp |z₁|² |dz₁|² + |dz₂|²` in the coordinates of a chart. -/
theorem chartMetric_bumpMetric (x : plane) :
    chartMetric bumpMetric.inner (chartAt (Coord 2) x) =ᶠ[𝓝 (chartAt (Coord 2) x x)]
      fun z => form (bump z) 0 1 :=
  Filter.eventually_of_mem
    ((chartAt (Coord 2) x).open_target.mem_nhds (mem_chart_target (Coord 2) x)) fun z hz =>
      (isLocalMetric_bump.chartMetric_metric (chart_mem_atlas (Coord 2) x) hz).trans
        (congrArg (fun z => form (bump z) 0 1)
          ((chart_eq_of_opens (chart_mem_atlas (Coord 2) x)).2 z hz).1)

/-- The Christoffel symbols of the metric `exp |z₁|² |dz₁|² + |dz₂|²` at the centre of a chart. -/
theorem christoffel_bumpMetric (x : plane) (u v : Coord 2) :
    christoffel (chartMetric bumpMetric.inner (chartAt (Coord 2) x)) (chartAt (Coord 2) x x) u v =
      conj ((x : Coord 2) 0) • basisMap 0 0 0 u v := by
  rw [LocalModels.christoffel_congr (chartMetric_bumpMetric x),
    (chart_eq_of_opens (chart_mem_atlas (Coord 2) x)).1, christoffel_bumpForm]

/-- The curvature of the metric `exp |z₁|² |dz₁|² + |dz₂|²`. -/
theorem curvature_bumpMetric (x : plane) (u v w : Coord 2) :
    curvature (chartMetric bumpMetric.inner (chartAt (Coord 2) x)) (chartAt (Coord 2) x x) u v w =
      conj (u 0) • basisMap 0 0 0 v w - conj (v 0) • basisMap 0 0 0 u w := by
  have h : ∀ z a b : Coord 2, HasFDerivAt (fun z : Coord 2 => conj (z 0) • basisMap 0 0 0 a b)
      ((conjCoord 0).smulRight (basisMap 0 0 0 a b)) z := fun z a b =>
    (conjCoord 0).hasFDerivAt.smul_const _
  rw [LocalModels.curvature_congr (chartMetric_bumpMetric x)]
  simp only [curvature, christoffel_bumpForm, (h _ _ _).fderiv]
  ext i
  simp [basisMap, conjCoord]
  ring_nf

end FurtherTheorems.HyperkahlerWeights.SemiFlat
