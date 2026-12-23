/-
A chart of a round sphere through the points `(0, ±1, 0)` which is defined on all of `ℝ³` and
fixes the unit circle of the plane `z = 0`.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# A global chart of a round splitting sphere

For `R ≥ 4` let `S_R` be the round sphere of `ℝ³` with centre `(-R, 0, 0)` through the two points
`(0, ±1, 0)`; its radius is `√(R² + 1)`.  The plane `x = 0` splits a knot in sum position at these
two points, and for large `R` the sphere `S_R` splits it in the same way.  This file gives a chart
of `S_R` that is defined on all of `ℝ³`: a smooth injective map `τ` of `ℝ³` into itself with
positive Jacobian determinant which carries the plane `x = 0` into `S_R`, the half-space `x < 0`
into the open ball bounded by `S_R`, and which fixes every point of the unit circle of the plane
`z = 0`.

The chart is the inverse of the shear `(x, y, z) ↦ (x + (x² + y² + z² - 1) / (2 R), y, z)`, which
is the identity on the unit sphere, composed with a product map of `ℝ³` onto an open box, the
identity on `[-5/4, 5/4]³` (from `SmoothReparam.exists_clamp`).

## Main results

* `Knot.det_fderiv_triangular`: the Jacobian determinant of `q ↦ (f q, g q₁, h q₂)`.
* `Knot.exists_roundChart`: the chart of the sphere `S_R`.
-/

open scoped ContDiff

namespace Knot

/-- The Jacobian determinant of a map `q ↦ (f q, g q₁, h q₂)` of `ℝ³`, whose second and third
components only depend on the second and third coordinates: it is the product of the derivative of
`f` in the direction of the first coordinate with the derivatives of `g` and `h`. -/
theorem det_fderiv_triangular {f : EuclideanSpace ℝ (Fin 3) → ℝ} {g h : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g (p 1)) (hh : DifferentiableAt ℝ h (p 2)) :
    (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
        (!₂[f q, g (q 1), h (q 2)] : EuclideanSpace ℝ (Fin 3))) p).det =
      fderiv ℝ f p (EuclideanSpace.single 0 1) * deriv g (p 1) * deriv h (p 2) := by
  set J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => !₂[f q, g (q 1), h (q 2)] with hJ
  have hp1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have c0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => J q 0) (fderiv ℝ f p) p :=
    hf.hasFDerivAt
  have c1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => J q 1)
      (deriv g (p 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    hg.hasDerivAt.comp_hasFDerivAt p hp1
  have c2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => J q 2)
      (deriv h (p 2) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    hh.hasDerivAt.comp_hasFDerivAt p hp2
  have hdiff : DifferentiableAt ℝ J p := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact c0.differentiableAt
    · exact c1.differentiableAt
    · exact c2.differentiableAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => J q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ J p)) p :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hdiff.hasFDerivAt
  have e0 : ∀ v, fderiv ℝ J p v 0 = fderiv ℝ f p v := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 0).unique c0)
  have e1 : ∀ v, fderiv ℝ J p v 1 = deriv g (p 1) * v 1 := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 1).unique c1)
  have e2 : ∀ v, fderiv ℝ J p v 2 = deriv h (p 2) * v 2 := fun v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hc 2).unique c2)
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, e0, e1, e2]
  simp

/-- The map `p ↦ (-R + √(R² + 1 + 2 R a(p₀) - a(p₁)² - a(p₂)²), a(p₁), a(p₂))` of `ℝ³`.  For a
smooth increasing profile `a` that is the identity on `[-5/4, 5/4]` with values in `(-3/2, 3/2)`
and for `R ≥ 4` it is a chart of the round sphere with
centre `(-R, 0, 0)` and radius `√(R² + 1)`. -/
noncomputable def roundChart (a : ℝ → ℝ) (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2), a (p 1), a (p 2)]

section RoundChart

variable {a : ℝ → ℝ} {R : ℝ}

/-- The quantity under the square root in `Knot.roundChart` is positive. -/
theorem roundChart_radicand_pos (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R)
    (p : EuclideanSpace ℝ (Fin 3)) :
    0 < R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2 := by
  have h0 := abs_lt.1 (hb (p 0))
  have h1 := abs_lt.1 (hb (p 1))
  have h2 := abs_lt.1 (hb (p 2))
  have h1' : a (p 1) ^ 2 < 9 / 4 := by nlinarith [h1.1, h1.2]
  have h2' : a (p 2) ^ 2 < 9 / 4 := by nlinarith [h2.1, h2.2]
  nlinarith [h0.1, h0.2]

/-- The first component of `Knot.roundChart` is smooth. -/
theorem contDiff_roundChart_zero (ha : ContDiff ℝ ∞ a) (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2) := by
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => a (v k) := fun k =>
    ha.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hrad : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2 :=
    ((contDiff_const.add (contDiff_const.mul (hp 0))).sub ((hp 1).pow 2)).sub ((hp 2).pow 2)
  exact contDiff_const.add (hrad.sqrt fun p => (roundChart_radicand_pos hb hR p).ne')

/-- `Knot.roundChart` is smooth. -/
theorem contDiff_roundChart (ha : ContDiff ℝ ∞ a) (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R) :
    ContDiff ℝ ∞ (roundChart a R) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_roundChart_zero ha hb hR
  · exact ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact ha.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- `Knot.roundChart` is injective. -/
theorem roundChart_injective (hmono : StrictMono a) (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R) :
    Function.Injective (roundChart a R) := by
  intro p q hpq
  have h0 : -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2) =
      -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2) :=
    congrFun (congrArg WithLp.ofLp hpq) 0
  have h1 : a (p 1) = a (q 1) := congrFun (congrArg WithLp.ofLp hpq) 1
  have h2 : a (p 2) = a (q 2) := congrFun (congrArg WithLp.ofLp hpq) 2
  have hs : R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2 =
      R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2 :=
    (Real.sqrt_inj (roundChart_radicand_pos hb hR p).le (roundChart_radicand_pos hb hR q).le).1
      (by linarith)
  rw [h1, h2] at hs
  have h0' : a (p 0) = a (q 0) := by
    have hR0 : (2 * R) ≠ 0 := by linarith
    have : 2 * R * a (p 0) = 2 * R * a (q 0) := by linarith
    exact mul_left_cancel₀ hR0 this
  ext i
  fin_cases i
  · exact hmono.injective h0'
  · exact hmono.injective h1
  · exact hmono.injective h2

/-- `Knot.roundChart` fixes every point of the unit circle of the plane `z = 0`. -/
theorem roundChart_unknotCurve (hid : ∀ t, |t| ≤ 5 / 4 → a t = t) (hR : 4 ≤ R) (t : ℝ) :
    roundChart a R (unknotCurve t) = unknotCurve t := by
  have hc : a (Real.cos t) = Real.cos t :=
    hid _ ((Real.abs_cos_le_one t).trans (by norm_num))
  have hs : a (Real.sin t) = Real.sin t :=
    hid _ ((Real.abs_sin_le_one t).trans (by norm_num))
  have h0 : a 0 = 0 := hid 0 (by norm_num)
  have hrad : R ^ 2 + 1 + 2 * R * Real.cos t - Real.sin t ^ 2 - 0 ^ 2 = (R + Real.cos t) ^ 2 := by
    have := Real.sin_sq_add_cos_sq t
    nlinarith
  have hpos : 0 ≤ R + Real.cos t := by linarith [Real.neg_one_le_cos t]
  ext i
  fin_cases i
  · simp only [roundChart, unknotCurve]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc, hs, h0]
    rw [hrad, Real.sqrt_sq hpos]
    ring
  · simp [roundChart, unknotCurve, hs]
  · simp [roundChart, unknotCurve, h0]

/-- The squared distance of a point of the chart from the centre `(-R, 0, 0)`. -/
theorem dist_roundChart_sq (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R) (p : EuclideanSpace ℝ (Fin 3)) :
    dist (roundChart a R p) !₂[-R, 0, 0] ^ 2 = R ^ 2 + 1 + 2 * R * a (p 0) := by
  have hrad := roundChart_radicand_pos hb hR p
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [roundChart, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs]
  have hs := Real.sq_sqrt hrad.le
  nlinarith [hs]

/-- A point of the chart lies in the open ball bounded by the sphere exactly when it comes from
the half-space `x < 0`. -/
theorem dist_roundChart_lt_iff (hmono : StrictMono a) (h0 : a 0 = 0) (hb : ∀ t, |a t| < 3 / 2)
    (hR : 4 ≤ R) (p : EuclideanSpace ℝ (Fin 3)) :
    dist (roundChart a R p) !₂[-R, 0, 0] < Real.sqrt (R ^ 2 + 1) ↔ p 0 < 0 := by
  rw [Real.lt_sqrt dist_nonneg, dist_roundChart_sq hb hR]
  have hiff : a (p 0) < 0 ↔ p 0 < 0 := by
    have h := hmono.lt_iff_lt (a := p 0) (b := 0)
    rwa [h0] at h
  rw [← hiff]
  constructor
  · intro h
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  · intro h
    nlinarith

/-- A point of the chart lies on the sphere exactly when it comes from the plane `x = 0`. -/
theorem dist_roundChart_eq_iff (hmono : StrictMono a) (h0 : a 0 = 0) (hb : ∀ t, |a t| < 3 / 2)
    (hR : 4 ≤ R) (p : EuclideanSpace ℝ (Fin 3)) :
    dist (roundChart a R p) !₂[-R, 0, 0] = Real.sqrt (R ^ 2 + 1) ↔ p 0 = 0 := by
  have hsq := dist_roundChart_sq hb hR (a := a) p
  have hR0 : (2 * R) ≠ 0 := by linarith
  constructor
  · intro h
    rw [h, Real.sq_sqrt (by positivity)] at hsq
    have h1 : 2 * R * a (p 0) = 2 * R * a 0 := by rw [h0]; linarith
    exact hmono.injective (mul_left_cancel₀ hR0 h1)
  · intro h
    rw [h, h0, mul_zero, add_zero] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]

/-- The Jacobian determinant of `Knot.roundChart` is positive. -/
theorem det_fderiv_roundChart_pos (ha : ContDiff ℝ ∞ a) (hda : ∀ t, 0 < deriv a t)
    (hb : ∀ t, |a t| < 3 / 2) (hR : 4 ≤ R) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (roundChart a R) p).det := by
  have hdiffa : ∀ t, DifferentiableAt ℝ a t := fun t => ha.differentiable (by simp) t
  have hf : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
      -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2)) p :=
    (contDiff_roundChart_zero ha hb hR).differentiable (by simp) p
  have hrad := roundChart_radicand_pos hb hR p
  have hdet := det_fderiv_triangular hf (hdiffa (p 1)) (hdiffa (p 2))
  have hJ : roundChart a R = fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[-R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2), a (q 1),
        a (q 2)] : EuclideanSpace ℝ (Fin 3)) := rfl
  rw [hJ, hdet]
  -- the derivative of the first component along the first coordinate
  have hline : HasDerivAt (fun s : ℝ => p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add p
  have hcomp : HasDerivAt (fun s : ℝ =>
      -R + Real.sqrt (R ^ 2 + 1 +
        2 * R * a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) -
        a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) ^ 2 -
        a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) ^ 2))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
        -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2)) p
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    have hf' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
        -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2))
        (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
          -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (q 0) - a (q 1) ^ 2 - a (q 2) ^ 2)) p)
        (p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hline
  have ha0 : HasDerivAt (fun s : ℝ => a (p 0 + s)) (deriv a (p 0)) 0 := by
    have h : HasDerivAt a (deriv a (p 0)) (p 0 + 0) := by
      rw [add_zero]
      exact (hdiffa (p 0)).hasDerivAt
    exact h.comp_const_add (p 0) 0
  have hexp : HasDerivAt (fun s : ℝ =>
      -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0 + s) - a (p 1) ^ 2 - a (p 2) ^ 2))
      (2 * R * deriv a (p 0) /
        (2 * Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => R ^ 2 + 1 + 2 * R * a (p 0 + s) - a (p 1) ^ 2 - a (p 2) ^ 2)
        (2 * R * deriv a (p 0)) 0 := by
      simpa using
        (((ha0.const_mul (2 * R)).const_add (R ^ 2 + 1)).sub_const (a (p 1) ^ 2)).sub_const
          (a (p 2) ^ 2)
    have h2 := h1.sqrt (by simpa using hrad.ne')
    simpa using h2.const_add (-R)
  have hfun : (fun s : ℝ =>
      -R + Real.sqrt (R ^ 2 + 1 +
        2 * R * a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) -
        a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) ^ 2 -
        a ((p + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) ^ 2)) =
      fun s : ℝ =>
        -R + Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0 + s) - a (p 1) ^ 2 - a (p 2) ^ 2) := by
    funext s
    simp
  rw [hfun] at hcomp
  rw [hcomp.unique hexp]
  have hsq : 0 < Real.sqrt (R ^ 2 + 1 + 2 * R * a (p 0) - a (p 1) ^ 2 - a (p 2) ^ 2) :=
    Real.sqrt_pos.2 hrad
  have hR' : 0 < R := by linarith
  have := hda (p 0)
  have := hda (p 1)
  have := hda (p 2)
  positivity

end RoundChart

/-- **A global chart of a round splitting sphere.**  For `R ≥ 4` there is a smooth injective map
`τ` of `ℝ³` into itself with positive Jacobian determinant which fixes every point of the unit
circle of the plane `z = 0`, carries the half-space `x < 0` into the open ball of centre
`(-R, 0, 0)` and radius `√(R² + 1)`, and the plane `x = 0`, and no other point, into the sphere
bounding that ball. -/
theorem exists_roundChart {R : ℝ} (hR : 4 ≤ R) :
    ∃ τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ τ ∧
      Function.Injective τ ∧ (∀ p, 0 < (fderiv ℝ τ p).det) ∧
      (∀ t, τ (unknotCurve t) = unknotCurve t) ∧
      (∀ p, dist (τ p) !₂[-R, 0, 0] < Real.sqrt (R ^ 2 + 1) ↔ p 0 < 0) ∧
      ∀ p, dist (τ p) !₂[-R, 0, 0] = Real.sqrt (R ^ 2 + 1) ↔ p 0 = 0 := by
  obtain ⟨a, ha, hda, hid, hb⟩ :=
    SmoothReparam.exists_clamp (a := 5 / 4) (b := 3 / 2) (by norm_num) (by norm_num)
  have hmono : StrictMono a := strictMono_of_deriv_pos hda
  have h0 : a 0 = 0 := hid 0 (by norm_num)
  exact ⟨roundChart a R, contDiff_roundChart ha hb hR, roundChart_injective hmono hb hR,
    det_fderiv_roundChart_pos ha hda hb hR, roundChart_unknotCurve hid hR,
    dist_roundChart_lt_iff hmono h0 hb hR, dist_roundChart_eq_iff hmono h0 hb hR⟩

end Knot
