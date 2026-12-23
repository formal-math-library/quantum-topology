/-
The special conformal isotopy bringing a segment of a knot to half of the unit circle.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.StandardCap.Reparam
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# From a segment to half of the unit circle

The special conformal maps `v ↦ (v - s |v|² e₀) / (1 - 2 s x + s² |v|²)` of `ℝ³` (inversion in the
unit sphere, translation by `-s e₀`, inversion again) are defined and injective on the half-space
`x ≤ 0` for `s ≥ 0`, with the map for `-s` as a left inverse.  For `s = 1`, followed by the
similarity `w ↦ 2 w + e₀`, the map carries the `y`-axis onto the unit circle of the plane `z = 0`,
the point `(0, tan (s / 2), 0)` going to `(cos s, sin s, 0)`, and the outside of the unit ball into
the half-space `x < 0`.

Applied to a knot in the half-space `x ≤ 0` which runs along the `y`-axis from below `-1` to above
`1` and is otherwise outside the unit ball, the family of these maps is an isotopy to a knot
which agrees with the round unknot on a neighbourhood of the half `x ≥ 0` of the unit circle and
lies in `x < 0` otherwise.

## Main results

* `Knot.StandardCap.exists_isotopic_capMap`: the conformal isotopy of a knot in `x ≤ 0`.
* `Knot.StandardCap.exists_standardCap_of_segment`: a knot in segment position is isotopic to a
  knot in standard cap position.
* `Knot.StandardCap.capChart`: the map for `s = 1` with its similarity, as a smooth
  transformation of `ℝ³` from the complement of the pole `(1, 0, 0)` onto the complement of
  `(-1, 0, 0)`.
* `Knot.StandardCap.image_capMap_one_inter_of_flat`: it carries a set which is the half-plane
  `z = 0`, `x ≤ 0` near the closed unit ball to a set which is the unit disc of the plane `z = 0`
  near the half-space `x ≥ 0`.
-/

open Set
open scoped ContDiff Manifold

namespace Knot

namespace StandardCap

/-- The denominator of the special conformal map: `1 - 2 s x + s² |v|²` at `v = (x, y, z)`. -/
noncomputable def confDenom (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - 2 * s * v 0 + s ^ 2 * ‖v‖ ^ 2

/-- The special conformal map `v ↦ (v - s |v|² e₀) / (1 - 2 s x + s² |v|²)` of `ℝ³`, where `e₀` is
the first basis vector: the inversion in the unit sphere, followed by the translation by `-s e₀`
and the inversion again. -/
noncomputable def conf (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (confDenom s v)⁻¹ • (v - (s * ‖v‖ ^ 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- The square of the norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- On the half-space `x ≤ 0` the denominator is at least `1` for `s ≥ 0`. -/
theorem one_le_confDenom {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hs : 0 ≤ s) (hv : v 0 ≤ 0) :
    1 ≤ confDenom s v := by
  unfold confDenom
  have h1 : 0 ≤ s * -v 0 := mul_nonneg hs (by linarith)
  have h2 : 0 ≤ s ^ 2 * ‖v‖ ^ 2 := by positivity
  nlinarith

/-- The special conformal map with parameter `0` is the identity. -/
theorem conf_zero (v : EuclideanSpace ℝ (Fin 3)) : conf 0 v = v := by
  simp [conf, confDenom]

/-- The first coordinate of the image under the special conformal map. -/
theorem conf_apply_zero (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    conf s v 0 = (v 0 - s * ‖v‖ ^ 2) / confDenom s v := by
  simp [conf]
  ring

/-- The second coordinate of the image under the special conformal map. -/
theorem conf_apply_one (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    conf s v 1 = v 1 / confDenom s v := by
  simp [conf]
  ring

/-- The third coordinate of the image under the special conformal map. -/
theorem conf_apply_two (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    conf s v 2 = v 2 / confDenom s v := by
  simp [conf]
  ring

/-- The special conformal map divides the square of the norm by the denominator. -/
theorem norm_sq_conf {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : confDenom s v ≠ 0) :
    ‖conf s v‖ ^ 2 = ‖v‖ ^ 2 / confDenom s v := by
  rw [norm_sq_eq (conf s v), conf_apply_zero, conf_apply_one, conf_apply_two]
  have hN := norm_sq_eq v
  have hD : confDenom s v = 1 - 2 * s * v 0 + s ^ 2 * ‖v‖ ^ 2 := rfl
  field_simp
  rw [hD, hN]
  ring

/-- The denominator of the map with parameter `-s` at the image of `v` under the map with
parameter `s` is the inverse of the denominator at `v`. -/
theorem confDenom_neg_conf {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : confDenom s v ≠ 0) :
    confDenom (-s) (conf s v) = (confDenom s v)⁻¹ := by
  have hD : confDenom s v = 1 - 2 * s * v 0 + s ^ 2 * ‖v‖ ^ 2 := rfl
  rw [confDenom, norm_sq_conf h, conf_apply_zero]
  field_simp
  rw [hD]
  ring

/-- The special conformal map with parameter `-s` is a left inverse of the map with parameter
`s`, wherever the latter is defined. -/
theorem conf_neg_conf {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : confDenom s v ≠ 0) :
    conf (-s) (conf s v) = v := by
  have h1 := confDenom_neg_conf h
  have h2 := norm_sq_conf h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, conf_apply_zero, h1, h2]
    field_simp
    ring
  · simp only [Fin.mk_one, conf_apply_one, h1]
    field_simp
  · simp only [Fin.reduceFinMk, conf_apply_two, h1]
    field_simp


/-- The special conformal map is differentiable where its denominator does not vanish. -/
theorem differentiableAt_conf {s : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (h : confDenom s w ≠ 0) :
    DifferentiableAt ℝ (conf s) w := by
  have h0 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => v 0) w :=
    differentiableAt_euclidean.1 differentiableAt_id 0
  have hN : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) w :=
    differentiableAt_id.norm_sq ℝ
  have hD : DifferentiableAt ℝ (confDenom s) w :=
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul h0)).add
      ((differentiableAt_const _).mul hN)
  exact (hD.inv h).smul (differentiableAt_id.sub (((differentiableAt_const _).mul hN).smul
    (differentiableAt_const _)))

/-- The special conformal map with parameter `u` followed by the similarity
`w ↦ (1 + u) w + u e₀`.  For `u = 1` it carries the `y`-axis to the unit circle of the plane
`z = 0`, and the origin to `(1, 0, 0)`. -/
noncomputable def capMap (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 + u) • conf u v + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- A left inverse of `capMap u` on the half-space `x ≤ 0`. -/
noncomputable def capInv (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  conf (-u) ((1 + u)⁻¹ • (p - u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

/-- For `u = 0` the map `capMap u` is the identity. -/
theorem capMap_zero (v : EuclideanSpace ℝ (Fin 3)) : capMap 0 v = v := by
  simp [capMap, conf_zero]

/-- `capInv u` is a left inverse of `capMap u` on the half-space `x ≤ 0`, for `u ≥ 0`. -/
theorem capInv_capMap {u : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hu : 0 ≤ u) (hv : v 0 ≤ 0) :
    capInv u (capMap u v) = v := by
  have h1 : (1 : ℝ) + u ≠ 0 := by linarith
  have h2 := one_le_confDenom hu hv
  unfold capInv capMap
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1, one_smul]
  exact conf_neg_conf (by linarith)

/-- The left inverse `capInv u` is differentiable at the image under `capMap u` of every point of
the half-space `x ≤ 0`. -/
theorem differentiableAt_capInv {u : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hu : 0 ≤ u)
    (hv : v 0 ≤ 0) : DifferentiableAt ℝ (capInv u) (capMap u v) := by
  have h1 : (1 : ℝ) + u ≠ 0 := by linarith
  have h2 := one_le_confDenom hu hv
  have h3 : (1 + u)⁻¹ • (capMap u v - u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      conf u v := by
    unfold capMap
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1, one_smul]
  have h4 : DifferentiableAt ℝ (conf (-u))
      ((1 + u)⁻¹ • (capMap u v - u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) := by
    rw [h3]
    apply differentiableAt_conf
    rw [confDenom_neg_conf (by linarith)]
    exact inv_ne_zero (by linarith)
  have h5 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      (1 + u)⁻¹ • (p - u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (capMap u v) := by
    fun_prop
  exact h4.comp (capMap u v) h5

/-- The maps `capMap u` applied to a smooth curve in the half-space `x ≤ 0`, for parameters `u`
given by a smooth non-negative function, depend smoothly on both parameters. -/
theorem contDiff_capMap_comp {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ u, 0 ≤ σ u)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (hleft : ∀ t, γ t 0 ≤ 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => capMap (σ p.1) (γ p.2) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := hσ.comp contDiff_fst
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
  have hg0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 0 := contDiff_euclidean.1 hg 0
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖γ p.2‖ ^ 2 := hg.norm_sq ℝ
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => confDenom (σ p.1) (γ p.2) :=
    (contDiff_const.sub ((contDiff_const.mul hs).mul hg0)).add ((hs.pow 2).mul hN)
  have hDne : ∀ p : ℝ × ℝ, confDenom (σ p.1) (γ p.2) ≠ 0 := fun p =>
    (lt_of_lt_of_le one_pos (one_le_confDenom (hσ0 _) (hleft _))).ne'
  exact ((contDiff_const.add hs).smul ((hD.inv hDne).smul
    (hg.sub ((hs.mul hN).smul contDiff_const)))).add (hs.smul contDiff_const)

/-- The image of a smooth curve in the half-space `x ≤ 0` under `capMap u`, `u ≥ 0`, is a smooth
curve. -/
theorem contDiff_capMap_curve {u : ℝ} (hu : 0 ≤ u) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hleft : ∀ t, γ t 0 ≤ 0) : ContDiff ℝ ∞ fun t => capMap u (γ t) := by
  have hσ : ContDiff ℝ ∞ fun _ : ℝ => u := contDiff_const
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => capMap u (γ p.2) := by
    have := contDiff_capMap_comp hσ (fun _ => hu) hγ hleft
    exact this
  have h2 : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
  have h3 := h1.comp h2
  simpa [Function.comp_def] using h3

/-- The image under `capMap u`, `u ≥ 0`, of a smooth curve in the half-space `x ≤ 0` has non-zero
velocity wherever the curve has: the velocity of the curve is the image of that of its image under
the differential of the left inverse. -/
theorem deriv_capMap_comp_ne_zero {u : ℝ} (hu : 0 ≤ u) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hleft : ∀ t, γ t 0 ≤ 0) {t : ℝ} (hd : deriv γ t ≠ 0) :
    deriv (fun t => capMap u (γ t)) t ≠ 0 := by
  intro h0
  apply hd
  have hc : DifferentiableAt ℝ (fun t => capMap u (γ t)) t :=
    ((contDiff_capMap_curve hu hγ hleft).differentiable (by simp)).differentiableAt
  have hc' : HasDerivAt (fun t => capMap u (γ t)) 0 t := by
    rw [← h0]
    exact hc.hasDerivAt
  have hcomp := (differentiableAt_capInv hu (hleft t)).hasFDerivAt.comp_hasDerivAt t hc'
  have heq : (capInv u ∘ fun t => capMap u (γ t)) = γ :=
    funext fun s => capInv_capMap hu (hleft s)
  rw [heq] at hcomp
  simpa using hcomp.deriv


/-- The first coordinate of `capMap u v`. -/
theorem capMap_apply_zero (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    capMap u v 0 = (1 + u) * ((v 0 - u * ‖v‖ ^ 2) / confDenom u v) + u := by
  simp [capMap, conf_apply_zero]

/-- The second coordinate of `capMap u v`. -/
theorem capMap_apply_one (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    capMap u v 1 = (1 + u) * (v 1 / confDenom u v) := by
  simp [capMap, conf_apply_one]

/-- The third coordinate of `capMap u v`. -/
theorem capMap_apply_two (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    capMap u v 2 = (1 + u) * (v 2 / confDenom u v) := by
  simp [capMap, conf_apply_two]

/-- **The conformal isotopy.**  A knot in the half-space `x ≤ 0` is isotopic to its image under
`capMap 1`, through its images under `capMap u`, `0 ≤ u ≤ 1`. -/
theorem exists_isotopic_capMap
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hleft : ∀ t, (k 0 t) 0 ≤ 0) :
    ∃ k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB k' ∧ ∀ t, k' 0 t = capMap 1 (k 0 t) := by
  have hσ0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hleft' : ∀ (i : Fin 1) (t : ℝ), (k i t) 0 ≤ 0 := fun i t => by
    rw [Subsingleton.elim i 0]
    exact hleft t
  set c : ℝ → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    capMap (Real.smoothTransition u) (k i t) with hc
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 i p.2 := fun i =>
    contDiff_capMap_comp Real.smoothTransition.contDiff hσ0 (k.contDiff i) (hleft' i)
  have hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi) := fun u i t => by
    simp only [hc, k.periodic i t]
  have hderiv : ∀ u i t, deriv (c u i) t ≠ 0 := fun u i t =>
    deriv_capMap_comp_ne_zero (hσ0 u) (k.contDiff i) (hleft' i) (k.deriv_ne_zero i t)
  have hinj : ∀ u i j s t, c u i s = c u j t → i = j ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    intro u i j s t h
    have h' := congrArg (capInv (Real.smoothTransition u)) h
    simp only [hc] at h'
    rw [capInv_capMap (hσ0 u) (hleft' i s), capInv_capMap (hσ0 u) (hleft' j t)] at h'
    exact k.injective h'
  refine ⟨Link.ofContDiff (c 1)
    (fun i => contDiff_capMap_curve (hσ0 1) (k.contDiff i) (hleft' i)) (hper 1) (hderiv 1)
    (hinj 1), Link.isotopic_of_curveFamily k _ c hsmooth (fun u _ => hper u)
    (fun u _ => hderiv u) (fun u _ => hinj u) (fun i t => ?_) (fun i t => rfl), fun t => ?_⟩
  · simp only [hc, Real.smoothTransition.zero, capMap_zero]
  · simp only [hc, Link.ofContDiff_apply, Real.smoothTransition.one]

/-- The map `capMap 1` carries the point `(0, tan (s / 2), 0)` of the `y`-axis to the point
`(cos s, sin s, 0)` of the unit circle. -/
theorem capMap_one_tan {s : ℝ} (hs : |s| < Real.pi) :
    capMap 1 !₂[0, Real.tan (s / 2), 0] = !₂[Real.cos s, Real.sin s, 0] := by
  have hcos : 0 < Real.cos (s / 2) := by
    rw [abs_lt] at hs
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hA : Real.cos (s / 2) ^ 2 + Real.sin (s / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (s / 2)
  have h1 : Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 := by
    rw [← Real.cos_two_mul']
    congr 1
    ring
  have h2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hN : ‖(!₂[0, Real.tan (s / 2), 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      Real.tan (s / 2) ^ 2 := by
    rw [norm_sq_eq]
    simp
  have hD : confDenom 1 !₂[0, Real.tan (s / 2), 0] = 1 + Real.tan (s / 2) ^ 2 := by
    rw [confDenom, hN]
    simp
  ext i
  fin_cases i
  · show capMap 1 !₂[0, Real.tan (s / 2), 0] 0 = Real.cos s
    rw [capMap_apply_zero, hD, hN, h1, Real.tan_eq_sin_div_cos]
    simp
    field_simp
    rw [hA]
    linarith
  · show capMap 1 !₂[0, Real.tan (s / 2), 0] 1 = Real.sin s
    rw [capMap_apply_one, hD, h2, Real.tan_eq_sin_div_cos]
    simp
    field_simp
    rw [hA]
    ring
  · show capMap 1 !₂[0, Real.tan (s / 2), 0] 2 = 0
    rw [capMap_apply_two]
    simp

/-- The map `capMap 1` carries the part of the half-space `x ≤ 0` outside the closed unit ball
into the open half-space `x < 0`. -/
theorem capMap_one_apply_zero_neg {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≤ 0)
    (hnorm : 1 < ‖v‖) : capMap 1 v 0 < 0 := by
  have hD := one_le_confDenom zero_le_one hv
  have hN : 1 < ‖v‖ ^ 2 := by nlinarith
  have h1 : capMap 1 v 0 = (1 - ‖v‖ ^ 2) / confDenom 1 v := by
    have hD' : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
    rw [capMap_apply_zero]
    field_simp
    rw [hD']
    ring
  rw [h1]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- **Standard cap from segment position.**  Let `k` be a knot in the half-space `x ≤ 0` of `ℝ³`
which, for the parameters in `[a, b]`, runs along the `y`-axis with increasing `y`, from below
`-1` to above `1`, and whose remaining part lies outside the closed unit ball.  Then `k` is
isotopic to a knot `k'` which agrees with the round unknot `t ↦ (cos t, sin t, 0)` for
`|t| < π / 2 + ε` and lies in the open half-space `x < 0` for `π / 2 < t < 3π / 2`. -/
theorem exists_standardCap_of_segment
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hab0 : a < b) (hab : b - a < 2 * Real.pi)
    (hseg : ∀ t ∈ Icc a b, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0)
    (hmono : ∀ t ∈ Icc a b, 0 < deriv (fun s => (k 0 s) 1) t)
    (hya : (k 0 a) 1 < -1) (hyb : 1 < (k 0 b) 1)
    (hout : ∀ t ∈ Ioo b (a + 2 * Real.pi), 1 < ‖k 0 t‖) (hleft : ∀ t, (k 0 t) 0 ≤ 0) :
    ∃ (k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
      0 < ε ∧ k'.IsotopicB k ∧ (∀ t, |t| < Real.pi / 2 + ε → k' 0 t = unknot 0 t) ∧
        ∀ t, Real.pi / 2 < t → t < 3 * Real.pi / 2 → (k' 0 t) 0 < 0 := by
  obtain ⟨k₁, ε, hε, hεlt, hiso₁, htan, hout₁, hleft₁⟩ :=
    exists_isotopic_tanSegment k hab0 hab hseg hmono hya hyb hout hleft
  obtain ⟨k₂, hiso₂, hk₂⟩ := exists_isotopic_capMap k₁ hleft₁
  refine ⟨k₂, ε, hε, (hiso₁.trans hiso₂).symm, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · rw [hk₂, htan t ht.le, capMap_one_tan (by linarith)]
    rfl
  · rw [hk₂]
    exact capMap_one_apply_zero_neg (hleft₁ t) (hout₁ t ⟨h1, h2⟩)

/-! ### The conformal map as a transformation of space -/

/-- The denominator of the special conformal map with parameter `1` is the square of the
distance to the pole `(1, 0, 0)`. -/
theorem confDenom_one_eq (v : EuclideanSpace ℝ (Fin 3)) :
    confDenom 1 v = (v 0 - 1) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [confDenom, norm_sq_eq]
  ring

/-- The denominator of the special conformal map is a smooth function. -/
theorem contDiff_confDenom (s : ℝ) : ContDiff ℝ ∞ (confDenom s) := by
  have h0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have hN : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2 := contDiff_id.norm_sq ℝ
  exact (contDiff_const.sub (contDiff_const.mul h0)).add (contDiff_const.mul hN)

/-- The special conformal map is smooth where its denominator does not vanish. -/
theorem contDiffOn_conf (s : ℝ) : ContDiffOn ℝ ∞ (conf s) {v | confDenom s v ≠ 0} := by
  have hN : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2 := contDiff_id.norm_sq ℝ
  exact ((contDiff_confDenom s).contDiffOn.inv fun v hv => hv).smul
    (contDiff_id.sub ((contDiff_const.mul hN).smul contDiff_const)).contDiffOn

/-- The special conformal map with parameter `s` is a left inverse of the map with parameter
`-s`, wherever the latter is defined. -/
theorem conf_conf_neg {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : confDenom (-s) v ≠ 0) :
    conf s (conf (-s) v) = v := by
  have := conf_neg_conf h
  rwa [neg_neg] at this

/-- The special conformal map with parameter `s` carries the domain of the map with parameter
`-s` into its own domain. -/
theorem confDenom_conf_neg {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (h : confDenom (-s) v ≠ 0) :
    confDenom s (conf (-s) v) ≠ 0 := by
  have := confDenom_neg_conf h
  rw [neg_neg] at this
  rw [this]
  exact inv_ne_zero h

/-- The similarity in `capMap u` undone: the special conformal map with parameter `u`. -/
theorem smul_capMap_sub {u : ℝ} (hu : 1 + u ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    (1 + u)⁻¹ • (capMap u v - u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = conf u v := by
  unfold capMap
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hu, one_smul]

/-- The similarity in `capInv 1` is continuous. -/
theorem continuous_capShift : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
    (1 + 1 : ℝ)⁻¹ • (p - (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
  (continuous_id.sub continuous_const).const_smul ((1 + 1 : ℝ)⁻¹)

/-- The similarity in `capInv 1` is smooth. -/
theorem contDiff_capShift : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
    (1 + 1 : ℝ)⁻¹ • (p - (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
  (contDiff_id.sub contDiff_const).const_smul ((1 + 1 : ℝ)⁻¹)

/-- The map `capMap 1` is smooth off the pole. -/
theorem contDiffOn_capMap_one : ContDiffOn ℝ ∞ (capMap 1) {v | confDenom 1 v ≠ 0} := by
  have h : ContDiffOn ℝ ∞ (fun v => (1 + 1 : ℝ) • conf 1 v +
      (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) {v | confDenom 1 v ≠ 0} :=
    ((contDiffOn_conf 1).const_smul (1 + 1 : ℝ)).add contDiffOn_const
  exact h

/-- The map `capMap 1` as a transformation of `ℝ³`: it is defined off the pole `(1, 0, 0)`, its
inverse `capInv 1` off the point `(-1, 0, 0)`. -/
noncomputable def capChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun := capMap 1
  invFun := capInv 1
  source := {v | confDenom 1 v ≠ 0}
  target := {p | confDenom (-1)
    ((1 + 1 : ℝ)⁻¹ • (p - (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ≠ 0}
  map_source' v hv := by
    show confDenom (-1) _ ≠ 0
    rw [smul_capMap_sub (by norm_num), confDenom_neg_conf hv]
    exact inv_ne_zero hv
  map_target' p hp := confDenom_conf_neg hp
  left_inv' v hv := by
    show capInv 1 (capMap 1 v) = v
    unfold capInv
    rw [smul_capMap_sub (by norm_num)]
    exact conf_neg_conf hv
  right_inv' p hp := by
    show capMap 1 (capInv 1 p) = p
    unfold capMap capInv
    rw [conf_conf_neg hp, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, sub_add_cancel]
  open_source := isOpen_ne_fun (contDiff_confDenom 1).continuous continuous_const
  open_target :=
    isOpen_ne_fun ((contDiff_confDenom (-1)).continuous.comp continuous_capShift) continuous_const
  continuousOn_toFun := contDiffOn_capMap_one.continuousOn
  continuousOn_invFun :=
    (contDiffOn_conf (-1)).continuousOn.comp continuous_capShift.continuousOn fun p hp => hp

/-- The transformation `capChart` of `ℝ³` is smooth with smooth inverse. -/
theorem capChart_mem_contDiffGroupoid :
    capChart ∈ contDiffGroupoid ∞ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, capChart] using contDiffOn_capMap_one
  · have h : ContDiffOn ℝ ∞ (capInv 1) capChart.target :=
      (contDiffOn_conf (-1)).comp contDiff_capShift.contDiffOn fun p hp => hp
    simpa [contDiffPregroupoid, capChart] using h

/-- The denominator of the special conformal map with parameter `1` is not negative. -/
theorem confDenom_one_nonneg (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ confDenom 1 v := by
  rw [confDenom_one_eq]
  positivity

/-- A point with first coordinate greater than `-1` is in the range of `capChart`. -/
theorem mem_capChart_target_of_lt {q : EuclideanSpace ℝ (Fin 3)} (hq : -1 < q 0) :
    q ∈ capChart.target := by
  show confDenom (-1) _ ≠ 0
  have h : confDenom (-1)
      ((1 + 1 : ℝ)⁻¹ • (q - (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
      ((q 0 + 1) / 2) ^ 2 + (q 1 / 2) ^ 2 + (q 2 / 2) ^ 2 := by
    rw [confDenom, norm_sq_eq]
    simp
    ring
  rw [h]
  have h1 : 0 < ((q 0 + 1) / 2) ^ 2 := by
    have : 0 < (q 0 + 1) / 2 := by linarith
    positivity
  positivity

/-- The first coordinate of the image of a point under `capMap 1`. -/
theorem capMap_one_apply_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : confDenom 1 v ≠ 0) :
    capMap 1 v 0 = (1 - ‖v‖ ^ 2) / confDenom 1 v := by
  have hD : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
  rw [capMap_apply_zero]
  field_simp
  rw [hD]
  ring

/-- The square of the norm of the image of a point under `capMap 1`. -/
theorem norm_sq_capMap_one {v : EuclideanSpace ℝ (Fin 3)} (hv : confDenom 1 v ≠ 0) :
    ‖capMap 1 v‖ ^ 2 = 1 + 4 * v 0 / confDenom 1 v := by
  have hD : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
  have hN := norm_sq_eq v
  rw [norm_sq_eq (capMap 1 v), capMap_apply_zero, capMap_apply_one, capMap_apply_two]
  field_simp
  rw [hD, hN]
  ring

/-- The map `capMap 1` carries the half-space `x ≤ 0` into the closed unit ball, and only it. -/
theorem norm_capMap_one_le_one_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : confDenom 1 v ≠ 0) :
    ‖capMap 1 v‖ ≤ 1 ↔ v 0 ≤ 0 := by
  have hD : 0 < confDenom 1 v := lt_of_le_of_ne (confDenom_one_nonneg v) (Ne.symm hv)
  have h1 : ‖capMap 1 v‖ ≤ 1 ↔ ‖capMap 1 v‖ ^ 2 ≤ 1 := by
    constructor
    · intro h
      exact pow_le_one₀ (norm_nonneg _) h
    · intro h
      by_contra hcon
      rw [not_le] at hcon
      have := one_lt_pow₀ hcon (two_ne_zero)
      linarith
  rw [h1, norm_sq_capMap_one hv]
  constructor
  · intro h
    have h2 : 4 * v 0 / confDenom 1 v ≤ 0 := by linarith
    rw [div_le_iff₀ hD, zero_mul] at h2
    linarith
  · intro h
    have h2 : 4 * v 0 / confDenom 1 v ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
    linarith

/-- The map `capMap 1` carries the plane `z = 0` to itself, and only it. -/
theorem capMap_one_apply_two_eq_zero_iff {v : EuclideanSpace ℝ (Fin 3)}
    (hv : confDenom 1 v ≠ 0) : capMap 1 v 2 = 0 ↔ v 2 = 0 := by
  rw [capMap_apply_two]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · norm_num at h
    · rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h hv
  · intro h
    rw [h]
    simp

/-- The map `capMap 1` carries the points at distance at least `R > 1` from the origin into the
half-space `x ≤ -(R - 1) / (R + 1)`. -/
theorem capMap_one_apply_zero_le {v : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 1 < R)
    (hv : R ≤ ‖v‖) : capMap 1 v 0 ≤ -((R - 1) / (R + 1)) := by
  have hn : 1 < ‖v‖ := lt_of_lt_of_le hR hv
  have hD0 : confDenom 1 v ≠ 0 := by
    have h1 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 0 ≤ ‖v‖ := by
      have := abs_le_of_sq_le_sq' h1 (norm_nonneg v)
      exact this.2
    have h3 : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
    have h4 : 0 < confDenom 1 v := by
      rw [h3]
      nlinarith
    exact h4.ne'
  have hD : 0 < confDenom 1 v := lt_of_le_of_ne (confDenom_one_nonneg v) (Ne.symm hD0)
  have hle : confDenom 1 v ≤ (‖v‖ + 1) ^ 2 := by
    have h1 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_eq]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : -‖v‖ ≤ v 0 := (abs_le_of_sq_le_sq' h1 (norm_nonneg v)).1
    have h3 : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
    rw [h3]
    nlinarith
  rw [capMap_one_apply_zero hD0, div_le_iff₀ hD]
  have h5 : (R - 1) / (R + 1) ≤ (‖v‖ - 1) / (‖v‖ + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h6 : (‖v‖ - 1) / (‖v‖ + 1) * confDenom 1 v ≤ (‖v‖ - 1) * (‖v‖ + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖v‖ - 1 := by linarith
    nlinarith
  have h7 : (R - 1) / (R + 1) * confDenom 1 v ≤ (‖v‖ - 1) / (‖v‖ + 1) * confDenom 1 v :=
    mul_le_mul_of_nonneg_right h5 hD.le
  nlinarith

/-- A set which is the half-plane `z = 0`, `x ≤ 0` inside the ball of radius `R > 1` about the
origin misses the pole of `capMap 1`. -/
theorem subset_capChart_source_of_flat {F : Set (EuclideanSpace ℝ (Fin 3))} {R : ℝ} (hR : 1 < R)
    (hF : F ∩ Metric.ball 0 R = {v | v 2 = 0 ∧ v 0 ≤ 0} ∩ Metric.ball 0 R) :
    F ⊆ capChart.source := by
  intro v hv
  by_contra hcon
  have h0 : confDenom 1 v = 0 := not_not.1 hcon
  rw [confDenom_one_eq] at h0
  have h1 : v 0 = 1 := by nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h3 : v 2 = 0 := by nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h4 : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_eq, h1, h2, h3]
    norm_num
  have h5 : ‖v‖ < R := by nlinarith [norm_nonneg v]
  have h6 : v ∈ F ∩ Metric.ball 0 R := ⟨hv, by simpa using h5⟩
  rw [hF] at h6
  have := h6.1.2
  linarith

/-- **The flat cap.**  If a set is the half-plane `z = 0`, `x ≤ 0` inside the ball of radius
`R > 1` about the origin, then its image under `capMap 1` is the unit disc of the plane `z = 0`
in the open half-space `x > -(R - 1) / (R + 1)`. -/
theorem image_capMap_one_inter_of_flat {F : Set (EuclideanSpace ℝ (Fin 3))} {R : ℝ} (hR : 1 < R)
    (hF : F ∩ Metric.ball 0 R = {v | v 2 = 0 ∧ v 0 ≤ 0} ∩ Metric.ball 0 R) :
    capMap 1 '' F ∩ {q | -((R - 1) / (R + 1)) < q 0} =
      {q | q 2 = 0 ∧ ‖q‖ ≤ 1 ∧ -((R - 1) / (R + 1)) < q 0} := by
  have hsrc := subset_capChart_source_of_flat hR hF
  apply Subset.antisymm
  · rintro _ ⟨⟨v, hv, rfl⟩, hq⟩
    have hvs : confDenom 1 v ≠ 0 := hsrc hv
    have hvR : ‖v‖ < R := by
      by_contra hcon
      have := capMap_one_apply_zero_le hR (not_lt.1 hcon)
      exact absurd hq (not_lt.2 this)
    have hv' : v ∈ F ∩ Metric.ball 0 R := ⟨hv, by simpa using hvR⟩
    rw [hF] at hv'
    exact ⟨(capMap_one_apply_two_eq_zero_iff hvs).2 hv'.1.1,
      (norm_capMap_one_le_one_iff hvs).2 hv'.1.2, hq⟩
  · rintro q ⟨hq2, hq1, hq0⟩
    have hε : (R - 1) / (R + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hqt : q ∈ capChart.target := mem_capChart_target_of_lt (by linarith)
    have hvs : confDenom 1 (capChart.symm q) ≠ 0 := capChart.map_target hqt
    have hvq : capMap 1 (capChart.symm q) = q := capChart.right_inv hqt
    have hvR : ‖capChart.symm q‖ < R := by
      by_contra hcon
      have := capMap_one_apply_zero_le hR (not_lt.1 hcon)
      rw [hvq] at this
      exact absurd hq0 (not_lt.2 this)
    have hv' : capChart.symm q ∈ {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0 ∧ v 0 ≤ 0} ∩
        Metric.ball 0 R := by
      refine ⟨⟨?_, ?_⟩, by simpa using hvR⟩
      · rw [← capMap_one_apply_two_eq_zero_iff hvs, hvq]
        exact hq2
      · rw [← norm_capMap_one_le_one_iff hvs, hvq]
        exact hq1
    rw [← hF] at hv'
    exact ⟨⟨capChart.symm q, hv'.1, hvq⟩, hq0⟩

end StandardCap

end Knot
